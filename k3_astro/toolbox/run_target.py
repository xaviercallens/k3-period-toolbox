#!/usr/bin/env python3
"""Module 5 of the K3-Astro cosmology toolbox: the CLI driver, the regression comparator and the French audit skeleton.

DESIGN.md section 6. Usage:

    python3 run_target.py --spec targets/apery.json --out DIR [--lean-scratch]
    python3 run_target.py --regression --out DIR
    python3 run_target.py --self-test

Pipeline (each step a subprocess, reading only the previous steps' certificates in DIR; stop at the first failing step):
    1. python3 pfop.py      --spec S --out DIR                                   -> TBX_<NAME>_OPERATOR.json
    2. sage monodromy.sage  --operator DIR/TBX_<NAME>_OPERATOR.json --spec S --out DIR -> TBX_<NAME>_MONODROMY.json
    3. python3 lattice.py   --monodromy DIR/TBX_<NAME>_MONODROMY.json --spec S --out DIR -> TBX_<NAME>_LATTICE.json
    4. python3 leangen.py   --lattice DIR/TBX_<NAME>_LATTICE.json --spec S --out DIR [--prove-scratch]
Then the comparator (spec field regression.expected) and AUDIT_<NAME>.md (French skeleton).

A sibling module that is absent is recorded as SKIP(module absent); every entry depending on it is SKIP, never pass.

Comparator rules:
* expected values are read from the cited certificate at run time (never copied into a spec);
* scalars are normalised with Fraction(str(v)) (bools refused, "PASS(N)" and other non-numeric strings kept as strings);
* an entry that states a model level must agree with the level of the model it points at (spec and toolbox certificate),
  and a genus entry must state the sign convention, equal to the spec's; the genus is compared by Sage (genus_helper.sage)
  after checking both signatures against that convention;
* a key absent from a certificate is a comparator ERROR (exit 3), never a pass;
* not_reproduced entries must carry a non-empty reason (else ERROR).

Exit codes: 0 every entry holds and every step ran, 1 mismatch / failing step / SKIP in --regression,
2 refusal (forbidden --out, --skip-sage outside the self-test, --regression with --skip-sage), 3 comparator error,
4 incomplete: outside --regression, some step or entry was SKIP (e.g. no Sage, or --lean-scratch with no Lean root);
the steps that ran are fine, but a SKIP is never reported as exit 0 (open-source fix 2026-12-10).

--skip-sage exists only for the self-test: step 2 is then replaced by a loader that adapts an existing
K3_ASTRO_*_MONODROMY.json; entries whose toolbox value was copied from the very certificate they are compared with are
labelled pass_loaded_self (a self-comparison, not evidence), values recomputed here from loaded data are labelled
pass_recomputed_from_loaded. The mode is recorded in every output.

Exact arithmetic only (fractions.Fraction; sympy only for sympy_eq). No physics. Producer = verifier.
Generated-by: Claude Opus 5.5 | Verified-by: self-test of this file (producer = verifier) | Reviewed-by: —
"""
import argparse
import copy
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from itertools import combinations

HERE = os.path.dirname(os.path.realpath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import common  # noqa: E402
from common import CertKeyError, expect  # noqa: E402

TARGETS_DIR = os.path.join(HERE, "targets")
FIXTURE_QUARTIC = os.path.join(HERE, "fixtures", "run_target_quartic_mirror.json")
REGRESSION_SPECS = ["banana_bkv", "apery", "quartic_mirror", "f32_half", "cosmo_box_sigma", "cosmo_box_s"]
CERT_KINDS = ("OPERATOR", "MONODROMY", "LATTICE", "LEAN")
STEP_OF_KIND = {"OPERATOR": "pfop", "MONODROMY": "monodromy", "LATTICE": "lattice", "LEAN": "leangen"}
STEP_ORDER = ["pfop", "monodromy", "lattice", "leangen"]
STEP_FILE = {"pfop": "pfop.py", "monodromy": "monodromy.sage", "lattice": "lattice.py", "leangen": "leangen.py"}
FAILING_VERDICT = re.compile(r"FAIL|ERROR|NOT_MET", re.I)
STEP_TIMEOUT = {"pfop": 1800, "monodromy": 14400, "lattice": 7200, "leangen": 3600}
GENUS_HELPER = os.path.join(HERE, "genus_helper.sage")

EXIT_OK, EXIT_MISMATCH, EXIT_REFUSED, EXIT_ERROR, EXIT_INCOMPLETE = 0, 1, 2, 3, 4

PASS_STATUSES = ("pass", "pass_recomputed_from_loaded", "pass_loaded_self")
COMPARES = ("eq", "string", "gt0", "nonzero", "nonempty", "set", "subset", "keys", "genus", "smith_of", "sympy_eq",
            "not_reproduced")
# integration fix 2026-12-10 (R5 cosmo box): compare modes for certificate values that are not directly comparable
# (labels by factor polynomial, prose lattice names, labels by singular point, booleans). See _compare_values_r5.
R5_COMPARES = ("scheme_by_factor", "genus_named", "isometry_named", "bool_eq", "bool_neg", "identity_loop",
               "names_to_points", "by_point", "coeff_lists_sympy_eq", "negative_model_real")
COMPARES = COMPARES + R5_COMPARES

NE_PROUVE_PAS = [
    "La reconnaissance des rationnels se fait à l'intérieur de boules certifiées (rayon < 10^-40, dénominateur ≤ 10^8) :\n"
    "  que ces matrices SOIENT la monodromie de l'opérateur est l'étape de reconnaissance, pas un théorème.",
    "Le réseau d'orbite d'un vecteur MUM n'est pas le réseau transcendant T, sauf si le groupe est le groupe complet (indice 1\n"
    "  dans le modèle) ; T cité reste de tier L.",
    "L'intégralité est PASS(N), une évidence finie, dépendante de la normalisation.",
    "Les énoncés Lean sont des `def … : Prop` non validés ; une preuve scratch par `decide` n'est pas une preuve de record.",
    "Aucune affirmation physique sur le corrélateur ; aucun lien avec le programme K3-DarkMatter.",
    "Producteur = vérificateur.",
]
# defaults of monodromy.sage default_cfg()["recognition"] (used only when the spec does not set them)
RECOGNITION_DEFAULTS = {"max_radius_exp10": -40, "max_denominator": 100000000}


def _fmt_den(d):
    d = int(d)
    k = len(str(d)) - 1
    return "10^%d" % k if d == 10 ** k else str(d)


def ne_prouve_pas(spec):
    """review fix 2026-12-10 (LOW): the « ne prouve pas » items with the recognition thresholds READ FROM THE SPEC
    (monodromy.recognition; defaults of monodromy.sage default_cfg otherwise), not hard-coded."""
    rec = dict(RECOGNITION_DEFAULTS)
    rec.update(((spec.get("monodromy") or {}).get("recognition")) or {})
    first = NE_PROUVE_PAS[0].replace("rayon < 10^-40, dénominateur ≤ 10^8",
                                     "rayon < 10^%d, dénominateur ≤ %s" % (int(rec["max_radius_exp10"]),
                                                                          _fmt_den(rec["max_denominator"])))
    return [first] + NE_PROUVE_PAS[1:] + [
        "Le lacet à l'infini est construit sur un chemin explicite, mais sa classe d'homotopie (le mot exact dans le\n"
        "  groupe fondamental) n'est pas enregistrée ; s'il n'est pas MUM, il n'est pas traité comme une pointe."]
AUDIT_HEADINGS = ["## Objet", "## Entrées épinglées", "## Prédiction fixée avant le calcul", "## Ce qui a été calculé",
                  "## Contrôles négatifs", "## Comparaison avec la prédiction / avec les certificats existants",
                  "## Lean (brouillon)", "## Ce que ce module ne prouve pas", "## Provenance"]


class ComparatorError(Exception):
    """A comparator error (missing key, malformed entry): never a pass."""


# ----------------------------------------------------------------------------------------------------------------------
# small helpers
# ----------------------------------------------------------------------------------------------------------------------
def _display_path(p):
    """Repo-relative path if inside the repo, else the basename (no absolute path ever leaves this module)."""
    try:
        return common.repo_rel(p)
    except ValueError:
        return os.path.basename(str(p))


def _load_spec(path):
    with open(path, encoding="utf-8") as fh:
        spec = json.load(fh)
    if spec.get("spec_version") != 1:
        raise ValueError("spec_version must be 1")
    if not isinstance(spec.get("name"), str) or not re.fullmatch(r"[a-z0-9_]+", spec["name"]):
        raise ValueError("spec name must match [a-z0-9_]+")
    return spec


def _cert_path(out, name, kind):
    return os.path.join(out, "TBX_%s_%s.json" % (name.upper(), kind))


def _sage_available():
    return shutil.which("sage") is not None


def read_dotted(obj, dotted_key):
    """Dotted-key read (common.get_dotted: list indices and [field=json] selectors); missing -> CertKeyError.

    A component that is literally a key of the current object is taken literally first (toolbox certificates may
    use keys such as 'level2_types[1]'); otherwise the component goes through common.get_dotted.
    """
    node = obj
    for comp in common._split_dotted(dotted_key):
        if isinstance(node, dict) and comp in node:
            node = node[comp]
        else:
            try:
                node = common.get_dotted(node, comp)
            except CertKeyError as e:
                raise CertKeyError("%s (in %r)" % (e.args[0] if e.args else comp, dotted_key)) from None
    return node


def normalise_value(v):
    """Exact normal form used before every comparison.

    int / numeric string -> Fraction(str(v)); bool and float refused (TypeError); non-numeric strings ("PASS(60)") kept;
    lists element-wise; dicts value-wise; None kept.
    """
    if isinstance(v, bool):
        raise TypeError("bool is not comparable as a number: %r" % (v,))
    if isinstance(v, float):
        raise TypeError("float refused (exact arithmetic only): %r" % (v,))
    if v is None:
        return None
    if isinstance(v, (int, Fraction)):
        return Fraction(str(v))
    if isinstance(v, str):
        s = v.strip()
        if re.fullmatch(r"[+-]?\d+(/\d+)?", s):
            return Fraction(s)
        return v
    if isinstance(v, (list, tuple)):
        return [normalise_value(x) for x in v]
    if isinstance(v, dict):
        return {k: normalise_value(x) for k, x in v.items()}
    raise TypeError("cannot normalise %r" % (v,))


def _int_matrix(M):
    rows = common.fr_matrix(M)
    for r in rows:
        for x in r:
            if x.denominator != 1:
                raise ComparatorError("non-integral Gram entry %s" % x)
    return [[int(x) for x in r] for r in rows]


def smith_invariants(G):
    """Invariant factors of an integer matrix by determinantal divisors (exact; fine for rank <= 6)."""
    M = _int_matrix(G)
    n = len(M)
    from math import gcd
    divs = [1]
    for k in range(1, n + 1):
        g = 0
        for rows in combinations(range(n), k):
            for cols in combinations(range(len(M[0])), k):
                d = common.det([[M[r][c] for c in cols] for r in rows])
                g = gcd(g, abs(int(d)))
        if g == 0:
            break
        divs.append(g)
    return [divs[k] // divs[k - 1] for k in range(1, len(divs))]


def _nontrivial(sm):
    return sorted(abs(int(Fraction(str(x)))) for x in sm if abs(Fraction(str(x))) != 1)


def _parse_sign(s):
    m = re.fullmatch(r"\s*\(\s*(\d+)\s*,\s*(\d+)\s*\)\s*", str(s))
    if not m:
        raise ComparatorError("bad sign convention %r" % (s,))
    return [int(m.group(1)), int(m.group(2))]


def _genus_call(req):
    """Run genus_helper.sage via `sage -python` (no preparse artifact); returns the answer dict or raises."""
    if not _sage_available():
        return None
    r = subprocess.run(["sage", "-python", GENUS_HELPER], input=json.dumps(req), capture_output=True, text=True,
                       timeout=600)
    try:
        a = json.loads(r.stdout)
    except ValueError:
        raise ComparatorError("genus_helper gave no JSON (rc %d)" % r.returncode)
    if not a.get("ok"):
        raise ComparatorError("genus_helper refused: %s" % a.get("error"))
    return a


# ----------------------------------------------------------------------------------------------------------------------
# pipeline steps
# ----------------------------------------------------------------------------------------------------------------------
def _step_command(step, spec_path, out, name, lean_scratch):
    py = sys.executable
    mod = os.path.join(HERE, STEP_FILE[step])
    if step == "pfop":
        return [py, mod, "--spec", spec_path, "--out", out]
    if step == "monodromy":
        # integration fix 2026-12-10 (R5): `sage monodromy.sage` preparses into toolbox/monodromy.sage.py, which the module
        # then deletes before re-executing itself with `sage -python`; two concurrent runs race on that shared artifact
        # ("can't open file ... monodromy.sage.py"). Call the unpreparsed path directly: no artifact, same code path.
        return ["sage", "-python", mod, "--operator", _cert_path(out, name, "OPERATOR"), "--spec", spec_path, "--out", out]
    if step == "lattice":
        return [py, mod, "--monodromy", _cert_path(out, name, "MONODROMY"), "--spec", spec_path, "--out", out]
    cmd = [py, mod, "--lattice", _cert_path(out, name, "LATTICE"), "--spec", spec_path, "--out", out]
    if lean_scratch:
        # review fix 2026-12-10: the scratch file lives under <out>/lean_scratch/<name>, never in the repository
        cmd += ["--prove-scratch", "--scratch-dir", os.path.join(out, "lean_scratch", name)]
    return cmd


def _command_display(cmd, out):
    """Command line without absolute paths: the interpreter as python3, the out dir as <out>, others by basename."""
    o = os.path.realpath(out)
    parts = []
    for c in cmd:
        if c == sys.executable:
            parts.append("python3")
        elif os.path.isabs(c) and os.path.realpath(c) == o:
            parts.append("<out>")
        elif os.path.isabs(c) and os.path.realpath(c).startswith(o + os.sep):
            parts.append("<out>/" + os.path.relpath(os.path.realpath(c), o))
        elif os.path.isabs(c):
            parts.append(os.path.basename(c))
        else:
            parts.append(c)
    return " ".join(parts)


def run_step(step, spec_path, out, name, upstream_ok=True, lean_scratch=False):
    """Run one module as a subprocess. Returns a dict {step, status, rc, verdict, certificate, command}.

    status: ok | failed | SKIP(module absent) | SKIP(upstream not ok) | SKIP(sage unavailable).
    """
    kind = {v: k for k, v in STEP_OF_KIND.items()}[step]
    cert = _cert_path(out, name, kind)
    res = {"step": step, "module": STEP_FILE[step], "certificate": os.path.basename(cert), "rc": None, "verdict": None}
    if not upstream_ok:
        res["status"] = "SKIP(upstream not ok)"
        return res
    if not os.path.exists(os.path.join(HERE, STEP_FILE[step])):
        res["status"] = "SKIP(module absent)"
        return res
    if step == "monodromy" and not _sage_available():
        res["status"] = "SKIP(sage unavailable)"
        return res
    cmd = _step_command(step, spec_path, out, name, lean_scratch)
    res["command"] = _command_display(cmd, out)
    logdir = os.path.join(out, "logs", name)   # one log directory per spec (they were overwritten across specs)
    os.makedirs(logdir, exist_ok=True)
    t0 = time.time()
    try:
        env = dict(os.environ)
        if step == "leangen" and lean_scratch:
            root = lean_project_root()
            if root:
                env["LEAN_PROJECT_ROOT"] = root
        r = subprocess.run(cmd, cwd=HERE, capture_output=True, text=True, timeout=STEP_TIMEOUT[step], env=env)
        rc, so, se = r.returncode, r.stdout, r.stderr
    except subprocess.TimeoutExpired as e:
        rc, so, se = -9, str(e.stdout or ""), "TIMEOUT after %d s" % STEP_TIMEOUT[step]
    res["wall_s"] = round(time.time() - t0, 1)
    with open(os.path.join(logdir, step + ".log"), "w", encoding="utf-8") as fh:
        fh.write("$ %s\n--- stdout\n%s\n--- stderr\n%s\n" % (res["command"], so, se))
    res["rc"] = rc
    if step == "leangen" and rc == 3:
        # leangen exit 3 = Lean scratch SKIP (not run): not a failure of the generator, never a pass of Lean
        res["status"] = "SKIP(lean scratch not run)"
        return res
    if rc != 0:
        res["status"] = "failed"
        return res
    if step != "leangen" or os.path.exists(cert):
        if not os.path.exists(cert):
            res["status"] = "failed"
            res["reason"] = "certificate not written"
            return res
        with open(cert, encoding="utf-8") as fh:
            v = json.load(fh).get("verdict")
        res["verdict"] = v
        if isinstance(v, str) and FAILING_VERDICT.search(v):
            res["status"] = "failed"
            return res
    res["status"] = "ok"
    return res


def classify_generator(A):
    """Exact relation type of a rational matrix: identity | reflection (A^2 = 1, det -1, trace n-2) |
    unipotent_index_<m> ((A-1)^m = 0 != (A-1)^(m-1)) | other."""
    n = len(A)
    I = common.identity(n)
    if common.mat_eq(A, I):
        return "identity"
    tr = sum(A[i][i] for i in range(n))
    if common.mat_eq(common.mat_mul(A, A), I) and common.det(A) == -1 and tr == n - 2:
        return "reflection"
    N = common.mat_add(A, common.mat_scale(-1, I))
    P = N
    for m in range(2, n + 1):
        P = common.mat_mul(P, N)
        if all(x == 0 for r in P for x in r):
            return "unipotent_index_%d" % m
    return "other"


def load_existing_monodromy(spec, spec_sha, out, name):
    """--skip-sage loader (self-test only): adapt an existing K3_ASTRO_*_MONODROMY.json into the toolbox shape.

    Copied keys are labelled in key_provenance; det, Smith and evenness of the primitive Gram are recomputed here.
    """
    ref = (spec.get("monodromy") or {}).get("skip_sage_reference")
    if not ref:
        cands = [e.get("certificate") for e in (spec.get("regression") or {}).get("expected", [])
                 if str(e.get("certificate", "")).endswith("_MONODROMY.json")]
        ref = cands[0] if cands else None
    if not ref:
        raise ComparatorError("--skip-sage: no reference K3_ASTRO_*_MONODROMY.json named by the spec")
    src = common.load_cert(ref)
    mum = str((spec.get("monodromy") or {}).get("mum_point", "0"))
    prov = {}
    cert = {"certificate": "TBX_%s_MONODROMY" % name.upper(), "mode": "skip_sage_loaded",
            "producer": "run_target.py loader (self-test only)", "loaded_from": ref,
            "inputs_sha256": common.inputs_sha256([common.repo_path(ref)]), "spec_sha256": spec_sha,
            "verdict": "LOADED_NOT_COMPUTED", "reference_verdict": src.get("verdict")}
    for k in ("R_orbit_basis", "invariant_form_orbit_basis", "base_point"):
        if k in src:
            cert[k] = src[k]
            prov[k] = "copied:%s:%s" % (ref, k)
    if "R_orbit_basis" in src:
        rel = {}
        for lab, A in sorted(src["R_orbit_basis"].items()):
            rel[lab] = classify_generator(common.fr_matrix(A))
            prov["relations.%s" % lab] = "computed_by_run_target_from:%s:R_orbit_basis" % ref
        cert["relations"] = rel
    # review fix 2026-12-10 (HIGH): the infinity loop. Copied when the reference certificate carries it; otherwise a
    # fixture may name an explicit product of the loaded loops (monodromy.sage convention: P = R[w] * P over the order),
    # computed here exactly and labelled as such. Either way lattice.py's R_infinity_orbit_basis branch is exercised.
    inf_word = (spec.get("monodromy") or {}).get("skip_sage_infinity_product")
    if "R_infinity_orbit_basis" in src and src["R_infinity_orbit_basis"] is not None:
        cert["R_infinity_orbit_basis"] = src["R_infinity_orbit_basis"]
        prov["R_infinity_orbit_basis"] = "copied:%s:R_infinity_orbit_basis" % ref
    elif inf_word and "R_orbit_basis" in src:
        n = len(src["R_orbit_basis"][inf_word[0]])
        P = common.identity(n)
        for w in inf_word:
            P = common.mat_mul(common.fr_matrix(src["R_orbit_basis"][w]), P)
        cert["R_infinity_orbit_basis"] = [[str(x) for x in r] for r in P]
        cert["infinity_order"] = {"kind": "product", "order": list(inf_word), "source": "fixture (self-test only)"}
        prov["R_infinity_orbit_basis"] = ("computed_by_run_target_from:%s:R_orbit_basis product %s (fixture word)"
                                          % (ref, "*".join(reversed(inf_word))))
    if "R_infinity_orbit_basis" in cert:
        cert.setdefault("relations", {})["inf"] = classify_generator(common.fr_matrix(cert["R_infinity_orbit_basis"]))
        prov["relations.inf"] = "computed_by_run_target_from:R_infinity_orbit_basis"
    # same relation strings as monodromy.sage exact_relations: a unipotent loop whose index equals that of the MUM loop
    # carries the "(MUM, ...)" suffix that lattice.py reads (review fix 2026-12-10: without it the loader never fed a
    # cusp to lattice.py's per-cusp table)
    rels = cert.get("relations") or {}
    m_mum = rels.get(mum, "")
    if m_mum.startswith("unipotent_index_"):
        mm_ = int(m_mum.split("_")[2])
        for lab in list(rels):
            if rels[lab] == "unipotent_index_%d" % mm_:
                rels[lab] += " (MUM, (A-1)^%d = 0 != (A-1)^%d)" % (mm_, mm_ - 1)
    ol = {}
    if "orbit_lattice_basis" in src:
        ol["basis"] = src["orbit_lattice_basis"]
        prov["orbit_lattice.%s.basis" % mum] = "copied:%s:orbit_lattice_basis" % ref
    if "orbit_lattice_primitive_gram" in src:
        G = src["orbit_lattice_primitive_gram"]
        ol["primitive_gram"] = G
        prov["orbit_lattice.%s.primitive_gram" % mum] = "copied:%s:orbit_lattice_primitive_gram" % ref
        Gi = _int_matrix(G)
        ol["det"] = int(common.det(Gi))
        ol["smith"] = smith_invariants(Gi)
        ol["even"] = all(Gi[i][i] % 2 == 0 for i in range(len(Gi)))
        for k in ("det", "smith", "even"):
            prov["orbit_lattice.%s.%s" % (mum, k)] = "computed_by_run_target_from:%s:orbit_lattice_primitive_gram" % ref
    if ol:
        cert["orbit_lattice"] = {mum: ol}
    if "negative_control_failing_entries" in src:
        cert["negative_control"] = {"failing_entries": src["negative_control_failing_entries"]}
        prov["negative_control.failing_entries"] = "copied:%s:negative_control_failing_entries" % ref
    cert["key_provenance"] = prov
    common.dump_json(cert, _cert_path(out, name, "MONODROMY"))
    return {"step": "monodromy", "module": "run_target.py loader", "status": "ok", "rc": 0,
            "verdict": cert["verdict"], "certificate": os.path.basename(_cert_path(out, name, "MONODROMY")),
            "mode": "skip_sage_loaded", "loaded_from": ref}


# ----------------------------------------------------------------------------------------------------------------------
# comparator
# ----------------------------------------------------------------------------------------------------------------------
def _model_for_key(spec, tb_key):
    """The spec model a toolbox key points at: negative_models.<name>, cross_models.<name>, or the main model."""
    model = ((spec.get("lattice") or {}).get("model")) or None
    if model is None:
        return None, "no model in spec"
    for fam in ("negative_models", "cross_models"):
        m = re.search(r"(?:^|\.)%s\.([^.]+)" % fam, tb_key or "")
        if m:
            hits = [x for x in model.get(fam, []) if m.group(1) in
                    (x.get("name"), "level%s_types%s" % (x.get("level"), x.get("reflection_types")))]
            if len(hits) != 1:
                return None, "%s entry %r not named exactly once in the spec" % (fam, m.group(1))
            return hits[0], "%s.%s" % (fam, m.group(1))
    return model, "model"


def _toolbox_level(cert, tb_dotted):
    """Level recorded in the toolbox certificate on the path to the key (deepest dict carrying 'level'), or None."""
    node, level = cert, None
    for comp in common._split_dotted(tb_dotted):
        if isinstance(node, dict) and "level" in node:
            level = node["level"]
        if comp in ("negative_models", "cross_models"):
            level = None  # a sub-model does not inherit the main model's level
        try:
            node = read_dotted(node, comp)
        except CertKeyError:
            break
    return level


def _static_checks(entry, spec):
    """Checks against the spec alone (they fire even when the toolbox step was skipped). Returns a mismatch reason."""
    tb = entry.get("toolbox") or ""
    if entry.get("level") is not None:
        model, where = _model_for_key(spec, tb)
        if model is None:
            return "level %s stated but %s" % (entry["level"], where)
        if Fraction(str(model.get("level"))) != Fraction(str(entry["level"])):
            return "level mismatch: entry states level %s, spec %s has level %s" % (entry["level"], where,
                                                                                   model.get("level"))
    if "sign_convention" in entry:
        sc = (spec.get("lattice") or {}).get("sign_convention")
        if _parse_sign(sc) != _parse_sign(entry["sign_convention"]):
            return "sign convention mismatch: entry %s, spec %s" % (entry["sign_convention"], sc)
    return None


def compare_expected(entry, spec, out, step_status, mode):
    """Compare one regression.expected entry. Returns a result dict with status in
    pass | pass_recomputed_from_loaded | pass_loaded_self | mismatch | error | SKIP | not_reproduced."""
    res = {k: entry.get(k) for k in ("toolbox", "certificate", "key", "compare", "level", "sign_convention", "note")}
    cmp_ = entry.get("compare")
    try:
        if cmp_ not in COMPARES:
            raise ComparatorError("unknown compare %r" % (cmp_,))
        if cmp_ == "not_reproduced":
            reason = entry.get("reason")
            if not isinstance(reason, str) or not reason.strip():
                raise ComparatorError("not_reproduced entry without a reason")
            # the cited key must still exist: a not_reproduced pointer to nothing is an error
            common.load_cert(entry["certificate"], entry["key"])
            res.update(status="not_reproduced", reason=reason)
            return res
        if (cmp_ == "genus") and "sign_convention" not in entry:
            raise ComparatorError("genus entry without sign_convention")
        has_model = bool((spec.get("lattice") or {}).get("model"))
        if re.search(r"(?<!nonintegral_)index", (entry.get("toolbox") or "") + "." + (entry.get("key") or ""), re.I) and \
                "level" not in entry:
            raise ComparatorError("index entry without a stated level (use \"level\": null when the spec has no model)")
        if "level" in entry and entry["level"] is None and has_model:
            raise ComparatorError("level null although the spec has a model: state the level")
        # expected value from the cited certificate at run time (missing key -> CertKeyError -> error)
        expected = common.load_cert(entry["certificate"], entry["key"])
        res["expected_value"] = expected
        bad = _static_checks(entry, spec)
        if bad:
            res.update(status="mismatch", reason=bad)
            return res
        tb = entry.get("toolbox")
        if not tb or "." not in tb:
            raise ComparatorError("toolbox key must be <KIND>.<dotted.key>, got %r" % (tb,))
        kind, tb_key = tb.split(".", 1)
        if kind not in CERT_KINDS:
            raise ComparatorError("toolbox certificate kind %r not in %s" % (kind, CERT_KINDS))
        tb_key = tb_key.replace("{mum}", str((spec.get("monodromy") or {}).get("mum_point", "0")))
        st = step_status.get(STEP_OF_KIND[kind], {}).get("status", "SKIP(not run)")
        if st != "ok":
            res.update(status="SKIP", reason="step %s: %s" % (STEP_OF_KIND[kind], st))
            return res
        path = _cert_path(out, spec["name"], kind)
        if not os.path.exists(path):
            raise ComparatorError("toolbox certificate %s absent although step ok" % os.path.basename(path))
        with open(path, encoding="utf-8") as fh:
            tcert = json.load(fh)
        try:
            got = read_dotted(tcert, tb_key)
        except CertKeyError as e:
            raise ComparatorError("toolbox %s: %s" % (os.path.basename(path), e.args[0] if e.args else tb_key))
        res["toolbox_value"] = got
        if entry.get("level") is not None:
            tl = _toolbox_level(tcert, tb_key)
            if tl is not None and Fraction(str(tl)) != Fraction(str(entry["level"])):
                res.update(status="mismatch", reason="level mismatch: entry level %s, toolbox certificate level %s"
                           % (entry["level"], tl))
                return res
        if cmp_ in R5_COMPARES:
            ok, why = _compare_values_r5(cmp_, got, expected, entry, tcert)
        else:
            ok, why = _compare_values(cmp_, got, expected, entry)
        if not ok:
            res.update(status="mismatch", reason=why)
            return res
        prov = (tcert.get("key_provenance") or {}).get(tb_key, "")
        if prov.startswith("copied:") and prov.split(":")[1] == entry["certificate"]:
            res.update(status="pass_loaded_self", reason="toolbox value copied by the --skip-sage loader from the same "
                       "certificate: a self-comparison, not evidence")
        elif prov.startswith("computed_by_run_target_from:"):
            res.update(status="pass_recomputed_from_loaded", reason="recomputed by run_target.py from loaded data "
                       "(%s)" % prov.split(":", 1)[1])
        else:
            res.update(status="pass", reason=why)
        return res
    except (ComparatorError, CertKeyError, FileNotFoundError, TypeError, ValueError, KeyError) as e:
        msg = e.args[0] if e.args else repr(e)
        res.update(status="error", reason="%s: %s" % (type(e).__name__, msg))
        return res


def _leading_form_name(v, pattern=None):
    """'U+<4>+<4>+<-8> (orbit convention); ...' -> 'U+<4>+<4>+<-8>' (the leading token, up to the first space).
    review fix 2026-12-10: 'U + <24>' and 'U ⊕ ⟨12⟩' are normalised first ('+' without spaces, ASCII brackets); an
    optional regex `pattern` (entry key 'name_pattern', group 1) extracts the name from a prose value first."""
    s = str(v).strip()
    if pattern:
        m = re.search(pattern, s)
        if not m:
            raise ComparatorError("name_pattern %r not found in %r" % (pattern, s[:120]))
        s = m.group(1)
    s = s.replace("⊕", "+").replace("⟨", "<").replace("⟩", ">")
    s = re.sub(r"\s*\+\s*", "+", s).strip()
    if not s:
        raise ComparatorError("empty lattice name")
    return s.split()[0].rstrip(";,")


def _form_gram(name):
    import lattice  # sibling module: parse_normal_form (no Sage needed)
    return lattice.parse_normal_form(name)


def _poly_key(lab, var):
    """Certificate factor label ('26S^4-41S^2+47', '-1', '0', 'inf') -> primitive integer coefficient tuple (lowest degree
    first, positive leading coefficient) or 'inf'. A bare rational r stands for the factor (var - r)."""
    import sympy
    if lab == "inf":
        return "inf"
    X = sympy.Symbol(var)
    if re.fullmatch(r"[+-]?\d+(/\d+)?", lab.strip()):
        e = X - sympy.Rational(lab.strip())
    else:
        e = sympy.sympify(re.sub(r"(\d)([A-Za-z])", r"\1*\2", lab.replace("^", "**")), locals={var: X})
    P = sympy.Poly(sympy.expand(e), X)
    cs = [sympy.Rational(c) for c in reversed(P.all_coeffs())]
    den = 1
    for c in cs:
        den = sympy.ilcm(den, c.q)
    ci = [int(c * den) for c in cs]
    g = 0
    for c in ci:
        g = sympy.igcd(g, c)
    ci = [c // g for c in ci]
    if ci[-1] < 0:
        ci = [-c for c in ci]
    return tuple(ci)


def _compare_values_r5(cmp_, got, expected, entry, tcert):
    """Integration fix 2026-12-10 (R5 cosmo box). Exact compare modes:
    scheme_by_factor   toolbox riemann_scheme {label: {coefficients, exponents}} vs certificate {factor label: exponents};
                       labels mapped through the primitive factor polynomial (entry 'variable' = certificate variable),
                       exponent MULTISETS compared exactly (Fraction), key sets must be equal;
    genus_named        toolbox Gram vs a lattice NAME (string, or list of strings; leading token of a prose string),
                       genus equality via genus_helper.sage, both signatures equal to entry 'sign_convention';
    isometry_named     toolbox normal_form {found, verified, target} vs a lattice name: found and verified and same
                       block-diagonal Gram for the two names;
    bool_eq / bool_neg toolbox bool equal to / the negation of the certificate bool;
    identity_loop      entry 'point' is in the toolbox list (loops containing the identity) and every certificate value
                       (norms of N, N^2, N^3 printed with 5 decimals) is exactly 0;
    names_to_points    toolbox loop names (minus entry 'exclude') mapped to the toolbox singular_points strings, as a set,
                       equal to the certificate list of point strings (both printed by Sage CC; label identification);
    by_point           toolbox {loop name: value} vs certificate {loop name: value}: names matched through the two
                       certificates' singular_points strings (entry 'certificate_points_key'), bijection required, values
                       compared exactly;
    coeff_lists_sympy_eq  toolbox integer coefficient lists (lowest degree first) vs certificate polynomial strings in
                       entry 'variable', sympy equality coefficient by coefficient."""
    if cmp_ == "scheme_by_factor":
        var = entry.get("variable")
        if not var:
            raise ComparatorError("scheme_by_factor needs 'variable'")
        a = {}
        for lab, d in got.items():
            k = "inf" if lab == "inf" else tuple(int(x) for x in d["coefficients"])
            a[k] = sorted(Fraction(str(e)) for e in d["exponents"])
        b = {_poly_key(lab, var): sorted(Fraction(str(e)) for e in ex) for lab, ex in expected.items()}
        if set(a) != set(b):
            return False, "factor sets differ: only toolbox %s, only cert %s" % (sorted(map(str, set(a) - set(b))),
                                                                               sorted(map(str, set(b) - set(a))))
        bad = [str(k) for k in a if a[k] != b[k]]
        return (not bad), ("%d factors, exponent multisets equal" % len(a)) if not bad else "exponents differ at %s" % bad
    if cmp_ == "genus_named":
        sign = _parse_sign(entry["sign_convention"])
        names = expected if isinstance(expected, list) else [expected]
        if not names:
            return False, "no name in the certificate"
        G1 = _int_matrix(got)
        out = []
        for nm in names:
            nm = _leading_form_name(nm)
            a = _genus_call({"op": "same_genus", "gram1": G1, "gram2": _form_gram(nm)})
            if a is None:
                return None, "sage unavailable"
            s1, s2 = a["genus1"]["signature"], a["genus2"]["signature"]
            if s1 != sign or s2 != sign:
                return False, "signature (%s, %s) not the declared convention %s" % (s1, s2, entry["sign_convention"])
            if not a["same_genus"]:
                return False, "genus differs from %s at %s" % (nm, a.get("differs_at"))
            out.append(nm)
        return True, "same genus as %s" % ", ".join(out)
    if cmp_ == "isometry_named":
        if not (isinstance(got, dict) and got.get("found") is True and got.get("verified") is True):
            return False, "toolbox found no verified explicit isometry"
        nm = _leading_form_name(expected, entry.get("name_pattern"))
        ok = _form_gram(got["target"]) == _form_gram(nm)
        return ok, ("explicit isometry to %s, verified exactly" % nm) if ok else "toolbox target %s != %s" % (
            got["target"], nm)
    if cmp_ == "negative_model_real":
        # review fix 2026-12-10 (HIGH): toolbox negative model {intertwiners, candidates_integral, control} must have 0
        # intertwiners AND be a real control (integral candidates of every type > 0); the certificate value is the
        # verdict of the checker that asserted the same negative control (file:line in the entry note).
        if not isinstance(got, dict):
            raise ComparatorError("negative_model_real needs the toolbox negative-model object, got %r" % (got,))
        if expected != "ALL_EXPECTATIONS_MET":
            return False, "certificate verdict %r is not ALL_EXPECTATIONS_MET" % (expected,)
        if got.get("control") != "real":
            return False, "toolbox negative model is %r (integral candidates %s): a vacuous control is not a pass" % (
                got.get("control"), got.get("candidates_integral"))
        ok = got.get("intertwiners") == 0
        return ok, ("0 intertwiners, real control (integral candidates %s)" % got.get("candidates_integral")) if ok \
            else "%r intertwiners found for a negative model" % (got.get("intertwiners"),)
    if cmp_ in ("bool_eq", "bool_neg"):
        if not isinstance(got, bool) or not isinstance(expected, bool):
            raise ComparatorError("%s needs two booleans (%r, %r)" % (cmp_, got, expected))
        ok = (got == expected) if cmp_ == "bool_eq" else (got != expected)
        return ok, "%s: toolbox %s, certificate %s" % (cmp_, got, expected)
    if cmp_ == "identity_loop":
        pt = entry.get("point")
        zero = all(Fraction(str(x)) == 0 for x in expected)
        ok = pt in got and zero
        return ok, "loop at %s contains the identity (toolbox), certificate norms all 0: %s" % (pt, zero)
    if cmp_ == "names_to_points":
        sp_ = tcert.get("singular_points") or {}
        ex = set(entry.get("exclude") or [])
        a = sorted(sp_[n] for n in got if n not in ex)
        b = sorted(str(x) for x in expected)
        return a == b, ("%d points, same strings" % len(a)) if a == b else "points differ: %s vs %s" % (a, b)
    if cmp_ == "by_point":
        sp_t = tcert.get("singular_points") or {}
        sp_c = common.load_cert(entry["certificate"], entry["certificate_points_key"])
        inv_c = {}
        for k, v in sp_c.items():
            if v in inv_c:
                raise ComparatorError("certificate singular_points not injective at %s" % v)
            inv_c[v] = k
        mapped = {}
        for k, v in got.items():
            pk = inv_c.get(sp_t.get(k))
            if pk is None:
                return False, "toolbox loop %s (%s) has no certificate counterpart" % (k, sp_t.get(k))
            mapped[pk] = v
        if set(mapped) != set(expected):
            return False, "label sets differ after mapping: %s vs %s" % (sorted(mapped), sorted(expected))
        bad = [k for k in mapped if normalise_value(mapped[k]) != normalise_value(expected[k])]
        return (not bad), ("%d loops matched by point, values equal" % len(mapped)) if not bad else "differ at %s" % bad
    if cmp_ == "coeff_lists_sympy_eq":
        import sympy
        X = sympy.Symbol(entry["variable"])
        if len(got) != len(expected):
            return False, "lengths differ (%d, %d)" % (len(got), len(expected))
        for j, (c, e) in enumerate(zip(got, expected)):
            p = sum(sympy.Integer(int(x)) * X ** i for i, x in enumerate(c))
            if sympy.expand(p - sympy.sympify(str(e), locals={entry["variable"]: X})) != 0:
                return False, "coefficient %d differs" % j
        return True, "%d coefficients sympy-equal" % len(got)
    raise ComparatorError("unhandled compare %r" % cmp_)


def _compare_values(cmp_, got, expected, entry):
    if cmp_ in ("eq", "string"):
        if cmp_ == "string":
            return (str(got) == str(expected)), "string compare"
        a, b = normalise_value(got), normalise_value(expected)
        return a == b, ("equal" if a == b else "%r != %r" % (got, expected))
    if cmp_ == "gt0":
        a, b = normalise_value(got), normalise_value(expected)
        ok = isinstance(a, Fraction) and isinstance(b, Fraction) and a > 0 and b > 0
        return ok, "both > 0" if ok else "not both > 0 (%r, %r)" % (got, expected)
    if cmp_ == "nonzero":
        a, b = normalise_value(got), normalise_value(expected)
        ok = a != 0 and b != 0 and a is not None and b is not None
        return ok, "both nonzero" if ok else "zero found (%r, %r)" % (got, expected)
    if cmp_ == "nonempty":
        ok = bool(got) and bool(expected)
        return ok, "both non-empty" if ok else "empty found"
    if cmp_ in ("set", "subset"):
        a = {common.canonical_json(normalise_value(x)) for x in got}
        b = {common.canonical_json(normalise_value(x)) for x in expected}
        ok = (a == b) if cmp_ == "set" else (a <= b)
        return ok, "%s compare" % cmp_ if ok else "%s compare failed: only toolbox %s, only cert %s" % (
            cmp_, sorted(a - b), sorted(b - a))
    if cmp_ == "keys":
        if not isinstance(got, dict) or not isinstance(expected, dict):
            raise ComparatorError("keys compare needs two objects")
        ok = set(got) == set(expected)
        return ok, "same key set" if ok else "key sets differ: %s vs %s" % (sorted(got), sorted(expected))
    if cmp_ == "smith_of":
        sm_exp = smith_invariants(expected)
        ok = _nontrivial(got) == _nontrivial(sm_exp)
        return ok, ("nontrivial Smith %s" % _nontrivial(sm_exp)) if ok else "Smith %s vs %s" % (got, sm_exp)
    if cmp_ == "genus":
        sign = _parse_sign(entry["sign_convention"])
        G1 = _int_matrix(got)
        G2 = _int_matrix(expected)
        if entry.get("certificate_negate"):
            G2 = [[-x for x in r] for r in G2]
        a = _genus_call({"op": "same_genus", "gram1": G1, "gram2": G2})
        if a is None:
            return None, "sage unavailable"
        s1, s2 = a["genus1"]["signature"], a["genus2"]["signature"]
        if s1 != sign or s2 != sign:
            return False, "signature (%s, %s) not the declared convention %s" % (s1, s2, entry["sign_convention"])
        return bool(a["same_genus"]), ("same genus (2-adic %s)" % a["genus1"]["two_adic"]) if a["same_genus"] \
            else "genus differs at %s" % a.get("differs_at")
    if cmp_ == "sympy_eq":
        import sympy
        def tosym(v):
            if isinstance(v, list):
                return [tosym(x) for x in v]
            return sympy.sympify(str(v), rational=True)
        a, b = tosym(got), tosym(expected)
        def eq(x, y):
            if isinstance(x, list) or isinstance(y, list):
                return isinstance(x, list) and isinstance(y, list) and len(x) == len(y) and all(map(eq, x, y))
            return sympy.simplify(x - y) == 0
        ok = eq(a, b)
        return ok, "sympy equal" if ok else "sympy differ"
    raise ComparatorError("unhandled compare %r" % cmp_)


# ----------------------------------------------------------------------------------------------------------------------
# French audit skeleton
# ----------------------------------------------------------------------------------------------------------------------
def _short(v, limit=110):
    s = json.dumps(common._jsonable(v), ensure_ascii=False)
    return s if len(s) <= limit else "(voir certificat)"


def _flatten(obj, prefix="", depth=0, max_depth=3):
    if isinstance(obj, dict) and depth < max_depth and obj:
        for k in sorted(obj):
            if k in ("key_provenance", "inputs_sha256", "spec_sha256"):
                continue
            yield from _flatten(obj[k], prefix + "." + k if prefix else k, depth + 1, max_depth)
    else:
        yield prefix, obj


def _md_cell(s):
    return str(s).replace("|", "\\|").replace("\n", " ")


def write_audit_fr(spec, spec_path, out, steps, results, mode):
    """Write AUDIT_<NAME>.md. Every value in a table is read from a certificate (toolbox or cited); prose left blank."""
    name = spec["name"].upper()
    pred = spec.get("prediction_fixed_before_run")
    tier = "confirmation" if pred else "X (exploratoire)"
    op = spec.get("operator") or {}
    pin = op.get("source_pin") or {}
    L = ["# Audit %s (boîte à outils K3-Astro) — %s" % (name, tier), "",
         "Mode d'exécution : **%s**. Squelette écrit par `run_target.py` ; les sections en prose sont à rédiger." % mode,
         ""]
    L += ["## Objet", "", "<!-- à rédiger -->", ""]
    L += ["## Entrées épinglées", "", "| champ | valeur |", "|---|---|",
          "| opérateur (affichage, non lu par le code) | %s |" % _md_cell(op.get("display", "")),
          "| forme, variable | %s, %s |" % (_md_cell(op.get("form")), _md_cell(op.get("variable"))),
          "| coefficients (entrée de la spec) | `%s` |" % _md_cell(json.dumps(op.get("coefficients"))),
          "| source (article) | %s |" % _md_cell(pin.get("paper", "")),
          "| emplacement dans la source | %s |" % _md_cell(pin.get("paper_location", "")),
          "| transcription du dépôt | `%s` |" % _md_cell(json.dumps(pin.get("repo_transcription"), ensure_ascii=False)),
          "| transformations | `%s` |" % _md_cell(json.dumps(op.get("transforms", []), ensure_ascii=False)),
          "| spec | `%s` (sha256 `%s`) |" % (_display_path(spec_path), common.spec_sha256(spec)), ""]
    L += ["## Prédiction fixée avant le calcul", ""]
    if pred:
        L += ["> %s" % pred.get("text", ""), "", "Commit `%s`, source `%s`." % (pred.get("commit"), pred.get("source")),
              ""]
    else:
        L += ["Aucune : exploratoire (tier X).", ""]
    L += ["## Ce qui a été calculé", "", "| invariant | valeur | certificat : clé |", "|---|---|---|"]
    neg_rows = []
    certs_present = []
    for kind in CERT_KINDS:
        p = _cert_path(out, spec["name"], kind)
        if not os.path.exists(p):
            continue
        certs_present.append(p)
        with open(p, encoding="utf-8") as fh:
            c = json.load(fh)
        for k, v in _flatten(c):
            row = (k, _short(v), "`%s` : `%s`" % (os.path.basename(p), k))
            if "negative" in k.lower():
                neg_rows.append(row)
            else:
                L.append("| %s | %s | %s |" % tuple(_md_cell(x) for x in row))
    if not certs_present:
        L.append("| — | aucun certificat de la boîte à outils | — |")
    L += ["", "Étapes : " + ", ".join("%s = %s" % (s["step"], s["status"]) for s in steps), ""]
    L += ["## Contrôles négatifs", "", "| contrôle | attendu | obtenu (certificat : clé) |", "|---|---|---|"]
    nc = (spec.get("monodromy") or {}).get("negative_control") or {}
    for k, val, ref in neg_rows:
        att = ("échec : %s" % nc.get("expect")) if "negative_control" in k else "échec attendu (voir spec)"
        L.append("| %s | %s | %s %s |" % (_md_cell(k), _md_cell(att), _md_cell(val), _md_cell(ref)))
    for r in results:
        if "negative" in str(r.get("toolbox") or r.get("key")):
            L.append("| comparateur : %s | %s (%s) | %s |" % (_md_cell(r.get("toolbox")), _md_cell(r.get("compare")),
                                                            _md_cell(r.get("key")), _md_cell(r.get("status"))))
    if not neg_rows and not any("negative" in str(r.get("toolbox") or r.get("key")) for r in results):
        L.append("| — | — | aucun contrôle négatif disponible dans les certificats présents |")
    L += ["", "## Comparaison avec la prédiction / avec les certificats existants", "",
          "| clé boîte à outils | valeur | attendu (certificat : clé) | comparaison | niveau | statut | raison |",
          "|---|---|---|---|---|---|---|"]
    for r in results:
        L.append("| %s | %s | %s `%s` : `%s` | %s | %s | %s | %s |" % (
            _md_cell(r.get("toolbox")), _md_cell(_short(r.get("toolbox_value"))) if "toolbox_value" in r else "—",
            _md_cell(_short(r.get("expected_value"))) if "expected_value" in r else "—",
            _md_cell(os.path.basename(str(r.get("certificate")))), _md_cell(r.get("key")), _md_cell(r.get("compare")),
            _md_cell(r.get("level", "—")), _md_cell(r.get("status")), _md_cell(r.get("reason", ""))))
    if not results:
        L.append("| — | — | — | — | — | — | aucune entrée `regression.expected` |")
    L += ["", "`pass_loaded_self` = valeur copiée par le chargeur `--skip-sage` depuis le certificat comparé (auto-"
          "comparaison, pas une preuve) ; `SKIP` = étape absente ou non exécutée, jamais compté comme réussite.", "",
          "<!-- à rédiger -->", ""]
    L += ["## Lean (brouillon)", ""]
    lean = _cert_path(out, spec["name"], "LEAN")
    if os.path.exists(lean):
        with open(lean, encoding="utf-8") as fh:
            lc = json.load(fh)
        L += ["| clé | valeur | certificat : clé |", "|---|---|---|"]
        for k, v in _flatten(lc, max_depth=2):
            L.append("| %s | %s | `%s` : `%s` |" % (_md_cell(k), _md_cell(_short(v)), os.path.basename(lean), k))
    else:
        L.append("SKIP : pas de `%s` (étape leangen : %s)." % (os.path.basename(lean),
                 next((s["status"] for s in steps if s["step"] == "leangen"), "non exécutée")))
    L += ["", "## Ce que ce module ne prouve pas", ""] + ["- " + b for b in ne_prouve_pas(spec)] + [""]
    L += ["## Provenance", "", "| élément | valeur |", "|---|---|",
          "| spec | `%s` |" % _display_path(spec_path), "| spec_sha256 | `%s` |" % common.spec_sha256(spec),
          "| mode | %s |" % mode]
    for p in certs_present:
        L.append("| `%s` | sha256 `%s` |" % (os.path.basename(p), common.file_sha256(p)))
    for s in steps:
        L.append("| étape %s | %s ; rc %s ; `%s` |" % (s["step"], s["status"], s.get("rc"),
                                                     _md_cell(s.get("command") or s.get("module"))))
    L += ["", "Generated-by: run_target.py (Claude Opus 5.5) | Verified-by: — (producteur = vérificateur) | "
          "Reviewed-by: —", ""]
    path = os.path.join(out, "AUDIT_%s.md" % name)
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(L))
    return path


# ----------------------------------------------------------------------------------------------------------------------
# driver
# ----------------------------------------------------------------------------------------------------------------------
def _exit_code(steps, results, regression_mode):
    st = [r["status"] for r in results]
    if "error" in st:
        return EXIT_ERROR
    if "mismatch" in st or any(s["status"] == "failed" for s in steps):
        return EXIT_MISMATCH
    if regression_mode and "SKIP" in st:
        return EXIT_MISMATCH
    if regression_mode and any(s["status"].startswith("SKIP(lean") for s in steps):
        return EXIT_MISMATCH
    if "SKIP" in st or any(s["status"].startswith("SKIP") for s in steps):
        return EXIT_INCOMPLETE
    return EXIT_OK


def run_spec(spec_path, out, skip_sage=False, mode="full", lean_scratch=False, regression_mode=False):
    """Run one spec end to end into `out` (already guarded). Returns (exit_code, summary dict)."""
    spec = _load_spec(spec_path)
    name = spec["name"]
    sha = common.spec_sha256(spec)
    steps, ok = [], True
    for step in STEP_ORDER:
        if step == "monodromy" and skip_sage:
            try:
                s = load_existing_monodromy(spec, sha, out, name) if ok else {"step": step, "status":
                                                                              "SKIP(upstream not ok)"}
            except (ComparatorError, CertKeyError, FileNotFoundError) as e:
                s = {"step": step, "status": "failed", "reason": str(e)}
        else:
            s = run_step(step, spec_path, out, name, upstream_ok=ok, lean_scratch=lean_scratch)
        steps.append(s)
        if s["status"] == "failed":
            ok = False
        elif s["status"].startswith("SKIP") and step in ("pfop", "monodromy") and not skip_sage:
            # downstream modules read these certificates; without them they cannot run
            ok = False
        elif s["status"].startswith("SKIP") and step == "monodromy":
            ok = False
    results = [compare_expected(e, spec, out, {s["step"]: s for s in steps}, mode)
               for e in (spec.get("regression") or {}).get("expected", [])]
    code = _exit_code(steps, results, regression_mode)
    counts = {}
    for r in results:
        counts[r["status"]] = counts.get(r["status"], 0) + 1
    summary = {"name": name, "spec": _display_path(spec_path), "spec_sha256": sha, "mode": mode,
               "steps": [{k: v for k, v in s.items() if k not in ("wall_s",)} for s in steps],
               "entries": results, "counts": counts, "exit_code": code}
    common.dump_json(summary, os.path.join(out, "TBX_%s_COMPARISON.json" % name.upper()))
    write_audit_fr(spec, spec_path, out, steps, results, mode)
    with open(os.path.join(out, "RUNINFO_%s.json" % name.upper()), "w", encoding="utf-8") as fh:
        json.dump({"steps_wall_s": {s["step"]: s.get("wall_s") for s in steps}, "python": sys.version.split()[0],
                   "sage_available": _sage_available()}, fh, indent=1, sort_keys=True)
        fh.write("\n")
    return code, summary


def lean_project_root():
    """$LEAN_PROJECT_ROOT, or None. The regression runs the decide scratch proofs there, in a scratch file under --out.
    (Open-source fix 2026-12-10: the former fallback to a machine-specific sibling directory was removed.)"""
    return os.environ.get("LEAN_PROJECT_ROOT") or None


def regression(out, lean_scratch=True):
    mode = "full" if _sage_available() else "no_sage"
    root = lean_project_root() if lean_scratch else None
    agg = {"mode": mode, "targets": {}, "missing_specs": [],
           "lean_scratch": {"requested": bool(lean_scratch),
                            "lean_project_root": None if not root else os.path.basename(os.path.realpath(root))}}
    codes = []
    for n in REGRESSION_SPECS:
        p = os.path.join(TARGETS_DIR, n + ".json")
        if not os.path.exists(p):
            agg["missing_specs"].append(_display_path(p))
            agg["targets"][n] = {"exit_code": EXIT_ERROR, "error": "spec file absent"}
            codes.append(EXIT_ERROR)
            continue
        try:
            c, s = run_spec(p, out, skip_sage=False, mode=mode, lean_scratch=lean_scratch, regression_mode=True)
        except (ValueError, OSError) as e:
            c, s = EXIT_ERROR, {"error": "%s: %s" % (type(e).__name__, e)}
        agg["targets"][n] = s
        codes.append(c)
    code = EXIT_ERROR if EXIT_ERROR in codes else (EXIT_MISMATCH if any(codes) else EXIT_OK)
    agg["exit_code"] = code
    agg["verdict"] = "ALL_EXPECTATIONS_MET" if code == 0 else "NOT_MET"
    common.dump_json(agg, os.path.join(out, "TBX_REGRESSION.json"))
    return code


# ----------------------------------------------------------------------------------------------------------------------
# self-test
# ----------------------------------------------------------------------------------------------------------------------
def _child(args, cwd=None):
    r = subprocess.run([sys.executable, os.path.realpath(__file__)] + args, cwd=cwd or HERE, capture_output=True,
                       text=True, timeout=7200)
    return r.returncode, r.stdout, r.stderr


def self_test():
    del common.FAILS[:]
    tmp = tempfile.mkdtemp(prefix="tbx_run_target_")
    try:
        spec_src = FIXTURE_QUARTIC  # the negative controls always use the fixture (known shape)
        targets_quartic = os.path.join(TARGETS_DIR, "quartic_mirror.json")
        print("== quartic spec: %s (mode: skip_sage, self-test only)" % _display_path(spec_src))
        present = {s: os.path.exists(os.path.join(HERE, f)) for s, f in STEP_FILE.items()}
        print("== sibling modules present: %s ; sage: %s" % (present, _sage_available()))

        # unit checks of the comparator primitives
        expect(normalise_value("-24") == normalise_value(-24) == Fraction(-24), "normalise_value: '-24' == -24")
        expect(normalise_value("PASS(60)") == "PASS(60)", "normalise_value keeps 'PASS(N)' strings")
        expect(normalise_value([["1", 2], ["3/4", "x"]]) == [[1, 2], [Fraction(3, 4), "x"]], "normalise_value lists")
        for bad in (True, 0.5):
            try:
                normalise_value(bad)
                expect(False, "normalise_value refuses %r" % (bad,))
            except TypeError:
                expect(True, "normalise_value refuses %r" % (bad,))
        expect(smith_invariants([[0, 1, 1], [1, 0, -2], [1, -2, 0]]) == [1, 1, 4],
               "smith_invariants on a rank-3 Gram (cross-check with sympy below)")
        try:
            from sympy import Matrix, ZZ
            from sympy.matrices.normalforms import smith_normal_form
            G = [[2, 4, 4], [-6, 6, 12], [10, -4, -16]]
            sn = smith_normal_form(Matrix(G), domain=ZZ)
            expect(_nontrivial(smith_invariants(G)) == _nontrivial([sn[i, i] for i in range(3)]),
                   "smith_invariants agrees with sympy smith_normal_form on a non-diagonal matrix")
        except ImportError:
            expect(True, "sympy absent: Smith cross-check SKIP (not a pass of the cross-check)")
        expect(read_dotted({"a": [{"k": 1, "v": "x"}]}, "a[k=1].v") == "x", "read_dotted selector")
        expect(read_dotted({"m": {"level2_types[1]": {"i": 0}}}, "m.level2_types[1].i") == 0,
               "read_dotted takes a literal key containing brackets")
        expect(classify_generator(common.fr_matrix([[1, 0], [0, -1]])) == "reflection"
               and classify_generator(common.fr_matrix([[1, 1, 0], [0, 1, 1], [0, 0, 1]])) == "unipotent_index_3"
               and classify_generator(common.fr_matrix([[0, -1], [1, 0]])) == "other",
               "classify_generator: reflection, unipotent index 3, other")

        # P: end to end (skip_sage) into a temp dir
        pos = os.path.join(tmp, "pos")
        common.guard_out(pos)
        code, summ = run_spec(spec_src, pos, skip_sage=True, mode="skip_sage (self-test)")
        name = summ["name"].upper()
        sts = [r["status"] for r in summ["entries"]]
        print("   steps: %s" % [(s["step"], s["status"]) for s in summ["steps"]])
        for r in summ["entries"]:
            print("   entry %-60s %-28s %s" % (r.get("toolbox"), r["status"], r.get("reason", "")))
        # review fix 2026-12-10 (HIGH): any module crash fails the self-test (no "exit 1 because a sibling failed")
        sib_failed = [s for s in summ["steps"] if s["status"] == "failed"]
        expect(code == EXIT_OK and not sib_failed,
               "P quartic end to end: exit 0 and no step failed (exit %d, failed steps %s)"
               % (code, [(s["step"], s.get("rc")) for s in sib_failed]))
        expect(all(s["status"] == "ok" for s in summ["steps"] if s["step"] in ("pfop", "monodromy", "lattice")),
               "P pfop, loader and lattice steps all ok: %s" % [(s["step"], s["status"]) for s in summ["steps"]])
        # the R_infinity_orbit_basis branch of lattice.py (fixture: finite-order infinity loop, must be skipped)
        mono0 = common.load_cert(os.path.join(pos, "TBX_%s_MONODROMY.json" % name))
        latp = os.path.join(pos, "TBX_%s_LATTICE.json" % name)
        lat0 = common.load_cert(latp) if os.path.exists(latp) else {}
        sk = ((lat0.get("model") or {}).get("per_cusp_skipped") or {}).get("inf") or {}
        expect(mono0.get("R_infinity_orbit_basis") is not None and mono0.get("relations", {}).get("inf") == "other"
               and "not MUM" in sk.get("reason", "") and "inf" not in (lat0.get("model") or {}).get("per_cusp", {}),
               "P infinity branch: loader wrote R_infinity_orbit_basis (relation %s), lattice.py skipped it as non-MUM "
               "(%s)" % (mono0.get("relations", {}).get("inf"), sk.get("reason")))
        expect("0" in ((lat0.get("model") or {}).get("per_cusp") or {}),
               "P the MUM loop 0 is in lattice.py's per-cusp table (loader relation carries the MUM suffix)")
        # and the MUM side of the branch: infinity := R_0 (unipotent MUM) must be INCLUDED as a cusp
        spec_inf = json.load(open(spec_src, encoding="utf-8"))
        spec_inf["monodromy"]["skip_sage_infinity_product"] = ["0"]
        pinf_spec = os.path.join(tmp, "inf_mum.json")
        json.dump(spec_inf, open(pinf_spec, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
        pinf = os.path.join(tmp, "pos_inf_mum")
        common.guard_out(pinf)
        ci, si = run_spec(pinf_spec, pinf, skip_sage=True, mode="skip_sage (self-test)")
        lati = common.load_cert(os.path.join(pinf, "TBX_%s_LATTICE.json" % name)) \
            if os.path.exists(os.path.join(pinf, "TBX_%s_LATTICE.json" % name)) else {}
        expect(ci == EXIT_OK and "inf" in ((lati.get("model") or {}).get("per_cusp") or {})
               and not ((lati.get("model") or {}).get("per_cusp_skipped") or {}),
               "P infinity branch (MUM): infinity := R_0 is included in per_cusp (exit %d, steps %s)"
               % (ci, [(s["step"], s["status"]) for s in si["steps"]]))
        expect("mismatch" not in sts and "error" not in sts, "P no mismatch and no comparator error")
        expect(not [s for s in summ["steps"] if s["status"] == "failed" and s["step"] == "monodromy"],
               "P the --skip-sage loader step itself did not fail")
        dep_fail = [r["toolbox"] for r in summ["entries"] if r["status"] == "SKIP"
                    and ("failed" in r.get("reason", "") or "upstream" in r.get("reason", ""))]
        expect(not dep_fail, "P no entry is SKIP because a present module failed (%s)" % dep_fail)
        genuine = [r for r in summ["entries"] if r["status"] in ("pass", "pass_recomputed_from_loaded")]
        expect(len(genuine) >= 1, "P at least one comparison not copied from its own certificate (%d)" % len(genuine))
        nr = [r for r in summ["entries"] if r["status"] == "not_reproduced"]
        expect(all(r.get("reason") for r in nr), "P every not_reproduced entry carries a reason")
        for r in summ["entries"]:
            if r["status"] == "SKIP":
                expect(r.get("reason", "").startswith("step "), "P SKIP has a step reason: %s" % r.get("toolbox"))
        expect(summ["mode"] == "skip_sage (self-test)", "P mode recorded as skip_sage (self-test)")
        mono = common.load_cert(os.path.join(pos, "TBX_%s_MONODROMY.json" % name))
        expect(mono.get("mode") == "skip_sage_loaded" and mono.get("verdict") == "LOADED_NOT_COMPUTED",
               "P loader certificate states it was loaded, not computed")
        audit = open(os.path.join(pos, "AUDIT_%s.md" % name), encoding="utf-8").read()
        expect(all(h in audit for h in AUDIT_HEADINGS), "P audit has every section heading")
        items = ne_prouve_pas(json.load(open(spec_src, encoding="utf-8")))
        expect(all(b.split("\n")[0] in audit for b in items),
               "P audit carries the %d « ne prouve pas » items (thresholds read from the spec)" % len(items))
        spec_thr = json.load(open(spec_src, encoding="utf-8"))
        spec_thr["monodromy"]["recognition"] = {"max_radius_exp10": -45, "max_denominator": 12345}
        expect("rayon < 10^-45, dénominateur ≤ 12345" in ne_prouve_pas(spec_thr)[0],
               "audit thresholds follow the spec (-45, 12345), not a hard-coded value")
        expect("skip_sage (self-test)" in audit, "P audit records the mode")
        expect("/home/" not in audit and tmp not in audit, "P audit has no absolute path")
        # determinism
        pos2 = os.path.join(tmp, "pos2")
        common.guard_out(pos2)
        run_spec(spec_src, pos2, skip_sage=True, mode="skip_sage (self-test)")
        for f in ("TBX_%s_MONODROMY.json" % name, "TBX_%s_COMPARISON.json" % name, "AUDIT_%s.md" % name):
            expect(open(os.path.join(pos, f), "rb").read() == open(os.path.join(pos2, f), "rb").read(),
                   "P %s byte-identical across two runs" % f)

        # extra positive run on targets/quartic_mirror.json when a sibling has written it
        if os.path.exists(targets_quartic):
            pt = os.path.join(tmp, "pos_targets")
            common.guard_out(pt)
            ct, st_ = run_spec(targets_quartic, pt, skip_sage=True, mode="skip_sage (self-test)")
            ts = [r["status"] for r in st_["entries"]]
            dep_t = [r["toolbox"] for r in st_["entries"] if r["status"] == "SKIP"
                     and ("failed" in r.get("reason", "") or "upstream" in r.get("reason", ""))]
            expect("mismatch" not in ts and "error" not in ts and not dep_t,
                   "P' targets/quartic_mirror.json: no mismatch, no error, no SKIP from a failed module (exit %d, %s)"
                   % (ct, st_["counts"]))
        else:
            print("      targets/quartic_mirror.json absent: extra positive run SKIP (not a pass)")

        # level null is accepted only when the spec has no model (cosmo-box style index entries)
        nomodel = {"name": "nomodel", "lattice": {"sign_convention": "(3,2)", "model": None},
                   "monodromy": {"mum_point": "1"}}
        e_ok = {"toolbox": "LATTICE.orbit_spans.x.index_in_L", "certificate": spec_src, "key": "spec_version",
                "compare": "eq", "level": None}
        r = compare_expected(e_ok, nomodel, pos, {}, "self-test")
        expect(r["status"] == "SKIP", "no-model spec: index entry with level null is accepted (status %s, %s)"
               % (r["status"], r.get("reason")))
        r = compare_expected({k: v for k, v in e_ok.items() if k != "level"}, nomodel, pos, {}, "self-test")
        expect(r["status"] == "error", "no-model spec: index entry without any level key is an error")
        spec_q = json.load(open(spec_src, encoding="utf-8"))
        r = compare_expected(dict(e_ok, toolbox="LATTICE.model.index_in_T"), spec_q, pos, {}, "self-test")
        expect(r["status"] == "error", "spec with a model: index entry with level null is an error")

        # N(a): model level changed to 3 -> mismatch, exit 1 captured from a child process
        spec = json.load(open(spec_src, encoding="utf-8"))
        bad = copy.deepcopy(spec)
        bad["lattice"]["model"]["level"] = 3
        bp = os.path.join(tmp, "level3.json")
        json.dump(bad, open(bp, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
        rc, so, se = _child(["--self-test-child", "--skip-sage", "--spec", bp, "--out", os.path.join(tmp, "neg_a")])
        ca = common.load_cert(os.path.join(tmp, "neg_a", "TBX_%s_COMPARISON.json" % name)) \
            if os.path.exists(os.path.join(tmp, "neg_a", "TBX_%s_COMPARISON.json" % name)) else {"entries": []}
        lv = [r for r in ca["entries"] if r["status"] == "mismatch" and "level mismatch" in r.get("reason", "")]
        expect(rc == EXIT_MISMATCH and len(lv) >= 1,
               "NEGATIVE CONTROL (a) model level 3: exit %d (want 1), %d level-mismatch entries" % (rc, len(lv)))

        # N(b): --out k3_astro/certificates refused (exit 2), nothing written there
        before = sorted(os.listdir(common.CERTIFICATES))
        rc, so, se = _child(["--spec", spec_src, "--out", "k3_astro/certificates"], cwd=common.REPO_ROOT)
        after = sorted(os.listdir(common.CERTIFICATES))
        expect(rc == EXIT_REFUSED and "REFUSED" in se and before == after,
               "NEGATIVE CONTROL (b) --out k3_astro/certificates refused: exit %d (want 2), dir unchanged %s"
               % (rc, before == after))

        # N(c): an expected key absent from the certificate -> comparator error (exit 3), not a pass
        badc = copy.deepcopy(spec)
        badc["regression"]["expected"].append({"toolbox": "MONODROMY.orbit_lattice.{mum}.det",
                                               "certificate": badc["regression"]["expected"][0]["certificate"],
                                               "key": "orbit_lattice_det_ABSENT_KEY", "compare": "eq",
                                               "sign_convention": badc["lattice"]["sign_convention"]})
        cp = os.path.join(tmp, "missing_key.json")
        json.dump(badc, open(cp, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
        rc, so, se = _child(["--self-test-child", "--skip-sage", "--spec", cp, "--out", os.path.join(tmp, "neg_c")])
        cc = common.load_cert(os.path.join(tmp, "neg_c", "TBX_%s_COMPARISON.json" % name))
        last = cc["entries"][-1]
        expect(rc == EXIT_ERROR and last["status"] == "error" and "CertKeyError" in last.get("reason", ""),
               "NEGATIVE CONTROL (c) absent expected key: exit %d (want 3), status %s" % (rc, last["status"]))

        # N(d): not_reproduced without a reason -> error
        badd = copy.deepcopy(spec)
        badd["regression"]["expected"].append({"toolbox": None, "certificate": spec["regression"]["expected"][0][
            "certificate"], "key": spec["regression"]["expected"][0]["key"], "compare": "not_reproduced"})
        r = compare_expected(badd["regression"]["expected"][-1], badd, pos, {}, "self-test")
        expect(r["status"] == "error", "NEGATIVE CONTROL (d) not_reproduced without reason is an error")
        # N(e): toolbox-side missing key with the step ok -> error
        r = compare_expected({"toolbox": "MONODROMY.no_such_key", "certificate": spec["regression"]["expected"][0][
            "certificate"], "key": spec["regression"]["expected"][0]["key"], "compare": "eq"}, spec, pos,
            {"monodromy": {"status": "ok"}}, "self-test")
        expect(r["status"] == "error", "NEGATIVE CONTROL (e) toolbox key absent is an error, not a pass")
        # N(f): genus entry without sign convention -> error ; wrong sign convention -> mismatch
        g = dict(next(e for e in spec["regression"]["expected"] if e["compare"] == "genus"))
        g2 = {k: v for k, v in g.items() if k != "sign_convention"}
        r = compare_expected(g2, spec, pos, {"monodromy": {"status": "ok"}}, "self-test")
        expect(r["status"] == "error", "NEGATIVE CONTROL (f1) genus without sign convention is an error")
        g3 = dict(g, sign_convention="(1,2)")
        r = compare_expected(g3, spec, pos, {"monodromy": {"status": "ok"}}, "self-test")
        expect(r["status"] == "mismatch", "NEGATIVE CONTROL (f2) genus under the wrong sign convention is a mismatch")
        if _sage_available():
            g4 = dict(g, certificate_negate=True)
            r = compare_expected(g4, spec, pos, {"monodromy": {"status": "ok"}}, "self-test")
            expect(r["status"] == "mismatch",
                   "NEGATIVE CONTROL (f3) negated certificate Gram fails the declared signature (%s)" % r.get("reason"))
        # N(g): --skip-sage refused outside the self-test, and with --regression
        rc, so, se = _child(["--regression", "--skip-sage", "--out", os.path.join(tmp, "neg_g")])
        expect(rc == EXIT_REFUSED, "NEGATIVE CONTROL (g1) --regression --skip-sage exits 2 (got %d)" % rc)
        rc, so, se = _child(["--spec", spec_src, "--skip-sage", "--out", os.path.join(tmp, "neg_g2")])
        expect(rc == EXIT_REFUSED, "NEGATIVE CONTROL (g2) --skip-sage outside the self-test exits 2 (got %d)" % rc)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    n_fail = len(common.FAILS)
    print("== run_target self-test: %s (%d failures)" % ("PASS" if n_fail == 0 else "FAIL", n_fail))
    return 0 if n_fail == 0 else 1


# ----------------------------------------------------------------------------------------------------------------------
def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--spec")
    ap.add_argument("--out")
    ap.add_argument("--regression", action="store_true")
    ap.add_argument("--skip-sage", action="store_true")
    ap.add_argument("--lean-scratch", action="store_true")
    ap.add_argument("--no-lean-scratch", action="store_true", help="--regression only: do not run the Lean scratch "
                    "decide proofs (default: run them with LEAN_PROJECT_ROOT, see lean_project_root())")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--self-test-child", action="store_true", help=argparse.SUPPRESS)
    a = ap.parse_args(argv)
    if a.self_test:
        return self_test()
    if a.regression and a.skip_sage:
        sys.stderr.write("REFUSED (exit 2): --regression refuses --skip-sage (it would compare a certificate with "
                         "itself)\n")
        return EXIT_REFUSED
    if a.skip_sage and not a.self_test_child:
        sys.stderr.write("REFUSED (exit 2): --skip-sage is allowed only inside the self-test\n")
        return EXIT_REFUSED
    out = common.guard_out(a.out)  # exits 2 on a forbidden --out, before anything runs
    if a.regression:
        return regression(out, lean_scratch=not a.no_lean_scratch)
    if not a.spec:
        ap.error("--spec or --regression is required")
    mode = "skip_sage (self-test)" if a.skip_sage else ("full" if _sage_available() else "no_sage")
    code, _ = run_spec(os.path.abspath(a.spec), out, skip_sage=a.skip_sage, mode=mode, lean_scratch=a.lean_scratch)
    return code


if __name__ == "__main__":
    sys.exit(main())
