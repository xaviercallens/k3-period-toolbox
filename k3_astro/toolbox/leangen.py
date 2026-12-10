#!/usr/bin/env python3
"""
leangen.py — K3-Astro toolbox, module 4: generic Lean `def … : Prop` generator + scratch `decide` runner.

Design: k3_astro/toolbox/DESIGN.md §5. Reuses the header contract and the statement families of
k3_astro/gen_proposed_{apery,banana,quartic}_lattice.py (read, never modified) and the unfold + decide proof style of
k3_astro/K3AstroProofs.lean.

What it does
  * `build_statements(lat, prefix)` turns the integral matrices of a toolbox lattice certificate
    (`TBX_<NAME>_LATTICE.json`, key `integral_matrices_for_lean`, schema below) into statement families
    <P>-1 monodromy relations, <P>-2 form invariance + det, <P>-3 intertwining (model present), <P>-4 index one / index i
    with subL, <P>-5 splittings, <P>-6 overlattices, <P>-N negative control. Every statement is a list of atomic claims
    over small expression trees; the SAME tree is evaluated in exact integer arithmetic here and printed as Lean, so the
    check and the text cannot drift. A false claim raises `LeanGenRefusal` and nothing is written.
  * `render_file(...)` → the text of `PROPOSED_<NAME>_LATTICE.lean` (deterministic, repo-relative paths only).
  * `check_mode(...)` regenerates in memory and compares byte-for-byte with the file in --out (exit 1 if different).
  * `prove_scratch(lean_text, prefix, lean_project_root, scratch_dir)` copies the text into scratch_dir, appends one
    `theorem scratch_<stmt> := by unfold …; decide` per statement, runs `lake env lean` with cwd = $LEAN_PROJECT_ROOT
    (unset ⇒ SKIP, never pass); 5×5 fallback `simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.det_succ_row_zero] <;>
    decide`. Refuses native_decide / sorry / axiom / admit. Writes nothing into the repository. A scratch proof is a check,
    not a proof of record.

Schema of `integral_matrices_for_lean` (all matrices n×n integer lists, rows first; names are short, the prefix is added):
  {"rank": n,
   "generators": [{"name", "M", "kind": "mum"|"reflection"|"other", "unipotent_index"?: m, "doc"?}],
   "products":   [{"name", "word": [g1, g2, …] (= g1*g2*…), "order"?: k, "unipotent_index"?: m, "doc"?}],
   "form": Q, "form_det"?: d, "form_doc"?,
   "model"?: {"level", "gramT", "actions": [{"name", "M", "doc"?}], "intertwiner": P,
              "links": [{"gen", "act", "sign": ±1}], "scale": k,
              "index": i, ("subL", "interInSub", "sub_factor": g, "gramSub", "gramSub_scale": c) when i > 1},
   "splits": [{"name", "matrix_name", "M", "gram": <def short name>, "target", "label"?, "doc"?}],
   "overlattices": [{"basis": B (integer, = den · rational basis), "den", "gram", "det", "doc"?}],
   "tampered": {"name", "base": <generator short name>, "M"}}

CLI:
  python3 leangen.py --lattice DIR/TBX_<NAME>_LATTICE.json --spec S.json --out DIR [--check] [--prove-scratch]
  python3 leangen.py --self-test
No physics claims. Producer = verifier (this file checks what it writes).
Generated-by: Claude Opus 5.5 | Verified-by: assertions in this file (self-test) | Reviewed-by: T0 N
"""
import argparse
import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction as Fr
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
K3 = os.path.dirname(HERE)                       # k3_astro/
REPO = os.path.dirname(K3)
CERTS = os.path.join(K3, "certificates")
FORBIDDEN = ("native_decide", "sorry", "axiom", "admit")
SIMP_FALLBACK = "simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.det_succ_row_zero]"


class LeanGenRefusal(Exception):
    """A statement (or input) is false or malformed: the generator refuses to write."""


# ───────────────────────────── out guard (DESIGN §0.1) ─────────────────────────────

def _local_guard_out(d):
    p = os.path.realpath(d)
    certs = os.path.realpath(CERTS)
    k3 = os.path.realpath(K3)
    tbx = os.path.realpath(HERE)
    repo = os.path.realpath(REPO)
    inside = lambda a, b: a == b or a.startswith(b + os.sep)
    bad = (inside(p, certs) or (inside(p, k3) and not inside(p, tbx)) or p == repo
           or (inside(p, repo) and not inside(p, tbx)))
    if bad:
        print(f"REFUSED --out {d}: inside the repository outside k3_astro/toolbox/ (DESIGN §0.1)", file=sys.stderr)
        sys.exit(2)
    return p


try:                                             # sibling interface (DESIGN §0.1); local fallback if absent
    sys.path.insert(0, HERE)
    from common import guard_out as _common_guard_out  # type: ignore
except Exception:                                # noqa: BLE001 — sibling not there yet
    _common_guard_out = None
finally:
    if sys.path and sys.path[0] == HERE:
        sys.path.pop(0)


def guard_out(d):
    if _common_guard_out is not None:
        _common_guard_out(d)
    return _local_guard_out(d)                   # always also the local rule (strictest of the two)


# ───────────────────────────── exact integer matrices ─────────────────────────────

def ints(M):
    out = []
    for r in M:
        row = []
        for x in r:
            f = Fr(str(x))
            if f.denominator != 1:
                raise LeanGenRefusal(f"non-integral entry {x}")
            row.append(int(f))
        out.append(row)
    n = len(out)
    if any(len(r) != len(out[0]) for r in out):
        raise LeanGenRefusal("ragged matrix")
    return out if n else out


def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def tp(A):
    return [list(r) for r in zip(*A)]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def det(A):
    """Exact determinant (Fraction Gauss), any n."""
    n = len(A)
    M = [[Fr(x) for x in r] for r in A]
    d = Fr(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return 0
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            if f:
                M[r] = [M[r][j] - f * M[c][j] for j in range(n)]
    assert d.denominator == 1
    return int(d)


def lean_matrix(M):
    """Integer matrix → Lean `!![a, b; c, d]`."""
    M = ints(M)
    return "!![" + "; ".join(", ".join(str(v) for v in row) for row in M) + "]"


def lean_def(name, M, doc):
    n = len(M)
    if any(len(r) != n for r in M):
        raise LeanGenRefusal(f"{name}: only square matrices are emitted")
    return f"/-- {doc} -/\ndef {name} : Matrix (Fin {n}) (Fin {n}) ℤ := {lean_matrix(M)}\n"


# ───────────────────────────── expression trees ─────────────────────────────
# ("var", short) ("lit", M) ("one",) ("zero",) ("int", k) ("mul", a, b) ("T", a) ("neg", a) ("sub1", a)
# ("pow", a, k) ("smul", k, a) ("det", a);  claims: ("eq", l, r) ("ne", l, r) ("even_diag", a)

V = lambda s: ("var", s)


def MUL(*xs):
    e = xs[0]
    for x in xs[1:]:
        e = ("mul", e, x)
    return e


def TR(a):
    return ("T", a)


def ev(e, env, n):
    k = e[0]
    if k == "var":
        if e[1] not in env:
            raise LeanGenRefusal(f"unknown matrix {e[1]}")
        return env[e[1]]
    if k == "lit":
        return ints(e[1])
    if k == "one":
        return eye(n)
    if k == "zero":
        return [[0] * n for _ in range(n)]
    if k == "int":
        return int(e[1])
    if k == "mul":
        return mm(ev(e[1], env, n), ev(e[2], env, n))
    if k == "T":
        return tp(ev(e[1], env, n))
    if k == "neg":
        return [[-x for x in r] for r in ev(e[1], env, n)]
    if k == "sub1":
        A = ev(e[1], env, n)
        return [[A[i][j] - int(i == j) for j in range(n)] for i in range(n)]
    if k == "pow":
        A = ev(e[1], env, n)
        P = eye(n)
        for _ in range(e[2]):
            P = mm(P, A)
        return P
    if k == "smul":
        return [[int(e[1]) * x for x in r] for r in ev(e[2], env, n)]
    if k == "det":
        return det(ev(e[1], env, n))
    raise LeanGenRefusal(f"bad expression {e!r}")


def pr(e, P):
    """Print an expression as Lean; P = name prefix."""
    k = e[0]
    if k == "var":
        return f"{P}_{e[1]}"
    if k == "lit":
        return lean_matrix(e[1])
    if k == "one":
        return "1"
    if k == "zero":
        return "0"
    if k == "int":
        return str(int(e[1]))
    if k == "T":
        if e[1][0] != "var":
            raise LeanGenRefusal("transpose of a compound expression is not emitted")
        return pr(e[1], P) + "ᵀ"
    if k == "mul":
        l, r = e[1], e[2]
        ls = pr(l, P) if l[0] in ("var", "T", "mul", "lit") else f"({pr(l, P)})"
        rs = pr(r, P) if r[0] in ("var", "T", "lit") else f"({pr(r, P)})"
        return f"{ls} * {rs}"
    if k == "neg":
        return f"(-({pr(e[1], P)}))"
    if k == "sub1":
        return f"({pr(e[1], P)} - 1)"
    if k == "pow":
        b = e[1]
        bs = pr(b, P) if b[0] in ("var", "sub1") else f"({pr(b, P)})"
        return f"{bs} ^ {e[2]}"
    if k == "smul":
        a = e[2]
        as_ = pr(a, P) if a[0] in ("var", "lit") else f"({pr(a, P)})"
        return f"({int(e[1])} : ℤ) • {as_}"
    if k == "det":
        if e[1][0] != "var":
            raise LeanGenRefusal("det of a compound expression is not emitted")
        return f"{pr(e[1], P)}.det"
    raise LeanGenRefusal(f"bad expression {e!r}")


def claim_holds(c, env, n):
    if c[0] == "eq":
        return ev(c[1], env, n) == ev(c[2], env, n)
    if c[0] == "ne":
        return ev(c[1], env, n) != ev(c[2], env, n)
    if c[0] == "even_diag":
        A = ev(c[1], env, n)
        return all(A[i][i] % 2 == 0 for i in range(len(A)))
    raise LeanGenRefusal(f"bad claim {c!r}")


def claim_text(c, P, n):
    if c[0] == "eq":
        return f"{pr(c[1], P)} = {pr(c[2], P)}"
    if c[0] == "ne":
        return f"{pr(c[1], P)} ≠ {pr(c[2], P)}"
    if c[0] == "even_diag":
        return f"(∀ i : Fin {n}, {pr(c[1], P)} i i % 2 = 0)"
    raise LeanGenRefusal(f"bad claim {c!r}")


def vars_of(e, acc):
    if isinstance(e, tuple):
        if e and e[0] == "var":
            acc.append(e[1])
        elif e and e[0] != "lit":
            for x in e[1:]:
                vars_of(x, acc)
    return acc


# ───────────────────────────── statement families ─────────────────────────────

def _m(lat_entry, key="M"):
    return ints(lat_entry[key])


def build_statements(lat, prefix):
    """Return {"prefix", "rank", "defs": [(short, M, doc)], "statements": [{id, name, doc, claims, text_claims, defs}]}.

    Every claim is evaluated exactly; any false claim raises LeanGenRefusal (nothing is written by the caller)."""
    if not re.fullmatch(r"[A-Z][A-Za-z0-9]*", prefix or ""):
        raise LeanGenRefusal(f"bad prefix {prefix!r}")
    L = lat.get("integral_matrices_for_lean", lat)
    n = int(L["rank"])
    env, defs = {}, []

    def add(short, M, doc):
        M = ints(M)
        if len(M) != n or any(len(r) != n for r in M):
            raise LeanGenRefusal(f"{short}: not {n}×{n}")
        if short in env:
            if env[short] != M:
                raise LeanGenRefusal(f"{short}: defined twice with different values")
            return
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", short):
            raise LeanGenRefusal(f"bad def name {short!r}")
        env[short] = M
        defs.append((short, M, doc))

    stmts = []

    def stmt(sid, suffix, doc, claims):
        if not claims:
            return
        for c in claims:
            if not claim_holds(c, env, n):
                raise LeanGenRefusal(f"{prefix}-{sid} Statement_{prefix}_{suffix}: FALSE claim "
                                     f"`{claim_text(c, prefix, n)}` — refusing to write")
        used = []
        for c in claims:
            vars_of(c, used)
        seen = []
        for u in used:
            if u not in seen:
                seen.append(u)
        stmts.append({"id": f"{prefix}-{sid}", "name": f"Statement_{prefix}_{suffix}", "doc": doc,
                      "claims": claims, "text_claims": [claim_text(c, prefix, n) for c in claims], "defs": seen})

    gens = L.get("generators", [])
    for g in gens:
        add(g["name"], g["M"], g.get("doc", f"Monodromy generator {g['name']} ({g.get('kind', 'other')})."))
    prods = L.get("products", [])
    for p in prods:
        P = eye(n)
        for w in p["word"]:
            if w not in env:
                raise LeanGenRefusal(f"product {p['name']}: unknown letter {w}")
            P = mm(P, env[w])
        add(p["name"], P, p.get("doc", f"Product {' * '.join(p['word'])}, written out."))
    add("formQ", L["form"], L.get("form_doc", "The invariant symmetric bilinear form."))
    if tp(env["formQ"]) != env["formQ"]:
        raise LeanGenRefusal("formQ is not symmetric")
    model = L.get("model")
    if model:
        add("gramT", model["gramT"], model.get("gramT_doc", f"Model Gram matrix of T at level {model.get('level')}."))
        for a in model["actions"]:
            add(a["name"], a["M"], a.get("doc", f"Model action {a['name']} on T."))
        add("interP", model["intertwiner"], model.get("intertwiner_doc", "The intertwiner (orbit lattice → T)."))
        if int(model.get("index", 1)) != 1:
            add("subL", model["subL"], "Sublattice of T reached from the orbit lattice (columns).")
            add("interInSub", model["interInSub"], "`interP` in the basis of `subL`, divided by the factor.")
            add("gramSub", model["gramSub"], "Form of T restricted to `subL`, divided by the content.")
    for s in L.get("splits", []):
        add(s["matrix_name"], s["M"], s.get("doc", f"Basis (columns) splitting the form as {s.get('label', s['name'])}."))
    for k, o in enumerate(L.get("overlattices", [])):
        add(f"ovlB{k}", o["basis"], o.get("doc", f"Overlattice {k}: basis (columns) times {o['den']}."))
        add(f"ovlG{k}", o["gram"], f"Overlattice {k}: Gram matrix.")
    tam = L.get("tampered")
    if tam:
        add(tam["name"], tam["M"], f"Negative control: {tam['base']} with one entry changed.")

    # <P>-1 monodromy relations
    c1 = []
    for g in gens:
        A = V(g["name"])
        if g.get("kind") == "reflection":
            c1 += [("eq", MUL(A, A), ("one",)), ("eq", ("det", A), ("int", -1))]
        elif g.get("kind") == "mum":
            m = g.get("unipotent_index")
            if m is None:
                raise LeanGenRefusal(f"{g['name']}: MUM generator without unipotent_index")
            c1 += [("eq", ("pow", ("sub1", A), m), ("zero",)), ("ne", ("pow", ("sub1", A), m - 1), ("zero",))]
    for p in prods:
        A = V(p["name"])
        c1.append(("eq", A, MUL(*[V(w) for w in p["word"]])))
        if p.get("order"):
            k = int(p["order"])
            c1.append(("eq", ("pow", A, k), ("one",)))
            for q in sorted({k // r for r in range(2, k + 1) if k % r == 0 and _is_prime(r)}):
                c1.append(("ne", ("pow", A, q), ("one",)))
        if p.get("unipotent_index"):
            m = int(p["unipotent_index"])
            c1 += [("eq", ("pow", ("sub1", A), m), ("zero",)), ("ne", ("pow", ("sub1", A), m - 1), ("zero",))]
    stmt("1", "monodromy_relations", "reflections are involutions of determinant −1; MUM generators are maximally unipotent;"
         " products are written out with their order / unipotence.", c1)

    # <P>-2 form invariance + det
    d = det(env["formQ"])
    if "form_det" in L and int(Fr(str(L["form_det"]))) != d:
        raise LeanGenRefusal(f"form_det {L['form_det']} ≠ det(formQ) = {d}")
    c2 = [("eq", MUL(TR(V(g["name"])), V("formQ"), V(g["name"])), V("formQ")) for g in gens]
    c2.append(("eq", ("det", V("formQ")), ("int", d)))
    stmt("2", "form_invariant", f"`formQ` is invariant under every generator and has determinant {d}.", c2)

    # <P>-3 intertwining, <P>-4 index
    if model:
        c3 = []
        for ln in model["links"]:
            lhs = MUL(V("interP"), V(ln["gen"]))
            rhs = MUL(V(ln["act"]), V("interP"))
            c3.append(("eq", lhs, rhs if int(ln["sign"]) == 1 else ("neg", rhs)))
        for a in model["actions"]:
            c3.append(("eq", MUL(TR(V(a["name"])), V("gramT"), V(a["name"])), V("gramT")))
        stmt("3", "intertwining", "the intertwiner conjugates the generators to the model actions (central sign as found);"
             " the model actions preserve the form of T.", c3)
        i = int(model.get("index", 1))
        if i == 1:
            dp = det(env["interP"])
            stmt("4", "index_one", f"the intertwiner is unimodular and carries `formQ` to {model['scale']}·(form of T).",
                 [("eq", ("det", V("interP")), ("int", dp)),
                  ("eq", MUL(TR(V("interP")), V("gramT"), V("interP")), ("smul", int(model["scale"]), V("formQ")))])
            if abs(dp) != 1:
                raise LeanGenRefusal(f"index one claimed but det(interP) = {dp}")
        else:
            ds, du, dg = det(env["subL"]), det(env["interInSub"]), det(env["gramSub"])
            if abs(ds) != i or abs(du) != 1:
                raise LeanGenRefusal(f"index {i} claimed but det(subL) = {ds}, det(interInSub) = {du}")
            stmt("4", f"index_{i}", f"the image of the orbit lattice is {model['sub_factor']}·subL, subL has index {i}"
                 f" in T, and the form of T on subL is {model['gramSub_scale']}·gramSub.",
                 [("eq", V("interP"), ("smul", int(model["sub_factor"]), MUL(V("subL"), V("interInSub")))),
                  ("eq", ("det", V("interInSub")), ("int", du)), ("eq", ("det", V("subL")), ("int", ds)),
                  ("eq", MUL(TR(V("subL")), V("gramT"), V("subL")), ("smul", int(model["gramSub_scale"]), V("gramSub"))),
                  ("eq", ("det", V("gramSub")), ("int", dg))])

    # <P>-5 splittings
    for s in L.get("splits", []):
        M = s["matrix_name"]
        dm = det(env[M])
        if abs(dm) != 1:
            raise LeanGenRefusal(f"split {s['name']}: det = {dm}, not ±1")
        stmt("5", f"split_{s['name']}", f"explicit unimodular splitting as {s.get('label', s['name'])}.",
             [("eq", MUL(TR(V(M)), V(s["gram"]), V(M)), ("lit", ints(s["target"]))), ("eq", ("det", V(M)), ("int", dm))])

    # <P>-6 overlattices
    for k, o in enumerate(L.get("overlattices", [])):
        den = int(o["den"])
        stmt("6", f"overlattice_{k}", f"overlattice {k}: integral even Gram, determinant {o['det']}.",
             [("eq", MUL(TR(V(f"ovlB{k}")), V("formQ"), V(f"ovlB{k}")), ("smul", den * den, V(f"ovlG{k}"))),
              ("eq", ("det", V(f"ovlG{k}")), ("int", int(o["det"]))), ("even_diag", V(f"ovlG{k}"))])

    # <P>-N negative control (a TRUE ≠ statement)
    if tam:
        stmt("N", "negative_form", f"negative control: {tam['base']} with one entry changed does not preserve the form.",
             [("ne", MUL(TR(V(tam["name"])), V("formQ"), V(tam["name"])), V("formQ"))])
    return {"prefix": prefix, "rank": n, "defs": defs, "statements": stmts}


def _is_prime(r):
    return r > 1 and all(r % q for q in range(2, int(r ** 0.5) + 1))


# ───────────────────────────── rendering ─────────────────────────────

def render_file(built, meta):
    """meta: name, namespace, title, summary, provenance (list of repo-relative strings), not_in_lean."""
    P = built["prefix"]
    NAME = meta["name"].upper()
    path = f"k3_astro/PROPOSED_{NAME}_LATTICE.lean"
    prov = "; ".join(meta["provenance"])
    lines = [
        "/-",
        f"  {path} — GENERATED by k3_astro/toolbox/leangen.py; do not edit by hand.",
        "  " + "═" * 80,
        "",
        f"  {meta['title']} DRAFT — NOT VALIDATED, NOT FROZEN. `Statements.lean` is not touched.",
    ]
    lines += ["  " + x for x in _wrap(meta["summary"], 118)]
    lines += ["", ]
    lines += ["  " + x for x in _wrap(f"Every matrix is read from the toolbox certificates ({prov}) and re-checked by the "
                                      "generator in exact arithmetic before writing; none is typed. The generator refuses "
                                      "to write a false statement.", 118)]
    lines += [""]
    lines += ["  " + x for x in _wrap("What these would certify once validated and proved: the ARITHMETIC of these "
                                      "matrices. Not in Lean: " + meta["not_in_lean"], 118)]
    lines += [
        "",
        f"  `def … : Prop` only: no theorem, no `sorry`, no `axiom`. Names carry the prefix {P}_ (the statement lock keys "
        "by short name).",
        "  Generated-by: Claude Opus 5.5 (k3_astro/toolbox/leangen.py) | Verified-by: assertions in leangen.py; "
        "lake env lean (typing) | Reviewed-by: T0 N",
        "  " + "═" * 80,
        "-/",
        "",
        "import Mathlib.LinearAlgebra.Matrix.Notation",
        "import Mathlib.LinearAlgebra.Matrix.Determinant.Basic",
        "import Mathlib.Tactic",
        "",
        f"namespace {meta['namespace']}",
        "",
        "open Matrix",
        "",
    ]
    txt = "\n".join(lines) + "\n"
    for short, M, doc in built["defs"]:
        txt += lean_def(f"{P}_{short}", M, doc)
    txt += "\n"
    for s in built["statements"]:
        body = _join_claims(s["text_claims"])
        txt += f"/-- PROPOSED {s['id']}: {s['doc']} -/\ndef {s['name']} : Prop :=\n{body}\n\n"
    txt += f"end {meta['namespace']}\n"
    bad = forbidden_tokens(txt, extra=("theorem",))
    if bad:
        raise LeanGenRefusal(f"generated text contains forbidden tokens outside comments: {bad}")
    return txt


def _wrap(s, w):
    out, cur = [], ""
    for word in s.split():
        if cur and len(cur) + 1 + len(word) > w:
            out.append(cur)
            cur = word
        else:
            cur = f"{cur} {word}" if cur else word
    if cur:
        out.append(cur)
    return out


def _join_claims(cs):
    lines, cur = [], ""
    for c in cs:
        piece = c if not cur else f" ∧ {c}"
        if cur and len(cur) + len(piece) > 118:
            lines.append(cur + " ∧")
            cur = c
        else:
            cur += piece
    lines.append(cur)
    return "\n".join("  " + x for x in lines)


# ───────────────────────────── forbidden tokens ─────────────────────────────

def strip_comments(text):
    """Remove Lean comments (nested /- … -/, docstrings /-- … -/, line comments --) and string literals."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth and text.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1
            continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        if text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            i = j + 1
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def forbidden_tokens(text, extra=()):
    """Forbidden tokens appearing OUTSIDE comments (word-boundary match). Empty list = clean."""
    code = strip_comments(text)
    found = []
    for t in tuple(FORBIDDEN) + tuple(extra):
        if re.search(r"(?<![A-Za-z0-9_'.])" + re.escape(t) + r"(?![A-Za-z0-9_'])", code):
            found.append(t)
    return found


# ───────────────────────────── --check ─────────────────────────────

def check_mode(txt, path):
    ok = os.path.exists(path) and open(path, "rb").read() == txt.encode("utf-8")
    print("up to date" if ok else "OUT OF DATE", os.path.basename(path))
    return 0 if ok else 1


# ───────────────────────────── scratch prover ─────────────────────────────

EXIT_SKIP = 3          # review fix 2026-12-10: SKIP (Lean scratch not run) is a distinct nonzero exit code


def _lake():
    return shutil.which("lake") or os.path.expanduser("~/.elan/bin/lake")


def parse_statements(lean_text):
    """[(stmt_name, [def names used in its body])] parsed from the text, plus the namespace."""
    code = strip_comments(lean_text)
    ns = re.search(r"^namespace\s+(\S+)", code, re.M)
    out = []
    for m in re.finditer(r"^def\s+(Statement_\w+)\s*:\s*Prop\s*:=(.*?)(?=^def\s|^end\s|\Z)", code, re.M | re.S):
        body = m.group(2)
        defnames = re.findall(r"^def\s+(\w+)\s*:", code, re.M)
        used = []
        for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_]*", body):
            if tok in defnames and not tok.startswith("Statement_") and tok not in used:
                used.append(tok)
        out.append((m.group(1), used))
    return (ns.group(1) if ns else None), out


def _scratch_text(lean_text, ns, stmts, tactic_for):
    th, ranges = [], {}
    base = lean_text.rstrip("\n") + "\n\n"
    line0 = base.count("\n") + 1
    if ns:
        th.append(f"namespace {ns}")
    for name, used in stmts:
        start = line0 + len(th)
        tac = tactic_for(name)
        block = [f"theorem scratch_{name} : {name} := by", f"  unfold {' '.join([name] + used)}", f"  {tac}"]
        th += block
        ranges[name] = (start, start + len(block) - 1)
    if ns:
        th.append(f"end {ns}")
    return base + "\n".join(th) + "\n", ranges


def _run_lean(root, path, heartbeats, recdepth, timeout):
    cmd = [_lake(), "env", "lean", f"-DmaxHeartbeats={heartbeats}", f"-DmaxRecDepth={recdepth}", path]
    try:
        r = subprocess.run(cmd, cwd=root, capture_output=True, text=True, timeout=timeout)
        return r.returncode, r.stdout + r.stderr
    except subprocess.TimeoutExpired as e:
        return 124, f"TIMEOUT after {timeout}s: {e}"


def _errors_by_theorem(out, fname, ranges):
    failed = {}
    for m in re.finditer(r"^(.*?):(\d+):(\d+): error:?(.*)$", out, re.M):
        if not m.group(1).endswith(fname):
            continue
        ln = int(m.group(2))
        hit = [nm for nm, (a, b) in ranges.items() if a <= ln <= b]
        key = hit[0] if hit else "<outside theorems>"
        failed.setdefault(key, []).append(m.group(4).strip()[:200])
    return failed


def prove_scratch(lean_text, prefix, lean_project_root, scratch_dir, heartbeats=4000000, recdepth=16384, timeout=3600):
    """Scratch check by decide (fallback simp … <;> decide). Returns a deterministic result dict; never raises on Lean
    failure. status: SKIP (no LEAN_PROJECT_ROOT) | REFUSED (forbidden token) | PASS (all) | FAIL (some)."""
    res = {"prefix": prefix, "runner": "lake env lean (cwd = $LEAN_PROJECT_ROOT)", "statements": {},
           "note": "scratch check, not a proof of record"}
    bad = forbidden_tokens(lean_text)
    if bad:
        res.update(status="REFUSED", reason=f"forbidden tokens outside comments: {bad}")
        return res
    if not lean_project_root:
        res.update(status="SKIP", reason="LEAN_PROJECT_ROOT unset (this worktree has no .lake)")
        return res
    if not os.path.isdir(os.path.join(lean_project_root, ".lake")):
        res.update(status="SKIP", reason="LEAN_PROJECT_ROOT has no .lake")
        return res
    sd = os.path.realpath(scratch_dir)
    if sd == os.path.realpath(REPO) or sd.startswith(os.path.realpath(REPO) + os.sep):
        res.update(status="REFUSED", reason="scratch_dir inside the repository")
        return res
    # both the literal and the resolved paths are checked: <root>/.lake is a symlink to a data disk on this machine,
    # so realpath alone would let <root>/.lake/x through (found while testing this refusal, 2026-12-10)
    sds = {os.path.abspath(scratch_dir), sd}
    roots = {os.path.abspath(lean_project_root), os.path.realpath(lean_project_root),
             os.path.realpath(os.path.join(lean_project_root, ".lake"))}
    if any(x == r or x.startswith(r + os.sep) for x in sds for r in roots):
        # review fix 2026-12-10: never write a scratch file inside the Lean project (e.g. next to Statements.lean)
        res.update(status="REFUSED", reason="scratch_dir inside LEAN_PROJECT_ROOT")
        return res
    os.makedirs(sd, exist_ok=True)
    ns, stmts = parse_statements(lean_text)
    if not stmts:
        res.update(status="FAIL", reason="no Statement_ defs found")
        return res
    fname = f"Scratch_{prefix}.lean"
    path = os.path.join(sd, fname)
    tactics = {nm: "decide" for nm, _ in stmts}
    for attempt in ("decide", "fallback"):
        txt, ranges = _scratch_text(lean_text, ns, stmts,
                                    lambda nm: tactics[nm] if attempt == "decide" or tactics[nm] == "decide-ok"
                                    else f"({SIMP_FALLBACK}) <;> decide")
        if attempt == "fallback":
            txt, ranges = _scratch_text(lean_text, ns, [(nm, u) for nm, u in stmts if tactics[nm] != "decide-ok"],
                                        lambda nm: f"({SIMP_FALLBACK}) <;> decide")
        bad = forbidden_tokens(txt)
        if bad:
            res.update(status="REFUSED", reason=f"scratch text has forbidden tokens: {bad}")
            return res
        with open(path, "w") as f:
            f.write(txt)
        rc, out = _run_lean(lean_project_root, path, heartbeats, recdepth, timeout)
        failed = _errors_by_theorem(out, fname, ranges)
        outside = failed.pop("<outside theorems>", None)
        res.setdefault("runs", []).append({"attempt": attempt, "exit": rc, "errors_outside_theorems": outside or [],
                                          "failed": sorted(failed)})
        if outside or (rc != 0 and not failed):
            res.update(status="FAIL", reason="Lean error outside the scratch theorems (file does not elaborate)",
                       lean_tail=out[-2000:])
            for nm, _ in stmts:
                res["statements"].setdefault(nm, {"tactic": None, "outcome": "NOT_RUN"})
            return res
        for nm in ranges:
            if nm in failed:
                res["statements"][nm] = {"tactic": "decide" if attempt == "decide" else f"{SIMP_FALLBACK} <;> decide",
                                         "outcome": "FAIL", "errors": failed[nm]}
            else:
                res["statements"][nm] = {"tactic": "decide" if attempt == "decide" else f"{SIMP_FALLBACK} <;> decide",
                                         "outcome": "PASS"}
                tactics[nm] = "decide-ok"
        if not failed:
            break
    res["status"] = "PASS" if all(v["outcome"] == "PASS" for v in res["statements"].values()) else "FAIL"
    return res


# ───────────────────────────── loaders (existing certificates → toolbox lattice shape) ─────────────────────────────

def _load_py(name, file):
    spec = importlib.util.spec_from_file_location(name, os.path.join(K3, file))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def quartic_lattice_from_certificates():
    """Adapt K3_ASTRO_QUARTIC_MONODROMY.json + K3_ASTRO_QUARTIC_LATTICE.json into the toolbox lattice shape (same
    construction as gen_proposed_quartic_lattice.py; model functions from check_k3_astro_orbit_lattice_model.py, read-only)."""
    olm = _load_py("olm_leangen", "check_k3_astro_orbit_lattice_model.py")
    mo = json.load(open(os.path.join(CERTS, "K3_ASTRO_QUARTIC_MONODROMY.json")))
    la = json.load(open(os.path.join(CERTS, "K3_ASTRO_QUARTIC_LATTICE.json")))
    assert mo["verdict"] == "ALL_EXPECTATIONS_MET" and la["verdict"] == "ALL_EXPECTATIONS_MET"
    assert mo["orbit_lattice_basis"] == [["1", "0", "0"], ["0", "1", "0"], ["0", "0", "1"]]
    N = 2
    R0, R1 = (ints(mo["R_orbit_basis"][k]) for k in ("0", "x1"))
    Q = ints(mo["invariant_form_orbit_basis"])
    P = ints(la["link"]["P"])
    gT = [[olm.bil(u, v, N) for v in ((1, 0, 0), (0, 1, 0), (0, 0, 1))] for u in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    Gp = mm(mm(tp(P), gT), P)
    kf = next(Fr(Gp[i][j], Q[i][j]) for i in range(3) for j in range(3) if Q[i][j])
    assert kf.denominator == 1
    e = tuple(map(tuple, la["link"]["e"]))
    s = la["link"]["s"]
    MW = ints(olm.form_action(e, N))
    Tc = ints(olm.form_action(((1, s), (0, 1)), N))
    sg = 1 if mm(P, R1) == mm(MW, P) else -1
    perm = [[0, 1, 0], [1, 0, 0], [0, 0, 1]]
    S = [[la["splitting"]["base_change_columns_f_e_w"][j][i] for j in range(3)] for i in range(3)]
    target4 = [[0, 1, 0], [1, 0, 0], [0, 0, 4]]
    Gperm = mm(mm(tp(perm), gT), perm)
    if mm(mm(tp(S), Gperm), S) != target4:
        S = tp(S)
    PS = mm(perm, S)
    Rbad = [r[:] for r in R1]
    Rbad[0][2] += 1
    return {"integral_matrices_for_lean": {
        "rank": 3,
        "generators": [
            {"name": "R0", "M": R0, "kind": "mum", "unipotent_index": 3,
             "doc": "Recognised monodromy around x = 0 (MUM point), orbit basis."},
            {"name": "R1", "M": R1, "kind": "reflection",
             "doc": "Recognised monodromy around x = 1/256 (a reflection)."}],
        "products": [{"name": "Rinf", "word": ["R1", "R0"], "order": 4,
                      "doc": "Loop around x = ∞: R1 · R0 (loop 0 first), written out."}],
        "form": Q, "form_det": olm.det3(Q), "form_doc": "The invariant symmetric bilinear form, primitive.",
        "model": {"level": N, "gramT": gT, "gramT_doc": "Model of T = U ⊕ ⟨4⟩ (binary forms, level 2).",
                  "actions": [{"name": "actCusp", "M": Tc, "doc": "Model action of the cusp translation on T."},
                              {"name": "actW2", "M": MW, "doc": f"Model action of W₂ = {[list(r) for r in e]} on T."}],
                  "intertwiner": P, "links": [{"gen": "R0", "act": "actCusp", "sign": 1},
                                              {"gen": "R1", "act": "actW2", "sign": sg}],
                  "scale": int(kf), "index": 1},
        "splits": [{"name": "U4", "matrix_name": "splitT", "M": PS, "gram": "gramT", "target": target4,
                    "label": "U ⊕ ⟨4⟩", "doc": "Basis of T (columns) splitting its form as U ⊕ ⟨4⟩."}],
        "tampered": {"name": "R1bad", "base": "R1", "M": Rbad}}}


def cosmo_box_lattice_from_certificates():
    """Rank-5 fixture: K3_ASTRO_COSMO_BOX.json monodromy rewritten in the Z-basis of its orbit lattice (exact Fractions),
    with the primitive Gram and the isometry of K3_ASTRO_COSMO_BOX_LATTICE.json. Exercises rank 5 and the simp fallback."""
    cb = json.load(open(os.path.join(CERTS, "K3_ASTRO_COSMO_BOX.json")))
    cl = json.load(open(os.path.join(CERTS, "K3_ASTRO_COSMO_BOX_LATTICE.json")))
    assert cb["verdict"] == "ALL_EXPECTATIONS_MET" and cl["verdict"] == "ALL_EXPECTATIONS_MET"
    n = 5
    C = tp([[Fr(x) for x in r] for r in cb["orbit_lattice_basis"]])          # columns = basis vectors
    Ci = _inv_fr(C)
    G = ints(cb["orbit_lattice_primitive_gram"])
    gens, seen = [], []
    for key, kind in (("-1", "mum"), ("1", "mum"), ("r0", "reflection"), ("r1", "reflection"), ("r2", "reflection"),
                      ("r3", "reflection")):
        R = [[Fr(x) for x in r] for r in cb["R_orbit_basis"][key]]
        RL = ints(mm(mm(Ci, R), C))
        nm = {"-1": "Rm1", "1": "Rp1"}.get(key, key.upper())
        g = {"name": nm, "M": RL, "kind": kind, "doc": f"Recognised monodromy, loop '{key}', orbit-lattice Z-basis."}
        if kind == "mum":
            g["unipotent_index"] = 3
        gens.append(g)
    iso = cl["isometry"]
    M = tp(ints(iso["M_in_L_basis_columns"]))
    target = mm(mm(tp(M), G), M)
    Rbad = [r[:] for r in gens[2]["M"]]
    Rbad[0][n - 1] += 1
    return {"integral_matrices_for_lean": {
        "rank": n, "generators": gens, "form": G, "form_det": cb["orbit_lattice_det"],
        "form_doc": "Primitive invariant form on the orbit lattice (orbit convention (3,2)).",
        "splits": [{"name": "normal", "matrix_name": "isoM", "M": M, "gram": "formQ", "target": target,
                    "label": iso["target"].split(" (")[0], "doc": "Isometry (columns) to the normal form."}],
        "tampered": {"name": "R0bad", "base": "R0", "M": Rbad}}}


def banana_index4_lattice_from_lean():
    """Index-i fixture: the integer matrices of k3_astro/PROPOSED_BANANA_LATTICE.lean (parsed READ-ONLY; that file is itself
    generated from certificates), arranged in the toolbox shape with model index 4. The factor g and the content are read
    from the file's PB-5 line, not typed. Exercises the <P>-4 index_<i> family on real data (Python side)."""
    txt = open(os.path.join(K3, "PROPOSED_BANANA_LATTICE.lean")).read()
    d, inl = parse_lean_matrices(txt, "")
    code = strip_comments(txt)
    g = int(re.search(r"interP = \((-?\d+) : ℤ\) • \(subL \* interInSub\)", code).group(1))
    c = int(re.search(r"subLᵀ \* gramT \* subL = \((-?\d+) : ℤ\) • gramSub", code).group(1))
    target = inl["Statement_split_U24"][0]
    return {"integral_matrices_for_lean": {
        "rank": 3,
        "generators": [{"name": "R0", "M": d["R0"], "kind": "mum", "unipotent_index": 3},
                       {"name": "R4", "M": d["R4"], "kind": "other"}, {"name": "R16", "M": d["R16"], "kind": "other"},
                       {"name": "Rinf", "M": d["Rinf"], "kind": "mum", "unipotent_index": 3}],
        "form": d["formQ"],
        "model": {"level": 6, "gramT": d["gramT"],
                  "actions": [{"name": "actCusp", "M": d["actCusp"]}, {"name": "actE1", "M": d["actE1"]},
                              {"name": "actE2", "M": d["actE2"]}],
                  "intertwiner": d["interP"],
                  "links": [{"gen": "Rinf", "act": "actCusp", "sign": 1}, {"gen": "R16", "act": "actE1", "sign": -1},
                            {"gen": "R4", "act": "actE2", "sign": -1}],
                  "index": 4, "subL": d["subL"], "interInSub": d["interInSub"], "sub_factor": g,
                  "gramSub": d["gramSub"], "gramSub_scale": c},
        "splits": [{"name": "U24", "matrix_name": "splitQ", "M": d["splitQ"], "gram": "formQ", "target": target,
                    "label": "U ⊕ ⟨24⟩"}],
        "tampered": {"name": "R4bad", "base": "R4", "M": d["R4bad"]}}}


def _inv_fr(A):
    n = len(A)
    M = [[Fr(x) for x in r] + [Fr(int(i == j)) for j in range(n)] for i, r in enumerate(A)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        pv = M[c][c]
        M[c] = [x / pv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c]:
                f = M[r][c]
                M[r] = [M[r][j] - f * M[c][j] for j in range(2 * n)]
    return [r[n:] for r in M]


# ───────────────────────────── parsing a Lean file (read-only) for the self-test ─────────────────────────────

def parse_lean_matrices(text, prefix):
    """{name: int matrix} for every `def X : Matrix … := !![…]`, and {stmt: [int matrices]} for inline !![…] literals."""
    code = strip_comments(text)
    mat = lambda s: [[int(x) for x in row.split(",")] for row in s.split(";")]
    defs = {m.group(1): mat(m.group(2)) for m in re.finditer(r"^def\s+(\w+)\s*:\s*Matrix[^:]*:=\s*!!\[([^\]]*)\]", code, re.M)}
    inline = {}
    for m in re.finditer(r"^def\s+(Statement_\w+)\s*:\s*Prop\s*:=(.*?)(?=^def\s|^end\s|\Z)", code, re.M | re.S):
        inline[m.group(1)] = [mat(x) for x in re.findall(r"!!\[([^\]]*)\]", m.group(2))]
    return defs, inline


# ───────────────────────────── CLI ─────────────────────────────

def meta_from_spec(spec, lat_path_rel):
    name = spec["name"]
    lean = spec.get("lean", {})
    camel = "".join(w.capitalize() for w in name.split("_"))
    op = spec.get("operator", {})
    src = op.get("source_pin", {}).get("paper", "source not pinned")
    return {"name": name, "prefix": lean.get("prefix", camel[:2].upper()),
            "namespace": lean.get("namespace", f"K3Astro.Proposed.{camel}Lattice"),
            "title": f"Toolbox target `{name}`, Lean step.",
            "summary": f"Integer-matrix statements for the operator {op.get('display', '(no display)')} ({src}): the "
                       "recognised monodromy in a Z-basis of its orbit lattice, its invariant form, and (when present) "
                       "the model intertwining, index, splittings, overlattices and a negative control.",
            "provenance": [lat_path_rel],
            "not_in_lean": "that they ARE the monodromy of the operator (recognition inside certified balls, Sage), that "
                           "the model elements generate the named group (explicit words, Python), that the lattice is the "
                           "transcendental lattice of any family (Tier L at best). No physics claim."}


def sha(b):
    return hashlib.sha256(b if isinstance(b, bytes) else b.encode("utf-8")).hexdigest()


def dump_json(obj, path):
    with open(path, "w") as f:
        json.dump(obj, f, indent=1, sort_keys=True, ensure_ascii=False)
        f.write("\n")


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[1])
    ap.add_argument("--lattice")
    ap.add_argument("--spec")
    ap.add_argument("--out")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--prove-scratch", action="store_true")
    ap.add_argument("--scratch-dir", help="directory for Scratch_<P>.lean (default: a fresh temp dir); refused inside "
                                          "the repository or inside LEAN_PROJECT_ROOT")
    ap.add_argument("--self-test", action="store_true")
    a = ap.parse_args(argv)
    if a.self_test:
        return self_test()
    if not (a.lattice and a.spec and a.out):
        ap.error("--lattice, --spec and --out are required")
    out = guard_out(a.out)
    os.makedirs(out, exist_ok=True)
    spec = json.load(open(a.spec))
    lat_bytes = open(a.lattice, "rb").read()
    lat = json.loads(lat_bytes)
    meta = meta_from_spec(spec, f"TBX_{spec['name'].upper()}_LATTICE.json (toolbox --out)")
    try:
        built = build_statements(lat, meta["prefix"])
        txt = render_file(built, meta)
    except LeanGenRefusal as e:
        print("REFUSED:", e, file=sys.stderr)
        return 1
    path = os.path.join(out, f"PROPOSED_{spec['name'].upper()}_LATTICE.lean")
    if a.check:
        return check_mode(txt, path)
    with open(path, "w") as f:
        f.write(txt)
    log = {"certificate": f"TBX_{spec['name'].upper()}_LEAN", "lean_file": os.path.basename(path),
           "lean_sha256": sha(txt), "inputs_sha256": {os.path.basename(a.lattice): sha(lat_bytes)},
           "prefix": meta["prefix"], "namespace": meta["namespace"],
           "statements": [{"id": s["id"], "name": s["name"], "defs": s["defs"], "claims": len(s["claims"])}
                          for s in built["statements"]],
           "producer_equals_verifier": True, "scratch": {"status": "NOT_REQUESTED"}}
    rc = 0
    if a.prove_scratch:
        if a.scratch_dir:
            r = prove_scratch(txt, meta["prefix"], os.environ.get("LEAN_PROJECT_ROOT"), a.scratch_dir)
        else:
            with tempfile.TemporaryDirectory(prefix="leangen_scratch_") as sd:
                r = prove_scratch(txt, meta["prefix"], os.environ.get("LEAN_PROJECT_ROOT"), sd)
        tail = r.pop("lean_tail", None)
        if tail:
            print(tail)
        log["scratch"] = r
        print("scratch:", r["status"], r.get("reason", ""))
        # review fix 2026-12-10 (HIGH): SKIP is not a pass. Exit codes: 0 PASS, 1 FAIL/REFUSED, 3 SKIP (Lean not run)
        rc = {"PASS": 0, "SKIP": EXIT_SKIP}.get(r["status"], 1)
    dump_json(log, os.path.join(out, f"TBX_{spec['name'].upper()}_LEAN.json"))
    print("written", path, "|", len(built["statements"]), "statements")
    return rc


# ───────────────────────────── self-test ─────────────────────────────

def self_test():
    results = []

    def expect(cond, label):
        results.append((bool(cond), label))
        print(("PASS " if cond else "FAIL ") + label)

    QMETA = {"name": "quartic", "namespace": "K3Astro.Proposed.QuarticLattice",
             "title": "Toolbox regression R3 (quartic mirror), Lean step.",
             "summary": "Integer-matrix statements for the quartic-mirror operator θ³ − 4x(4θ+3)(4θ+2)(4θ+1) "
                        "(Klemm–Lerche–Mayr hep-th/9506112): recognised monodromy, invariant form, intertwining with the "
                        "level-2 model, index one, splitting of T.",
             "provenance": ["k3_astro/certificates/K3_ASTRO_QUARTIC_MONODROMY.json",
                            "k3_astro/certificates/K3_ASTRO_QUARTIC_LATTICE.json (adapted by leangen.py)"],
             "not_in_lean": "that they ARE the monodromy (recognition inside certified balls, Sage), that the model "
                            "elements generate Γ₀(2)+ (words, Python), that T is the transcendental lattice (Tier L)."}
    tmp = tempfile.mkdtemp(prefix="leangen_selftest_")
    print("temp dir:", tmp)

    # ── positive: quartic
    lat = quartic_lattice_from_certificates()
    built = build_statements(lat, "PQ")
    txt = render_file(built, QMETA)
    expect(txt == render_file(build_statements(quartic_lattice_from_certificates(), "PQ"), QMETA), "deterministic text")
    expect(forbidden_tokens(txt) == [] and forbidden_tokens(txt, extra=("theorem",)) == [],
           "generated file clean (header mentions sorry/axiom/theorem only inside comments)")
    ref = open(os.path.join(K3, "PROPOSED_QUARTIC_LATTICE.lean")).read()
    rdefs, rinl = parse_lean_matrices(ref, "PQ")
    gdefs, ginl = parse_lean_matrices(txt, "PQ")
    expect(set(rdefs) == set(gdefs), f"matrix def names equal: {sorted(gdefs)}")
    expect(all(rdefs[k] == gdefs.get(k) for k in rdefs), "every emitted !![…] def equals PROPOSED_QUARTIC_LATTICE.lean")
    expect(set(rinl) == set(ginl), f"statement names equal: {sorted(ginl)}")
    expect(all(rinl[k] == ginl.get(k) for k in rinl), "inline !![…] literals in statements equal")
    expect(sum(len(v) for v in ginl.values()) >= 1, "at least one inline literal compared (split target)")
    # write + --check both ways
    out = os.path.join(tmp, "out")
    os.makedirs(out)
    p = os.path.join(out, "PROPOSED_QUARTIC_LATTICE.lean")
    open(p, "w").write(txt)
    expect(check_mode(txt, p) == 0, "--check: unchanged file → exit 0")
    open(p, "a").write(" ")
    expect(check_mode(txt, p) == 1, "--check: one byte appended → exit 1")
    open(p, "w").write(txt)
    # guard_out
    for bad in (CERTS, K3, REPO):
        try:
            guard_out(bad)
            code = 0
        except SystemExit as e:
            code = e.code
        expect(code == 2, f"--out {os.path.relpath(bad, REPO) or '.'} refused with exit 2")
    expect(guard_out(out) == os.path.realpath(out), "--out temp dir accepted")

    # ── rank 5 (cosmo box): families on 5×5, Python side
    try:
        b5 = build_statements(cosmo_box_lattice_from_certificates(), "CB")
        t5 = render_file(b5, dict(QMETA, name="cosmo_box_sigma", namespace="K3Astro.Proposed.CosmoBoxSigmaLattice",
                                   title="Toolbox fixture (cosmo box, rank 5), Lean step."))
        ok5 = forbidden_tokens(t5) == [] and len(b5["statements"]) == 4
    except LeanGenRefusal as e:
        print("  rank-5:", e)
        ok5, t5 = False, None
    expect(ok5, "rank 5: relations, form invariance + det 128, split, negative control asserted and rendered")

    # ── index-4 family (banana, Python side) + its tamper
    try:
        bb = build_statements(banana_index4_lattice_from_lean(), "PB")
        okb = any(s["name"] == "Statement_PB_index_4" for s in bb["statements"]) and \
            forbidden_tokens(render_file(bb, dict(QMETA, name="banana_bkv", namespace="K3Astro.Proposed.BananaLattice"))) == []
    except LeanGenRefusal as e:
        print("  banana index 4:", e)
        okb = False
    expect(okb, "index-i family: banana PB data asserted as Statement_PB_index_4 (subL, factor, content read from file)")
    lb = banana_index4_lattice_from_lean()
    lb["integral_matrices_for_lean"]["model"]["subL"][0][0] += 1
    try:
        build_statements(lb, "PB")
        rb = False
    except LeanGenRefusal as e:
        rb = True
        print("  refused as designed:", str(e)[:150])
    expect(rb, "NEG (a''): subL with one entry changed → LeanGenRefusal")

    # ── negative (a): tampered generator → build_statements raises, nothing written
    lt = quartic_lattice_from_certificates()
    lt["integral_matrices_for_lean"]["generators"][1]["M"][0][2] += 1
    p_neg = os.path.join(tmp, "neg_a", "PROPOSED_QUARTIC_LATTICE.lean")
    raised = False
    try:
        b = build_statements(lt, "PQ")
        os.makedirs(os.path.dirname(p_neg), exist_ok=True)
        open(p_neg, "w").write(render_file(b, QMETA))
    except LeanGenRefusal as e:
        raised = True
        print("  refused as designed:", str(e)[:150])
    expect(raised and not os.path.exists(p_neg), "NEG (a): tampered generator R1 → LeanGenRefusal, no file written")
    lt2 = quartic_lattice_from_certificates()
    lt2["integral_matrices_for_lean"]["model"]["links"][1]["sign"] *= -1
    try:
        build_statements(lt2, "PQ")
        r2 = False
    except LeanGenRefusal:
        r2 = True
    expect(r2, "NEG (a'): wrong central sign of the W₂ link → LeanGenRefusal")

    # ── negative (c): native_decide refused
    poisoned = txt.replace("end K3Astro.Proposed.QuarticLattice",
                           "example : (1 : ℤ) = 1 := by native_decide\n\nend K3Astro.Proposed.QuarticLattice")
    expect(forbidden_tokens(poisoned) == ["native_decide"], "NEG (c): forbidden_tokens flags native_decide")
    rr = prove_scratch(poisoned, "PQ", "/nonexistent-but-irrelevant", tmp)
    expect(rr["status"] == "REFUSED", "NEG (c): prove_scratch refuses text with native_decide (before any Lean run)")
    expect(forbidden_tokens("/- sorry axiom -/\n-- admit\ndef x := 1\n") == [], "comments are not scanned")

    # ── Lean scratch (positive + negative (b))
    root = os.environ.get("LEAN_PROJECT_ROOT")
    lean_status = "SKIP"
    if not root:
        r = prove_scratch(txt, "PQ", root, tmp)
        print(f"SKIP Lean scratch: {r['reason']} (positive and NEG (b) NOT run — SKIP, not pass)")
    else:
        sd = tempfile.mkdtemp(prefix="leangen_lean_", dir=tmp)
        r = prove_scratch(txt, "PQ", root, sd)
        print("  scratch:", json.dumps({k: v for k, v in r.items() if k != "lean_tail"}, ensure_ascii=False)[:900])
        if r.get("lean_tail"):
            print(r["lean_tail"])
        expect(r["status"] == "PASS" and len(r["statements"]) == len(built["statements"]),
               f"Lean scratch: all {len(built['statements'])} PQ statements proved by decide")
        dQ = det(lat["integral_matrices_for_lean"]["form"])
        false_txt = txt.replace("end K3Astro.Proposed.QuarticLattice",
                                f"/-- deliberately FALSE (negative control b) -/\ndef Statement_PQ_false_det : Prop := "
                                f"PQ_formQ.det = {dQ + 1}\n\nend K3Astro.Proposed.QuarticLattice")
        sd2 = tempfile.mkdtemp(prefix="leangen_leanneg_", dir=tmp)
        rf = prove_scratch(false_txt, "PQ", root, sd2)
        st = rf["statements"].get("Statement_PQ_false_det", {})
        others_ok = all(v["outcome"] == "PASS" for k, v in rf["statements"].items() if k != "Statement_PQ_false_det")
        print("  NEG (b) result:", json.dumps(st, ensure_ascii=False)[:400])
        expect(r["status"] == "PASS" and st.get("outcome") == "FAIL" and others_ok and rf["status"] == "FAIL",
               f"NEG (b): theorem for formQ.det = {dQ + 1} fails to elaborate (error inside that theorem; others pass)")
        if t5 is not None and os.environ.get("LEANGEN_RANK5") == "1":
            sd3 = tempfile.mkdtemp(prefix="leangen_lean5_", dir=tmp)
            r5 = prove_scratch(t5, "CB", root, sd3)
            print("  rank-5 scratch:", json.dumps({k: v for k, v in r5.items() if k != "lean_tail"},
                                                  ensure_ascii=False)[:1500])
            expect(r5["status"] == "PASS", "rank 5 scratch (LEANGEN_RANK5=1): all statements proved")
        lean_status = "RUN"
    nfail = sum(1 for ok, _ in results if not ok)
    print(f"\nself-test: {len(results) - nfail}/{len(results)} checks passed; Lean scratch {lean_status}")
    if nfail:
        return 1
    if lean_status == "SKIP":
        # review fix 2026-12-10 (HIGH): the Lean half (positive proofs + NEG (b)) did not run: exit 3, not 0
        print(f"self-test: SKIP (exit {EXIT_SKIP}): Python checks passed, Lean scratch NOT run (set LEAN_PROJECT_ROOT)")
        return EXIT_SKIP
    return 0


if __name__ == "__main__":
    sys.exit(main())
