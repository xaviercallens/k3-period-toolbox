#!/usr/bin/env python3
"""pfop.py — K3-Astro cosmology toolbox, module 1: exact Picard–Fuchs operator ingestion and analysis.

See DESIGN.md §1 (spec format), §1.1 (provenance), §1.2 (transforms), §2 (this module). Named ``pfop`` so that it does not
shadow the stdlib ``operator`` module.

What it does (exact arithmetic only: sympy over QQ and fractions.Fraction; no float enters any decision):
* reads the integer coefficient lists of a spec (θ-form or d-form) and checks them by EQUALITY against the pinned in-repo
  transcription line(s), evaluated in a non-commutative Ore algebra (θ z = z(θ+1), D z = z D + 1) with only the operator
  symbols and the ``args`` of a pinned ``op(...)`` bound (an AST whitelist evaluator: no ``eval``);
* transforms: invert, gauge z^a, scale μ, translate, pushdown z^k (with the independent monomial check), pullback z = s^k;
* Riemann scheme per irreducible factor f of the leading coefficient, computed in ℚ[y]/(f), plus ∞; Fuchsian test;
* apparent singularities: exponent pattern, then the exact series test over ℚ[y]/(f);
* Fuchs relation; Frobenius series at a MUM point with PASS(N) integrality (shape of K3_ASTRO_INTEGRALITY.json);
* sym² root (Almkvist–van Straten W, normalisation of check_k3_astro_symsquare.py) and the partner series;
* quadratic relations among products of a Taylor basis (kernel, rank; any order).

Not a proof of anything: exact symbolic computation by one system, producer = verifier (declared in every certificate).
Exponents alone do not prove MUM or apparentness of the monodromy; module 2 confirms with loops. No physics.

CLI:  python3 pfop.py --spec S.json --out DIR      -> DIR/TBX_<NAME>_OPERATOR.json
      python3 pfop.py --self-test                  (exit 0 iff every check holds and every negative control fails as designed)

Generated-by: Claude Opus 5.5 | Verified-by: controls in --self-test (producer = verifier) | Reviewed-by: —
"""
import ast
import copy
import hashlib
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction

import sympy as sp

HERE = os.path.dirname(os.path.realpath(__file__))
REPO_ROOT = os.path.realpath(os.path.join(HERE, "..", ".."))
CERTS = os.path.join(REPO_ROOT, "k3_astro", "certificates")
sys.path.insert(0, HERE)

try:  # sibling (DESIGN.md §0); local fallbacks keep this module testable on its own
    import common as _common  # noqa: E402
except Exception:  # pragma: no cover - only when common.py is absent
    _common = None

FAILS = []
Z = sp.Symbol("z")          # internal variable symbol (renamed on output to the spec's variable)
R_ = sp.Symbol("r")         # exponent variable of indicial polynomials
Y = sp.Symbol("y")          # class of the root in Q[y]/(f)
NSYM = sp.Symbol("n")       # symbolic exponent in the pushdown monomial check
PRODUCER = "pfop.py (sympy exact + fractions.Fraction); producer = verifier"


def expect(cond, label):
    ok = bool(cond)
    print(("ok    " if ok else "FAIL  ") + label)
    if not ok:
        FAILS.append(label)
    return ok


def _out_refusal(d):
    if _common is not None:
        return _common.out_refusal(d)
    if d is None or str(d).strip() == "":
        return "--out is required"
    p = os.path.realpath(os.path.abspath(str(d)))
    k3 = os.path.join(REPO_ROOT, "k3_astro")
    inside = lambda a, b: a == b or a.startswith(b.rstrip(os.sep) + os.sep)
    if p == REPO_ROOT:
        return "--out resolves to the repository root"
    if inside(p, CERTS):
        return "--out resolves inside k3_astro/certificates/"
    if inside(p, k3) and not inside(p, HERE):
        return "--out resolves inside k3_astro/ outside k3_astro/toolbox/"
    return None


def guard_out(d):
    if _common is not None:
        return _common.guard_out(d)
    reason = _out_refusal(d)
    if reason:
        sys.stderr.write("REFUSED (exit 2): %s: %r\n" % (reason, d))
        sys.exit(2)
    p = os.path.realpath(os.path.abspath(str(d)))
    os.makedirs(p, exist_ok=True)
    return p


def canonical_json(obj):
    if _common is not None:
        return _common.canonical_json(obj)
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def dump_json(obj, path):
    if _common is not None:
        return _common.dump_json(obj, path)
    text = json.dumps(obj, indent=1, sort_keys=True, ensure_ascii=False) + "\n"
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    return text


def _q(v):
    """Exact rational from int / str ('1/100') / sympy Rational; floats refused."""
    if isinstance(v, float):
        raise TypeError("float refused (exact arithmetic only): %r" % (v,))
    if isinstance(v, Fraction):
        return sp.Rational(v.numerator, v.denominator)
    return sp.Rational(str(v).strip())


def _fr(v):
    v = sp.Rational(v)
    return Fraction(int(v.p), int(v.q))


# ======================================================================================================================
# Ore algebra in d-form: an operator is a list c with c[j] the (rational-function) coefficient of D^j, D = d/dz.
# ======================================================================================================================
def op_trim(c):
    c = list(c)
    while len(c) > 1 and sp.simplify(c[-1]) == 0:
        c.pop()
    return c


def op_add(a, b):
    n = max(len(a), len(b))
    return op_trim([sp.cancel((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) for i in range(n)])


def op_scale(s, a):
    return op_trim([sp.cancel(s * x) for x in a])


def op_mul(a, b, x=Z):
    """(Σ a_i D^i)(Σ b_j D^j) = Σ_{i,j,k} C(i,k) a_i b_j^{(k)} D^{i-k+j} (Leibniz)."""
    res = [sp.Integer(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj == 0:
                continue
            d = bj
            for k in range(i + 1):
                if d == 0:
                    break
                res[i - k + j] += math.comb(i, k) * ai * d
                d = sp.diff(d, x)
    return op_trim([sp.cancel(sp.expand(r)) if r != 0 else sp.Integer(0) for r in res])


def op_pow(a, e, x=Z):
    out = [sp.Integer(1)]
    for _ in range(e):
        out = op_mul(out, a, x)
    return out


THETA = [sp.Integer(0), Z]  # θ = z D
DOP = [sp.Integer(0), sp.Integer(1)]


def ops_equal(a, b):
    a, b = op_trim(a), op_trim(b)
    n = max(len(a), len(b))
    pa = list(a) + [0] * (n - len(a))
    pb = list(b) + [0] * (n - len(b))
    return all(sp.simplify(sp.expand(sp.cancel(u - v))) == 0 for u, v in zip(pa, pb))


def poly_from_list(lst, x=Z):
    return sp.Add(*[_q(c) * x ** i for i, c in enumerate(lst)])


def list_from_poly(p, x=Z):
    """Integer/rational coefficient list, lowest degree first (strings for non-integers)."""
    P = sp.Poly(sp.expand(p), x)
    if P.is_zero:
        return [0]
    cs = list(reversed(P.all_coeffs()))
    out = []
    for c in cs:
        c = sp.Rational(c)
        out.append(int(c) if c.q == 1 else str(c))
    return out


def stirling2(j, i):
    return int(sp.functions.combinatorial.numbers.stirling(j, i, kind=2))


def theta_to_d(coeffs_polys):
    """Σ_j c_j(z) θ^j -> d-form, θ^j = Σ_i S(j,i) z^i D^i (Stirling numbers of the 2nd kind)."""
    n = len(coeffs_polys) - 1
    out = [sp.Integer(0)] * (n + 1)
    for j, cj in enumerate(coeffs_polys):
        for i in range(j + 1):
            s = stirling2(j, i)
            if s:
                out[i] += s * cj * Z ** i
    return op_trim([sp.expand(v) for v in out])


def theta_blocks(dop):
    """d-form polynomial operator -> {i: P_i(r)} with L = Σ_i z^i P_i(θ) (z^i on the left; i may be negative)."""
    blocks = {}
    for j, c in enumerate(dop):
        P = sp.Poly(sp.expand(c), Z)
        if P.is_zero:
            continue
        ffj = sp.expand(sp.prod([R_ - t for t in range(j)])) if j else sp.Integer(1)
        for (l,), cf in zip(P.monoms(), P.coeffs()):
            i = l - j
            blocks[i] = sp.expand(blocks.get(i, 0) + cf * ffj)
    return {i: b for i, b in blocks.items() if b != 0}


def to_d_form(coeffs, form):
    """Integer coefficient lists of the spec (θ- or d-form) -> d-form operator (list of sympy polynomials in z)."""
    polys = [poly_from_list(c) for c in coeffs]
    if form == "theta":
        return theta_to_d(polys)
    if form == "d":
        return op_trim([sp.expand(p) for p in polys])
    raise ValueError("unknown form %r" % (form,))


def to_theta_form(dop):
    """d-form polynomial operator -> (θ-form coefficient lists, m) with z^m L = Σ_j c_j(z) θ^j, m >= 0 minimal."""
    blocks = theta_blocks(dop)
    m = max(0, -min(blocks))
    n = len(dop) - 1
    cj = [sp.Integer(0)] * (n + 1)
    for i, b in blocks.items():
        Pb = sp.Poly(b, R_)
        for (k,), cf in zip(Pb.monoms(), Pb.coeffs()):
            cj[k] += cf * Z ** (i + m)
    return [list_from_poly(c) for c in cj], m


def d_form_lists(dop):
    return [list_from_poly(c) for c in dop]


def clear_denominators(dop, x=Z):
    """Rational-function coefficients -> polynomial coefficients (multiply by the lcm of denominators), primitive over Z,
    positive leading coefficient of the leading coefficient. Left multiplication: the solution space is unchanged."""
    nums, dens = [], []
    for c in dop:
        n_, d_ = sp.fraction(sp.cancel(sp.together(c)))
        nums.append(n_)
        dens.append(d_)
    L = sp.Integer(1)
    for d_ in dens:
        L = sp.lcm(L, d_)
    out = [sp.expand(sp.cancel(c * L)) for c in dop]
    return make_primitive(out, x)


def make_primitive(dop, x=Z):
    rat = [sp.Rational(cf) for c in dop for cf in sp.Poly(c, x).coeffs()] if any(c != 0 for c in dop) else [1]
    den = 1
    for v in rat:
        den = sp.ilcm(den, v.q)
    ints = [int(v * den) for v in rat]
    g = 0
    for v in ints:
        g = math.gcd(g, v)
    s = sp.Rational(den, g)
    lead = sp.Poly(dop[-1], x).LC()
    if lead < 0:
        s = -s
    return op_trim([sp.expand(c * s) for c in dop])


def change_variable(dop, phi, w):
    """Operator in z -> operator in w where z = phi(w): D_z = (1/phi'(w)) D_w. Rational coefficients (not cleared)."""
    psi = sp.cancel(1 / sp.diff(phi, w))
    PD = [sp.Integer(0), psi]
    out = [sp.Integer(0)]
    power = [sp.Integer(1)]
    for j, c in enumerate(dop):
        if j > 0:
            power = op_mul(power, PD, w)
        cw = sp.cancel(sp.sympify(c).subs(Z, phi))
        if cw != 0:
            out = op_add(out, [sp.cancel(cw * p) for p in power])
    return out


def _rename(dop, w):
    return [sp.expand(sp.sympify(c).subs(w, Z)) for c in dop]


def invert(dop):
    w = sp.Symbol("w_")
    return clear_denominators(_rename(change_variable(dop, 1 / w, w), w))


def scale(dop, mu):
    """z ↦ μ z: the new operator in w with z = μ w."""
    w = sp.Symbol("w_")
    return clear_denominators(_rename(change_variable(dop, _q(mu) * w, w), w))


def translate(dop, p):
    """Operator in t = z − p (z = t + p)."""
    w = sp.Symbol("w_")
    return clear_denominators(_rename(change_variable(dop, w + _q(p), w), w))


def gauge(dop, a):
    """y = z^a F: the operator z^{-a} L z^{a} (acting on F), cleared of denominators."""
    a = _q(a)
    n = len(dop) - 1
    out = [sp.Integer(0)] * (n + 1)
    for j, c in enumerate(dop):
        for k in range(j + 1):
            ffak = sp.prod([a - t for t in range(k)]) if k else sp.Integer(1)
            if ffak != 0:
                out[j - k] += math.comb(j, k) * c * ffak * Z ** (-k)
    return clear_denominators([sp.cancel(v) for v in out])


def pullback(dop, k):
    """z = s^k (inverse check of pushdown)."""
    w = sp.Symbol("w_")
    return clear_denominators(_rename(change_variable(dop, w ** int(k), w), w))


def pushdown(dop, k):
    """Operator in s = z^k of an operator invariant under z ↦ ζ_k z (generalises check_k3_astro_cosmo_box_s_model.pushdown).

    Chain rule: D_z^i [g(z^k)] = Σ_j c[i][j](z) g^{(j)}(s), with D(a g^{(j)}) = a' g^{(j)} + k z^{k-1} a g^{(j+1)}.
    z^e·L (e in 0..k-1 minimal) has every coefficient a polynomial in z^k; P_j(s) is read off and the polynomial gcd g(s)
    (sympy gcd, integer content included) is removed. Returns dict with P (list of polys in Z standing for s), common
    factor g, multiplier exponent e, and the independent monomial check L[z^{kn}] vs L_s[s^n] for symbolic n.
    """
    k = int(k)
    n = len(dop) - 1
    c = [{0: sp.Integer(1)}]
    for _ in range(1, n + 1):
        prev, new = c[-1], {}
        for j, a in prev.items():
            new[j] = sp.expand(new.get(j, 0) + sp.diff(a, Z))
            new[j + 1] = sp.expand(new.get(j + 1, 0) + k * Z ** (k - 1) * a)
        c.append(new)
    raw = [sp.expand(sum(dop[i] * c[i].get(j, 0) for i in range(n + 1))) for j in range(n + 1)]
    e_found = None
    for e in range(k):
        if all(m[0] % k == 0 for p in raw if p != 0 for m in sp.Poly(sp.expand(Z ** e * p), Z).monoms()):
            e_found = e
            break
    if e_found is None:
        raise ValueError("pushdown: operator is not invariant under z -> zeta_%d z (no multiplier z^e works)" % k)
    S_ = sp.Symbol("s_")
    P = []
    for p in raw:
        poly = sp.Poly(sp.expand(Z ** e_found * p), Z)
        P.append(sp.expand(sum(cf * S_ ** (m[0] // k) for m, cf in zip(poly.monoms(), poly.coeffs()))) if not poly.is_zero
                 else sp.Integer(0))
    g = sp.Integer(0)
    for p in P:
        g = sp.gcd(g, p)
    g = sp.factor(g)
    P = [sp.expand(sp.cancel(p / g)) for p in P]
    # independent check on monomials, symbolic n:  z^e L[z^{kn}] = g(z^k) L_s[s^n]|_{s=z^k}
    top = k * n + n
    lhs = sp.expand(Z ** e_found * sum(dop[i] * sp.expand_func(sp.ff(k * NSYM, i)) * Z ** (top - i) for i in range(n + 1)))
    rhs = sp.expand(g.subs(S_, Z ** k) * sum(P[j].subs(S_, Z ** k) * sp.expand_func(sp.ff(NSYM, j)) * Z ** (top - k * j)
                                             for j in range(n + 1)))
    mono_ok = sp.expand(lhs - rhs) == 0
    return {"P": [sp.expand(p.subs(S_, Z)) for p in P], "common_factor": g.subs(S_, Z), "multiplier_exponent": e_found,
            "monomial_check": bool(mono_ok), "k": k}


def apply_transforms(dop, chain):
    """Apply a transform chain (DESIGN §1.2) exactly; returns (operator, record list)."""
    rec = []
    for t in chain or []:
        kind = t["kind"]
        if kind == "invert":
            dop = invert(dop)
        elif kind == "gauge":
            dop = gauge(dop, t["exponent"])
        elif kind == "scale":
            dop = scale(dop, t["mu"])
        elif kind == "translate":
            dop = translate(dop, t["point"])
        elif kind == "pushdown":
            pd = pushdown(dop, t["k"])
            dop = make_primitive(pd["P"])
            rec.append({"kind": "pushdown", "k": pd["k"], "common_factor": str(pd["common_factor"]).replace("z", "s"),
                        "multiplier_exponent": pd["multiplier_exponent"], "monomial_check": pd["monomial_check"]})
            if not pd["monomial_check"]:
                raise ValueError("pushdown monomial check failed")
            continue
        elif kind == "pullback":
            dop = pullback(dop, t["k"])
        else:
            raise ValueError("unknown transform %r" % (kind,))
        rec.append(dict(t))
    return dop, rec


# ======================================================================================================================
# Spec loading and the transcription check (DESIGN §1.1)
# ======================================================================================================================
NAME_RE = re.compile(r"^[a-z0-9_]+$")


class Spec(dict):
    pass


def load_spec(path_or_dict):
    if isinstance(path_or_dict, dict):
        raw = copy.deepcopy(path_or_dict)
        src = None
    else:
        with open(path_or_dict, encoding="utf-8") as fh:
            raw = json.load(fh)
        src = path_or_dict
    errs = []
    if raw.get("spec_version") != 1:
        errs.append("spec_version must be 1")
    if not isinstance(raw.get("name"), str) or not NAME_RE.match(raw["name"]):
        errs.append("name must match [a-z0-9_]+")
    op = raw.get("operator")
    if not isinstance(op, dict):
        errs.append("operator missing")
    else:
        if op.get("form") not in ("theta", "d"):
            errs.append("operator.form must be 'theta' or 'd'")
        cs = op.get("coefficients")
        if not (isinstance(cs, list) and len(cs) >= 2 and all(isinstance(c, list) and c for c in cs)):
            errs.append("operator.coefficients must be a list of >= 2 non-empty lists")
        else:
            for c in cs:
                for v in c:
                    if isinstance(v, bool) or not isinstance(v, int):
                        errs.append("coefficients must be integers (got %r)" % (v,))
                        break
        if "source_pin" not in op:
            errs.append("operator.source_pin missing")
    if errs:
        raise ValueError("spec refused: " + "; ".join(errs))
    s = Spec(raw)
    s.sha256 = hashlib.sha256(canonical_json(raw).encode("utf-8")).hexdigest()
    s.path = src
    return s


def _pin_parts(pin):
    """repo_transcription: 'file:31' | 'file:33-38' | {"file", "line" | "lines", "args"} | {"pin"/"location"/"path", "args"}."""
    args = {}
    if isinstance(pin, dict):
        args = dict(pin.get("args") or {})
        if "file" in pin:
            f = pin["file"]
            ln = pin.get("lines", pin.get("line"))
            if isinstance(ln, list):
                a, b = int(ln[0]), int(ln[-1])
            elif isinstance(ln, int):
                a = b = ln
            else:
                a, b = _range(str(ln))
            return f, a, b, args
        pin = pin.get("pin") or pin.get("location") or pin.get("path")
    f, rng = str(pin).rsplit(":", 1)
    a, b = _range(rng)
    return f, a, b, args


def _range(s):
    s = s.strip()
    if "-" in s:
        a, b = s.split("-", 1)
        return int(a), int(b)
    return int(s), int(s)


_ALLOWED_BIN = (ast.Add, ast.Sub, ast.Mult, ast.Pow)


def _eval_ast(node, env):
    """Whitelist evaluator into the Ore algebra: + − * ** (non-negative int exponent), unary −, int constants, names."""
    if isinstance(node, ast.Expression):
        return _eval_ast(node.body, env)
    if isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
        return [sp.Integer(node.value)]
    if isinstance(node, ast.Name):
        if node.id not in env:
            raise ValueError("unbound name %r in pinned expression" % node.id)
        return env[node.id]
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.USub, ast.UAdd)):
        v = _eval_ast(node.operand, env)
        return op_scale(-1, v) if isinstance(node.op, ast.USub) else v
    if isinstance(node, ast.BinOp) and isinstance(node.op, _ALLOWED_BIN):
        if isinstance(node.op, ast.Pow):
            e = node.right
            if not (isinstance(e, ast.Constant) and isinstance(e.value, int) and e.value >= 0):
                raise ValueError("only non-negative integer constant exponents are allowed")
            return op_pow(_eval_ast(node.left, env), e.value)
        a, b = _eval_ast(node.left, env), _eval_ast(node.right, env)
        if isinstance(node.op, ast.Add):
            return op_add(a, b)
        if isinstance(node.op, ast.Sub):
            return op_add(a, op_scale(-1, b))
        return op_mul(a, b)
    raise ValueError("disallowed syntax in pinned expression: %s" % type(node).__name__)


def _names(tree):
    return {n.id for n in ast.walk(tree) if isinstance(n, ast.Name)}


def _is_theta(nm):
    return nm in ("th", "theta")


def _is_D(nm):
    return re.fullmatch(r"D[A-Za-z]*", nm) is not None


def read_transcription(spec, args_override=None):
    """Evaluate the pinned repo line(s) (read-only) -> (d-form operator, record). Refuses anything unparseable."""
    pin = spec["operator"]["source_pin"].get("repo_transcription")
    if pin is None:
        return None, {"repo_transcription": None}
    f, a, b, args = _pin_parts(pin)
    if args_override:
        args = dict(args, **args_override)
    path = os.path.join(REPO_ROOT, f)
    with open(path, encoding="utf-8") as fh:
        lines = fh.read().split("\n")
    seg = lines[a - 1:b]
    exprs = []  # (target, source)
    for ln in seg:
        code = ln.split("#", 1)[0].strip()
        if not code:
            continue
        if f.endswith(".sage"):
            code = code.replace("^", "**")
        m = re.fullmatch(r"return\s+(.+)", code)
        if m:
            exprs.append((None, m.group(1)))
            continue
        m = re.fullmatch(r"([A-Za-z_]\w*)\s*=\s*(.+)", code)
        if m:
            exprs.append((m.group(1), m.group(2)))
            continue
        raise ValueError("pinned line not of a known shape (return ... / name = ...): %r" % ln)
    trees = [(t, ast.parse(e, mode="eval")) for t, e in exprs]
    arg_trees = {k: (ast.parse(str(v), mode="eval") if not isinstance(v, int) else None) for k, v in args.items()}
    names = set()
    for _, tr in trees:
        names |= _names(tr)
    for tr in arg_trees.values():
        if tr is not None:
            names |= _names(tr)
    left = sorted(nm for nm in names if nm not in args and not _is_theta(nm) and not _is_D(nm))
    if len(left) > 1:
        raise ValueError("pinned expression has more than one free variable name: %r" % (left,))
    env = {}
    for nm in names:
        if _is_theta(nm):
            env[nm] = THETA
        elif _is_D(nm) and nm not in args:
            env[nm] = DOP
    if left:
        env[left[0]] = [Z]
    for k, v in args.items():
        env[k] = [sp.Integer(v)] if isinstance(v, int) else _eval_ast(arg_trees[k], env)
    rec = {"file": f, "lines": [a, b], "args": args, "variable_name_in_source": left[0] if left else None}
    if len(trees) == 1 and trees[0][0] is None:
        return _eval_ast(trees[0][1], env), rec
    # assignment block: q<j> = c_j  (coefficients in the spec's form)
    coeff = {}
    for t, tr in trees:
        mj = re.fullmatch(r"[A-Za-z]+_?(\d+)", t or "")
        if not mj:
            raise ValueError("assignment target %r does not name a coefficient index" % (t,))
        v = _eval_ast(tr, env)
        if len(v) != 1:
            raise ValueError("coefficient %s is not a function (contains θ or D)" % t)
        coeff[int(mj.group(1))] = v[0]
    n = max(coeff)
    if sorted(coeff) != list(range(n + 1)):
        raise ValueError("assignment block misses coefficient indices: %r" % sorted(coeff))
    polys = [sp.expand(coeff[j]) for j in range(n + 1)]
    form = spec["operator"]["form"]
    dop = theta_to_d(polys) if form == "theta" else op_trim(polys)
    return dop, rec


def check_transcription(spec, args_override=None):
    """Equality of the spec's coefficients with the pinned in-repo transcription. Returns (ok, record)."""
    op = spec["operator"]
    mine = to_d_form(op["coefficients"], op["form"])
    theirs, rec = read_transcription(spec, args_override)
    if theirs is None:
        rec["equal"] = None
        rec["note"] = "no repo transcription pinned: the spec's coefficients ARE the transcription (paper pin only)"
        return True, rec
    ok = ops_equal(mine, theirs)
    rec["equal"] = bool(ok)
    return bool(ok), rec


def spec_operator(spec, args_override=None):
    """The analysed operator: spec coefficients (or the pinned line re-evaluated with args_override), then transforms."""
    op = spec["operator"]
    if args_override:
        base, _ = read_transcription(spec, args_override)
        base = make_primitive(base)
    else:
        base = make_primitive(to_d_form(op["coefficients"], op["form"]))
    return apply_transforms(base, op.get("transforms") or [])


# ======================================================================================================================
# Local analysis: singular factors, exponents over Q[y]/(f), Riemann scheme, apparent points, Fuchs relation
# ======================================================================================================================
def _P(e, x=Z):
    return sp.Poly(sp.expand(e), x, domain="QQ")


def singular_factors(dop):
    """Irreducible factors over Q of the leading coefficient (primitive, positive LC), with multiplicity, plus ∞."""
    _, facs = sp.factor_list(sp.expand(dop[-1]), Z)
    out = []
    for f, mult in facs:
        Pf = sp.Poly(f, Z)
        if Pf.degree() <= 0:
            continue
        cs = [int(v) for v in reversed(Pf.all_coeffs())]
        if cs[-1] < 0:
            cs = [-v for v in cs]
        lab = "f:" + ",".join(str(v) for v in cs)
        roots = sorted(sp.Poly(poly_from_list(cs), Z).nroots(n=30), key=lambda r: (sp.re(r), sp.im(r)))
        out.append({"label": lab, "poly": poly_from_list(cs), "coefficients": cs, "degree": Pf.degree(),
                    "multiplicity_in_leading": mult, "display": str(sp.expand(poly_from_list(cs))),
                    "numeric_roots": [str(sp.N(r, 20)) for r in roots]})
    out.sort(key=lambda d: (d["degree"], d["coefficients"]))
    return out


def _ord_lc(c, f):
    """(ord_α c, leading Taylor coefficient of c at α, as Poly mod f) for an irreducible separable f."""
    C, F = _P(c), _P(f)
    if C.is_zero:
        return None, None
    m = 0
    while C.rem(F).is_zero:
        C = C.quo(F)
        m += 1
    lc = (C * F.diff(Z) ** m).rem(F)
    return m, lc


def _mod_inv(g, F):
    return sp.Poly(sp.invert(g.as_expr(), F.as_expr(), Z), Z, domain="QQ")


def _trace(g, F):
    """Trace from Q(α) to Q of g(α) (sum over the conjugates), via the multiplication matrix in the basis 1..α^{d-1}."""
    d = F.degree()
    tr = sp.Integer(0)
    for i in range(d):
        prod = (g * _P(Z ** i)).rem(F)
        cs = list(reversed(prod.all_coeffs())) + [0] * d
        tr += cs[i]
    return sp.Rational(tr)


def _ff_coeffs(j):
    """Coefficients (lowest first) of the falling factorial r(r-1)...(r-j+1)."""
    return [int(v) for v in reversed(sp.Poly(sp.prod([R_ - t for t in range(j)]) if j else sp.Integer(1), R_).all_coeffs())]


def local_exponents(dop, f):
    """Indicial data at the roots of an irreducible f (computed in Q[y]/(f)); f = None means the point ∞."""
    if f is None:
        dop = invert(dop)
        f = Z
    F = _P(f)
    n = len(dop) - 1
    data = [_ord_lc(c, f) for c in dop]
    ordn = data[n][0]
    vals = [(o - j) for j, (o, _) in enumerate(data) if o is not None]
    m0 = ordn - n
    fuchsian = all(v >= m0 for v in vals)
    res = {"fuchsian": bool(fuchsian), "ord_leading": ordn}
    if not fuchsian:
        res.update({"exponents": None, "indicial": None, "exponent_sum_trace": None})
        return res
    coeff = {}
    for j, (o, lc) in enumerate(data):
        if o is None or o - j != m0:
            continue
        for k, s in enumerate(_ff_coeffs(j)):
            if s:
                coeff[k] = coeff.get(k, _P(0)) + lc * s
    inv = _mod_inv(data[n][1], F)
    coeff = {k: (v * inv).rem(F) for k, v in coeff.items()}
    rational = all(v.degree() <= 0 for v in coeff.values())
    s_elem = coeff.get(n - 1, _P(0)) * (-1)
    res["exponent_sum_trace"] = str(_trace(s_elem, F))
    if rational:
        ind = sp.Poly(sum(sp.Rational(v.as_expr()) * R_ ** k for k, v in coeff.items()), R_)
        res["indicial"] = str(ind.as_expr())
        exps, exps_q = [], []
        _, facs = sp.factor_list(ind.as_expr(), R_)
        for g, mult in facs:
            G = sp.Poly(g, R_)
            if G.degree() == 1:
                root = sp.Rational(-G.all_coeffs()[1], G.all_coeffs()[0])
                exps_q += [root] * mult
            else:
                exps += ["root of %s" % sp.Poly(g, R_).monic().as_expr()] * mult
        exps_q.sort()
        res["exponents"] = [str(e) for e in exps_q] + sorted(exps)
        res["exponents_rational"] = not exps
    else:
        ind = sum(v.as_expr().subs(Z, Y) * R_ ** k for k, v in coeff.items())
        res["indicial"] = str(sp.expand(ind)) + "  (y = root of f)"
        res["exponents"] = None
        res["exponents_rational"] = False
    return res


def _taylor_mod(c, F, l):
    """(c^{(l)}/l!)(α) as Poly mod F."""
    C = _P(c)
    for _ in range(l):
        C = C.diff(Z)
    return (C * sp.Rational(1, math.factorial(l))).rem(F) if not C.is_zero else _P(0)


def _rank_mod(rows, F):
    """Rank of a matrix with entries in Q[y]/(F) (F irreducible ⇒ a field)."""
    M = [list(r) for r in rows]
    rank, ncols = 0, (len(M[0]) if M else 0)
    for c in range(ncols):
        piv = next((r for r in range(rank, len(M)) if not M[r][c].is_zero), None)
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        inv = _mod_inv(M[rank][c], F)
        M[rank] = [(v * inv).rem(F) for v in M[rank]]
        for r in range(len(M)):
            if r != rank and not M[r][c].is_zero:
                fct = M[r][c]
                M[r] = [(a - fct * b).rem(F) for a, b in zip(M[r], M[rank])]
        rank += 1
    return rank


def holomorphic_solution_dim(dop, f, emax):
    """Dimension of the space of power-series solutions at a root α of f, from the exact truncated system up to t^emax
    (Fuchsian at α assumed; beyond emax the indicial polynomial does not vanish, so the dimension is final)."""
    F = _P(f)
    n = len(dop) - 1
    ordn = _ord_lc(dop[n], f)[0]
    m0 = ordn - n
    rows = []
    for m in range(emax + 1):
        N = m + m0
        row = []
        for k in range(emax + 1):
            acc = _P(0)
            for j in range(n + 1):
                l = N - k + j
                if l < 0 or k < j:   # no Taylor term / ff(k, j) = 0
                    continue
                acc = acc + _taylor_mod(dop[j], F, l) * (math.factorial(k) // math.factorial(k - j))
            row.append(acc.rem(F))
        rows.append(row)
    return (emax + 1) - _rank_mod(rows, F)


def riemann_scheme(dop):
    """{label: {exponents, fuchsian, count (= deg f), …}} for every irreducible factor of c_n, plus 'inf'."""
    scheme = {}
    for fac in singular_factors(dop):
        le = local_exponents(dop, fac["poly"])
        le.update({"count": fac["degree"], "display": fac["display"], "numeric_roots": fac["numeric_roots"],
                   "coefficients": fac["coefficients"]})
        scheme[fac["label"]] = le
    le = local_exponents(dop, None)
    le.update({"count": 1, "display": "inf (local variable 1/z)"})
    scheme["inf"] = le
    return scheme


def apparent_points(dop, scheme):
    """Exponent pattern (distinct non-negative integers, not {0..n-1}), then the exact series test."""
    n = len(dop) - 1
    out = {}
    for lab, d in scheme.items():
        ex = d.get("exponents")
        if not d["fuchsian"] or ex is None or not d.get("exponents_rational"):
            out[lab] = {"candidate": False, "apparent": False}
            continue
        q = [sp.Rational(e) for e in ex]
        cand = all(v.q == 1 and v >= 0 for v in q) and len(set(q)) == n and sorted(q) != list(range(n))
        if not cand:
            out[lab] = {"candidate": False, "apparent": False}
            continue
        if lab == "inf":
            dim = holomorphic_solution_dim(invert(dop), Z, int(max(q)))
        else:
            dim = holomorphic_solution_dim(dop, poly_from_list(d["coefficients"]), int(max(q)))
        out[lab] = {"candidate": True, "holomorphic_solution_dim": dim, "apparent": dim == n}
    return out


def fuchs_relation(dop, scheme):
    """Σ over singular points (deg f multiplicity, via traces) of Σ exponents  vs  C(n,2)(m − 2), m = Σ deg f + 1."""
    n = len(dop) - 1
    if not all(d["fuchsian"] for d in scheme.values()):
        return {"lhs": None, "rhs": None, "holds": False, "m": None, "note": "not Fuchsian"}
    lhs = sum(sp.Rational(d["exponent_sum_trace"]) for d in scheme.values())
    m = sum(d["count"] for d in scheme.values())
    rhs = sp.Rational(math.comb(n, 2) * (m - 2))
    return {"lhs": str(lhs), "rhs": str(rhs), "holds": bool(lhs == rhs), "m": int(m)}


def mum_points(scheme):
    mum, k3 = [], []
    for lab, d in scheme.items():
        ex = d.get("exponents")
        if not ex or not d.get("exponents_rational"):
            continue
        q = [sp.Rational(e) for e in ex]
        if len(set(q)) == 1:
            mum.append(lab)
        e0 = min(q)
        if q.count(e0) == 3 and all((v - e0).q == 1 for v in q):
            k3.append(lab)
    return mum, k3


# ======================================================================================================================
# Series: Frobenius at a point, integrality, sym² root, quadratic relations
# ======================================================================================================================
def _at_point(dop, point):
    point = str(point)
    if point == "inf":
        return invert(dop)
    p = _q(point)
    return dop if p == 0 else translate(dop, p)


def frobenius_series(dop, point, N):
    """Holomorphic solution with exponent 0 and u0 = 1 at `point`, exact to index N, from the θ-form recurrence
    P_{i0}(m) u_m = −Σ_{k≥1} P_{i0+k}(m−k) u_{m−k}. Where P_{i0}(m) = 0 the right side must vanish (else 'obstructed');
    u_m is then set to 0 and m recorded in free_indices."""
    L = _at_point(dop, point)
    blocks = theta_blocks(L)
    i0 = min(blocks)
    polys = {i - i0: [Fraction(int(sp.Rational(c).p), int(sp.Rational(c).q)) for c in reversed(sp.Poly(b, R_).all_coeffs())]
             for i, b in blocks.items()}
    ev = lambda cs, x: sum((c * x ** e for e, c in enumerate(cs)), Fraction(0))
    if ev(polys[0], 0) != 0:
        return {"point": str(point), "error": "0 is not an exponent at this point", "terms": None}
    u = [Fraction(1)]
    free, obstructed = [], None
    for m in range(1, N + 1):
        rhs = Fraction(0)
        for k, cs in polys.items():
            if k >= 1 and m - k >= 0:
                rhs -= ev(cs, m - k) * u[m - k]
        lead = ev(polys[0], m)
        if lead == 0:
            if rhs != 0:
                obstructed = m
                break
            free.append(m)
            u.append(Fraction(0))
        else:
            u.append(rhs / lead)
    return {"point": str(point), "terms": u, "N": N, "free_indices": free, "obstructed_at": obstructed}


def integrality(seq):
    """Same output shape as K3_ASTRO_INTEGRALITY.json instances.*.order3 / partner."""
    bad = next((i for i, v in enumerate(seq) if v.denominator != 1), None)
    return {"verdict": "PASS(%d)" % (len(seq) - 1) if bad is None else "NOT_INTEGRAL",
            "order_checked": len(seq) - 1, "first_nonintegral_index": bad,
            "value_there": None if bad is None else str(seq[bad]),
            "first_terms": [str(v) for v in seq[:6]]}


def _integ_entry(ser):
    """integrality() plus the normalisation caveats of the series (free indices set to 0 are a choice, not forced)."""
    if not ser.get("terms"):
        return {"error": ser.get("error")}
    out = integrality(ser["terms"])
    out["free_indices_set_to_0"] = ser.get("free_indices")
    out["obstructed_at"] = ser.get("obstructed_at")
    return out


def fit_cooper_template(dop):
    """Exact fit of the Cooper/Domb template (shape of k3_astro/check_k3_astro_symsquare.py:188, `template(a, b, c, d)`):
    L = θ³ − z(2θ+1)(aθ²+aθ+b) + z²(c(θ+1)³ + d(θ+1)), after removing the lowest z-power and the leading constant.
    Returns {"fits": bool, "params": [a, b, c, d] (strings) or None, "theta_blocks": {...}}. Added 2026-12-10 (R1)."""
    blocks = theta_blocks(dop)
    lo = min(blocks)
    lead = sp.Poly(blocks[lo], R_).LC()
    nb = {i - lo: sp.expand(b / lead) for i, b in blocks.items()}
    rec = {"theta_blocks": {str(i): str(b).replace("r", "θ") for i, b in sorted(nb.items())}}
    a, b, c, d = sp.symbols("a_ b_ c_ d_")
    tpl = {0: R_ ** 3, 1: -(2 * R_ + 1) * (a * R_ ** 2 + a * R_ + b), 2: c * (R_ + 1) ** 3 + d * (R_ + 1)}
    if set(nb) - set(tpl):
        rec.update(fits=False, params=None, reason="z-degree outside {0, 1, 2}")
        return rec
    eqs = []
    for j in tpl:
        eqs += sp.Poly(sp.expand(nb.get(j, 0) - tpl[j]), R_).coeffs()
    sol = sp.solve(eqs, [a, b, c, d], dict=True)
    if len(sol) != 1 or any(v not in sol[0] for v in (a, b, c, d)):
        rec.update(fits=False, params=None, reason="no unique solution")
        return rec
    rec.update(fits=True, params=[str(sol[0][v]) for v in (a, b, c, d)])
    return rec


def sym2_root(dop):
    """Order 3. Monic L3 = D³ + p2 D² + p1 D + p0; L2 = D² + a1 D + a0, a1 = p2/3, a0 = (p1 − 2a1² − a1')/4.
    W (normalisation of check_k3_astro_symsquare.py / Almkvist–van Straten) = (1/3)p2'' + (2/3)p2 p2' + (4/27)p2³ + 2p0
    − (2/3)p1 p2 − p1'; the DESIGN residual p0 − (4 a0 a1 + 2 a0') equals W/2 (checked identically here)."""
    if len(dop) != 4:
        raise ValueError("sym2_root: order 3 only")
    p0, p1, p2 = (sp.cancel(dop[k] / dop[3]) for k in range(3))
    a1 = sp.cancel(p2 / 3)
    a0 = sp.cancel((p1 - 2 * a1 ** 2 - sp.diff(a1, Z)) / 4)
    resid = sp.cancel(p0 - (4 * a0 * a1 + 2 * sp.diff(a0, Z)))
    W = sp.cancel(sp.Rational(1, 3) * sp.diff(p2, Z, 2) + sp.Rational(2, 3) * p2 * sp.diff(p2, Z) + sp.Rational(4, 27) * p2 ** 3
                  + 2 * p0 - sp.Rational(2, 3) * p1 * p2 - sp.diff(p1, Z))
    consistent = sp.cancel(W - 2 * resid) == 0
    L2 = clear_denominators([a0, a1, sp.Integer(1)])
    return {"W": W, "residual": resid, "W_equals_2_residual": bool(consistent), "L2": L2}


def _taylor_fracs(c, x0):
    P = sp.Poly(sp.expand(sp.sympify(c).subs(Z, x0 + Z)), Z)
    return [_fr(v) for v in reversed(P.all_coeffs())] if not P.is_zero else [Fraction(0)]


def _nullspace(rows, ncols):
    """Exact Fraction nullspace basis (reduced row echelon)."""
    M = [list(r) for r in rows]
    pivots, rank = [], 0
    for c in range(ncols):
        piv = next((r for r in range(rank, len(M)) if M[r][c] != 0), None)
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        pv = M[rank][c]
        M[rank] = [v / pv for v in M[rank]]
        for r in range(len(M)):
            if r != rank and M[r][c] != 0:
                fc = M[r][c]
                M[r] = [a - fc * b for a, b in zip(M[r], M[rank])]
        pivots.append(c)
        rank += 1
    free = [c for c in range(ncols) if c not in pivots]
    basis = []
    for fcol in free:
        v = [Fraction(0)] * ncols
        v[fcol] = Fraction(1)
        for i, pc in enumerate(pivots):
            v[pc] = -M[i][fcol]
        basis.append(v)
    return basis


def _rank_fr(M):
    M = [list(r) for r in M]
    rank = 0
    for c in range(len(M[0]) if M else 0):
        piv = next((r for r in range(rank, len(M)) if M[r][c] != 0), None)
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        for r in range(rank + 1, len(M)):
            if M[r][c] != 0:
                fc = M[r][c] / M[rank][c]
                M[r] = [a - fc * b for a, b in zip(M[r], M[rank])]
        rank += 1
    return rank


def taylor_basis(dop, x0, N):
    """n solutions at a regular point x0 with a_k = δ_{kj}/j! (j < n), exact to order N (generalises series_relations)."""
    n = len(dop) - 1
    x0 = _q(x0)
    if sp.sympify(dop[n]).subs(Z, x0) == 0:
        raise ValueError("taylor_basis: x0 is singular")
    C = [_taylor_fracs(c, x0) for c in dop]
    sols = []
    for kk in range(n):
        a = [Fraction(0)] * (N + n + 1)
        a[kk] = Fraction(1, math.factorial(kk))
        for m in range(N + 1 - n + n):
            if m + n > N:
                break
            tot, lead = Fraction(0), None
            for i in range(n + 1):
                for j, cc in enumerate(C[i]):
                    idx = m - j + i
                    if idx < 0 or cc == 0:
                        continue
                    coef = cc * math.perm(idx, i)
                    if idx == m + n:
                        lead = coef
                        continue
                    tot += coef * a[idx]
            a[m + n] = -tot / lead
        sols.append(a[:N + 1])
    return sols


def quadratic_relations(dop, point, order):
    """Kernel over Q of the C(n+1,2) products of a Taylor basis at a regular point, to `order`; rank of each kernel form."""
    n = len(dop) - 1
    N = int(order)
    sols = taylor_basis(dop, point, N)
    pairs = [(i, j) for i in range(n) for j in range(i, n)]

    def prod(u, v):
        return [sum((u[i] * v[k - i] for i in range(k + 1)), Fraction(0)) for k in range(N + 1)]

    cols = [prod(sols[i], sols[j]) for (i, j) in pairs]
    rows = [[cols[c][k] for c in range(len(pairs))] for k in range(N + 1)]
    ker = _nullspace(rows, len(pairs))
    ranks = []
    for v in ker:
        Qm = [[Fraction(0)] * n for _ in range(n)]
        for (i, j), c in zip(pairs, v):
            if i == j:
                Qm[i][i] = c
            else:
                Qm[i][j] = Qm[j][i] = c / 2
        ranks.append(_rank_fr(Qm))
    kd = len(ker)
    return {"point": str(point), "order": N, "kernel_dim": kd, "rank": ranks[0] if kd == 1 else None,
            "ranks": ranks, "orthogonal_type": bool(kd == 1 and ranks[0] == n),
            "kernel": [[str(c) for c in v] for v in ker] if kd <= 3 else None}


def negative_control(spec, nc=None):
    """Perturbed operator for modules 1 and 2. nc: {"args": {...}} (pinned line re-evaluated), {"coefficient": j,
    "add": [...]}, or {"add_by_coefficient": [{coefficient, add}, ...]}; additions act in the spec's form when the spec
    has no transforms, else on the d-form of the transformed operator. Returns the operator and its Riemann scheme."""
    nc = nc if nc is not None else (spec.get("monodromy") or {}).get("negative_control")
    if not nc:
        return None
    if "args" in nc:
        dop, _ = spec_operator(spec, nc["args"])
    else:
        adds = nc.get("add_by_coefficient") or [{"coefficient": nc["coefficient"], "add": nc["add"]}]
        op = spec["operator"]
        if op.get("transforms"):
            dop, _ = spec_operator(spec)
            dop = list(dop)
            for a in adds:
                dop[a["coefficient"]] = sp.expand(dop[a["coefficient"]] + poly_from_list(a["add"]))
        else:
            cs = [list(c) for c in op["coefficients"]]
            polys = [poly_from_list(c) for c in cs]
            for a in adds:
                polys[a["coefficient"]] = sp.expand(polys[a["coefficient"]] + poly_from_list(a["add"]))
            dop = make_primitive(theta_to_d(polys) if op["form"] == "theta" else op_trim(polys))
    return {"operator": dop, "riemann_scheme": riemann_scheme(dop), "spec": nc}


# ======================================================================================================================
# Certificate
# ======================================================================================================================
def _str_scheme(scheme, var):
    out = {}
    for lab, d in scheme.items():
        e = {k: v for k, v in d.items() if k not in ("poly",)}
        if "display" in e:
            e["display"] = e["display"].replace("z", var)
        out[lab] = e
    return out


def analyse(spec):
    """Full module-1 analysis of a spec -> certificate dict (TBX_<NAME>_OPERATOR.json)."""
    var = spec["operator"].get("variable", "z")
    an = spec.get("analysis") or {}
    ok_tr, tr_rec = check_transcription(spec)
    cert = {"certificate": "TBX_%s_OPERATOR" % spec["name"].upper(), "module": "k3_astro/toolbox/pfop.py",
            "spec_sha256": spec.sha256, "inputs_sha256": {}, "producer_verifier": PRODUCER,
            "tier": spec.get("tier", "X"), "transcription_check": tr_rec}
    if not ok_tr:
        cert["verdict"] = "REFUSED: spec coefficients differ from the pinned repo transcription"
        return cert
    dop, rec = spec_operator(spec)
    th, m = to_theta_form(dop)
    scheme = riemann_scheme(dop)
    app = apparent_points(dop, scheme)
    fr_ = fuchs_relation(dop, scheme)
    mum, k3 = mum_points(scheme)
    cert.update({"variable": var, "operator_d_form": d_form_lists(dop), "order": len(dop) - 1,
                 "operator_theta_form": {"coefficients": th, "left_multiplier_z_power": m},
                 "transforms_applied": rec, "riemann_scheme": _str_scheme(scheme, var), "fuchs_relation": fr_,
                 "apparent_points": app, "mum_points": mum, "k3_type_points": k3,
                 "note_exponents": "exponents alone do not prove MUM or apparentness; module 2 confirms with loops"})
    N = int(an.get("integrality_N", 60))
    sp_pt = an.get("series_point", "0")
    ser = frobenius_series(dop, sp_pt, N)
    cert["series"] = {"point": str(sp_pt), "N": N, "first_terms": [str(v) for v in (ser["terms"] or [])[:6]],
                      "free_indices": ser.get("free_indices"), "obstructed_at": ser.get("obstructed_at")}
    integ = {}
    variants = an["integrality_variants"] if "integrality_variants" in an else \
        [{"label": "template", "transforms": [], "normalise": "u0=1"}]
    for var_ in variants or []:
        v_op, v_rec = apply_transforms(dop, var_.get("transforms") or [])
        s3 = frobenius_series(v_op, var_.get("point", sp_pt), N)
        entry = {"transforms": v_rec, "normalise": var_.get("normalise", "u0=1"),
                 "order_n": _integ_entry(s3)}
        if len(v_op) == 4:
            s2 = sym2_root(v_op)
            ps = frobenius_series(s2["L2"], var_.get("point", sp_pt), N)
            entry["partner"] = _integ_entry(ps)
        if var_.get("template") == "cooper_domb":
            entry["template_fit"] = fit_cooper_template(v_op)
        integ[var_.get("label", "template")] = entry
    cert["integrality"] = integ
    if an.get("sym2_root") and len(dop) == 4:
        s2 = sym2_root(dop)
        ps = frobenius_series(s2["L2"], sp_pt, N)
        cert["sym2"] = {"W": str(s2["W"]).replace("z", var), "W_is_zero": s2["W"] == 0,
                        "W_equals_2_residual": s2["W_equals_2_residual"], "L2": d_form_lists(s2["L2"]),
                        "partner_first_terms": [str(v) for v in (ps["terms"] or [])[:6]]}
    qr = an.get("quadratic_relation")
    if qr and len(dop) >= 4:
        cert["quadratic_relation"] = quadratic_relations(dop, qr["point"], qr["order"])
    pdn = an.get("pushdown")
    if pdn:
        pd = pushdown(dop, pdn["k"])
        cert["pushdown"] = {"k": pd["k"], "P_coefficients": [str(p).replace("z", "s") for p in pd["P"]],
                            "common_factor": str(pd["common_factor"]).replace("z", "s"),
                            "multiplier_exponent": pd["multiplier_exponent"], "monomial_check": pd["monomial_check"]}
    nc = negative_control(spec)
    if nc:
        ncr = {"spec": nc["spec"], "operator_d_form": d_form_lists(nc["operator"]),
               "riemann_scheme": _str_scheme(nc["riemann_scheme"], var)}
        if len(nc["operator"]) == 4:
            ncr["W"] = str(sym2_root(nc["operator"])["W"]).replace("z", var)
        if qr and len(nc["operator"]) >= 4:
            ncr["quadratic_relation"] = quadratic_relations(nc["operator"], qr["point"], min(int(qr["order"]), 40))
        cert["negative_control"] = ncr
    fuchs_all = all(d["fuchsian"] for d in scheme.values())
    cert["verdict"] = "OK" if (fuchs_all and fr_["holds"]) else "CHECK: " + ("not Fuchsian" if not fuchs_all else
                                                                          "Fuchs relation fails")
    return cert


# ======================================================================================================================
# Self-test
# ======================================================================================================================
def _cert(name, key=None):
    if _common is not None:
        return _common.load_cert("k3_astro/certificates/" + name, key)
    with open(os.path.join(CERTS, name), encoding="utf-8") as fh:
        obj = json.load(fh)
    for k in (key.split(".") if key else []):
        obj = obj[k]
    return obj


def _selftest_specs():
    """targets/<name>.json if present (and loadable), else fixtures/pfop_selftest.json. Returns ({name: spec}, source)."""
    out, src = {}, {}
    with open(os.path.join(HERE, "fixtures", "pfop_selftest.json"), encoding="utf-8") as fh:
        fx = json.load(fh)
    for name in ("apery", "cosmo_box_sigma"):
        tp = os.path.join(HERE, "targets", name + ".json")
        sp_ = None
        if os.path.exists(tp):
            try:
                sp_ = load_spec(tp)
                src[name] = "targets/%s.json" % name
            except Exception as e:  # noqa: BLE001  (a present but broken target must not pass silently)
                expect(False, "targets/%s.json exists but is not loadable: %s" % (name, e))
        if sp_ is None:
            sp_ = load_spec(fx[name])
            src[name] = "fixtures/pfop_selftest.json[%s]" % name
        out[name] = sp_
    return out, src


def _scheme_by_poly(scheme):
    """{sympy poly (primitive, positive LC) or 'inf': exponent multiset (sorted strings)}."""
    out = {}
    for lab, d in scheme.items():
        key = "inf" if lab == "inf" else sp.Poly(poly_from_list(d["coefficients"]), Z)
        out[key] = sorted(sp.Rational(e) for e in d["exponents"]) if d.get("exponents") else None
    return out


def _cert_label_poly(lab, var):
    if lab == "inf":
        return "inf"
    X = sp.Symbol(var)
    e = sp.sympify(re.sub(r"(\d)([A-Za-z])", r"\1*\2", lab.replace("^", "**")), locals={var: X}) if not re.fullmatch(r"-?\d+(/\d+)?", lab) else X - _q(lab)
    e = sp.expand(sp.sympify(e).subs(X, Z))
    P = sp.Poly(e, Z)
    cs = [int(v) for v in reversed(P.all_coeffs())]
    if cs[-1] < 0:
        cs = [-v for v in cs]
    return sp.Poly(poly_from_list(cs), Z)


def self_test():
    del FAILS[:]
    t0 = time.time()
    tmp = tempfile.mkdtemp(prefix="tbx_pfop_")
    try:
        specs, src = _selftest_specs()
        print("specs:", src)
        # --- isolation ------------------------------------------------------------------------------------------------
        code = "import sys; sys.path.insert(0, %r); import pfop; pfop.guard_out(%r)" % (HERE, CERTS)
        rc = subprocess.run([sys.executable, "-c", code], cwd=tmp, stdout=subprocess.DEVNULL,
                            stderr=subprocess.DEVNULL).returncode
        expect(rc == 2, "NEGATIVE CONTROL --out k3_astro/certificates refused with exit 2 (got %d)" % rc)

        # --- Ore algebra sanity (independent of the conversion code) -------------------------------------------------
        expect(ops_equal(op_mul(THETA, [Z]), op_add([Z], op_mul([Z], THETA))), "Ore algebra: θ z = z θ + z")
        expect(ops_equal(op_pow(THETA, 3), theta_to_d([0, 0, 0, Z ** 0])), "θ³ by Leibniz = θ³ by Stirling numbers")

        # --- Apéry -----------------------------------------------------------------------------------------------------
        A = specs["apery"]
        ok, rec = check_transcription(A)
        expect(ok and rec["file"].endswith("independent/apery_monodromy.sage") and rec["lines"] == [31, 31]
               and rec["args"].get("a17") == 17,
               "Apéry: spec coefficients EQUAL the pinned line apery_monodromy.sage:31 with a17 = 17")
        bad = copy.deepcopy(dict(A))
        bad["operator"]["coefficients"][0][1] += 1
        okb, _ = check_transcription(load_spec(bad))
        expect(not okb, "NEGATIVE CONTROL transcription: one coefficient changed (c0[1] += 1) is REFUSED")
        dA, _ = spec_operator(A)
        thA, mA = to_theta_form(dA)
        expect(mA == 0 and thA == A["operator"]["coefficients"], "Apéry: θ-form → d-form → θ-form round trip is exact")
        sch = riemann_scheme(dA)
        expect(all(d["fuchsian"] for d in sch.values()), "Apéry: Fuchsian at every singular factor and at ∞")
        fr_ = fuchs_relation(dA, sch)
        expect(fr_["holds"], "Apéry: Fuchs relation %s = %s (m = %s)" % (fr_["lhs"], fr_["rhs"], fr_["m"]))
        mum, _ = mum_points(sch)
        expect("f:0,1" in mum, "Apéry: z = 0 has one repeated exponent (MUM candidate by exponents); MUM labels %s" % mum)
        print("      Apéry Riemann scheme:", {k: v["exponents"] for k, v in sch.items()})
        ser = frobenius_series(dA, "0", 60)
        got = integrality(ser["terms"])
        want = _cert("K3_ASTRO_INTEGRALITY.json", "instances.K3_no2_Apery.order3")
        expect(all(got[k] == want[k] for k in ("verdict", "first_terms", "order_checked", "first_nonintegral_index",
                                                 "value_there")),
               "Apéry order-3 series = K3_ASTRO_INTEGRALITY.json instances.K3_no2_Apery.order3 (%s, %s)"
               % (got["verdict"], got["first_terms"]))
        s2 = sym2_root(dA)
        expect(s2["W"] == 0 and s2["W_equals_2_residual"], "Apéry: sym² root exists, W = 0 (and W = 2·residual)")
        le2 = local_exponents(s2["L2"], Z)
        expect(le2["exponents"] == ["0", "0"], "Apéry partner L2: exponents at 0 = %s" % le2["exponents"])
        pser = integrality(frobenius_series(s2["L2"], "0", 60)["terms"])
        pw = _cert("K3_ASTRO_INTEGRALITY.json", "instances.K3_no2_Apery.partner")
        expect(all(pser[k] == pw[k] for k in ("verdict", "first_nonintegral_index", "value_there", "first_terms")),
               "Apéry partner = K3_ASTRO_INTEGRALITY.json …partner (first_nonintegral_index %s, value_there %s)"
               % (pser["first_nonintegral_index"], pser["value_there"]))
        # negative control: 17θ² -> 18θ² by re-evaluating the pinned op(a17) with a17 = 18
        nc = negative_control(A, {"args": {"a17": 18}})
        Wb = sym2_root(nc["operator"])["W"]
        expect(Wb != 0, "NEGATIVE CONTROL Apéry 17θ² → 18θ² (op(18)): W ≠ 0 (W = %s)" % Wb)
        # W normalisation against K3_ASTRO_SYMSQUARE.json controls (values read at run time)
        ctl = _cert("K3_ASTRO_SYMSQUARE.json", "controls")
        w1 = sym2_root([sp.Integer(1), 0, 0, sp.Integer(1)])["W"]
        expect(sp.simplify(w1 - sp.sympify(ctl["W(D^3+1)"])) == 0, "W(D³+1) = K3_ASTRO_SYMSQUARE.json controls (%s)" % w1)
        polysA = [poly_from_list(c) for c in A["operator"]["coefficients"]]
        polysA[1] = sp.expand(polysA[1] + Z)
        w2 = sym2_root(theta_to_d(polysA))["W"]
        expect(sp.simplify(w2 - sp.sympify(ctl["W(Apery + z theta)"], locals={"z": Z})) == 0,
               "W(Apéry + zθ) = K3_ASTRO_SYMSQUARE.json controls (%s)" % w2)

        # --- Fuchsian test controls -----------------------------------------------------------------------------------
        e3 = [sp.Integer(1), 0, 0, Z ** 3]   # z³D³ + 1 = θ(θ−1)(θ−2) + 1: an Euler operator, regular singular at 0 and ∞
        l0, li = local_exponents(e3, Z), local_exponents(e3, None)
        expect(l0["fuchsian"] and li["fuchsian"],
               "z³D³+1 is Fuchsian at 0 and at ∞ (Euler operator; indicial at 0: %s). The computed task's control "
               "'z³D³+1 non-Fuchsian at 0' is mathematically wrong and was replaced by z⁴D³+1" % l0["indicial"])
        e4 = [sp.Integer(1), 0, 0, Z ** 4]
        expect(not local_exponents(e4, Z)["fuchsian"], "NEGATIVE CONTROL z⁴D³+1 is reported NON-Fuchsian at 0")

        # --- cosmological box, Σ-model ----------------------------------------------------------------------------------
        Cb = specs["cosmo_box_sigma"]
        ok, rec = check_transcription(Cb)
        expect(ok and rec["file"].endswith("check_k3_astro_cosmo_box.py") and rec["lines"] == [33, 38],
               "cosmo box Σ: spec coefficients EQUAL the pinned lines check_k3_astro_cosmo_box.py:33-38 (q0..q5)")
        dC, _ = spec_operator(Cb)
        var = Cb["operator"].get("variable", "S")
        schC = riemann_scheme(dC)
        mine = _scheme_by_poly(schC)
        certR = _cert("K3_ASTRO_COSMO_BOX_RIEMANN.json")
        okR = True
        for lab, ex in certR["riemann_scheme"].items():
            key = _cert_label_poly(lab, "S")
            got_ex = mine.get(key)
            okR &= got_ex == sorted(sp.Rational(e) for e in ex)
        okR &= len(mine) == len(certR["riemann_scheme"])
        expect(okR, "cosmo box Σ: Riemann scheme per factor = K3_ASTRO_COSMO_BOX_RIEMANN.json riemann_scheme (%d labels)"
               % len(mine))
        frC = fuchs_relation(dC, schC)
        expect(frC["holds"] and sp.Rational(frC["lhs"]) == sp.Rational(certR["fuchs_sum"]),
               "cosmo box Σ: Fuchs relation holds, sum %s = fuchs_sum %s" % (frC["lhs"], certR["fuchs_sum"]))
        appC = apparent_points(dC, schC)
        k_app = "f:" + ",".join(str(v) for v in list_from_poly(_cert_label_poly("26S^4-41S^2+47", "S").as_expr()))
        k_ref = "f:" + ",".join(str(v) for v in list_from_poly(_cert_label_poly("3S^2+1", "S").as_expr()))
        expect(appC.get(k_app, {}).get("apparent") is True and appC.get(k_ref, {}).get("apparent") is False,
               "cosmo box Σ: 26Σ⁴−41Σ²+47 apparent by the exact series test, 3Σ²+1 not")
        napp = sum(schC[k]["count"] for k, v in appC.items() if v["apparent"] and k not in ("f:0,1", "inf"))
        expect(napp == len(_cert("K3_ASTRO_COSMO_BOX.json", "apparent_points")),
               "cosmo box Σ: finite apparent points away from Σ = 0: %d = len(K3_ASTRO_COSMO_BOX.json apparent_points)"
               % napp)
        print("      cosmo Σ = 0 (pullback point):", appC.get("f:0,1"), "| ∞:", appC.get("inf"),
              "(no log terms by the series test; reported, not compared: the certificate lists finite points only)")
        # pushdown k = 2 vs the s-model certificate
        pd = pushdown(dC, 2)
        S_ = sp.Symbol("s")
        Pc = _cert("K3_ASTRO_COSMO_BOX_S_MODEL.json", "P_coefficients_s")
        gc = _cert("K3_ASTRO_COSMO_BOX_S_MODEL.json", "common_factor")
        eqP = len(Pc) == len(pd["P"]) and all(sp.expand(p.subs(Z, S_) - sp.sympify(q, locals={"s": S_})) == 0
                                              for p, q in zip(pd["P"], Pc))
        expect(eqP, "cosmo box pushdown k = 2: P_j(s) sympy-equal to K3_ASTRO_COSMO_BOX_S_MODEL.json P_coefficients_s")
        expect(sp.expand(pd["common_factor"].subs(Z, S_) - sp.sympify(gc, locals={"s": S_})) == 0,
               "cosmo box pushdown k = 2: common factor %s = certificate common_factor %s" % (pd["common_factor"], gc))
        expect(pd["monomial_check"] and pd["multiplier_exponent"] == 1,
               "pushdown INDEPENDENT monomial check: Σ·L[Σ^{2n}] = g·L_s[s^n], symbolic n")
        expect(ops_equal(make_primitive(pd["P"]), pd["P"]), "pushdown output already primitive (canonical form unchanged)")
        pb = pullback(pd["P"], 2)
        prop = all(sp.expand(pb[j] * dC[-1] - dC[j] * pb[-1]) == 0 for j in range(len(dC)))
        expect(prop, "pullback(pushdown(L), 2) is L up to a left factor (the round trip)")
        try:
            pushdown(dA, 2)
            expect(False, "NEGATIVE CONTROL pushdown k = 2 of Apéry (not even) is refused")
        except ValueError:
            expect(True, "NEGATIVE CONTROL pushdown k = 2 of Apéry (not even) is refused")
        # quadratic relations: positive twin, then the negative control
        qp = quadratic_relations(dC, "1/2", 40)
        qcert = certR["quadratic_relation"]
        expect(qp["kernel_dim"] == qcert["kernel_dim"] and qp["rank"] == qcert["rank"],
               "cosmo box Σ: quadratic relation at Σ = 1/2, order 40: kernel %s rank %s (= certificate, which is at "
               "order %s)" % (qp["kernel_dim"], qp["rank"], qcert["order"]))
        ncC = negative_control(Cb, {"coefficient": 0, "add": [0, 0, 0, 0, 0, 1]})
        qn = quadratic_relations(ncC["operator"], "1/2", 40)
        want_n = certR["negative_control_kernel_dim_order40"]
        expect(qn["kernel_dim"] == want_n == 0,
               "NEGATIVE CONTROL cosmo box q0 → q0 + Σ⁵: quadratic kernel %s (= negative_control_kernel_dim_order40 %s)"
               % (qn["kernel_dim"], want_n))

        # --- CLI round trip into a temp dir ----------------------------------------------------------------------------
        sp_path = os.path.join(tmp, "apery_spec.json")
        with open(sp_path, "w", encoding="utf-8") as fh:
            json.dump(dict(A), fh)
        outd = os.path.join(tmp, "out")
        rc = subprocess.run([sys.executable, os.path.join(HERE, "pfop.py"), "--spec", sp_path, "--out", outd],
                            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE).returncode
        cp = os.path.join(outd, "TBX_APERY_OPERATOR.json")
        okc = rc == 0 and os.path.exists(cp)
        if okc:
            c1 = open(cp, "rb").read()
            subprocess.run([sys.executable, os.path.join(HERE, "pfop.py"), "--spec", sp_path, "--out", outd],
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            okc = c1 == open(cp, "rb").read()
        expect(okc, "CLI --spec/--out writes TBX_APERY_OPERATOR.json, exit 0, byte-identical on rerun")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    print("pfop.py self-test: %s (%d failure(s), %.1f s)" % ("PASS" if not FAILS else "FAIL", len(FAILS),
                                                               time.time() - t0))
    return 0 if not FAILS else 1


def main(argv):
    if "--self-test" in argv:
        return self_test()
    if "--spec" in argv and "--out" in argv:
        spec = load_spec(argv[argv.index("--spec") + 1])
        out = guard_out(argv[argv.index("--out") + 1])
        cert = analyse(spec)
        dump_json(cert, os.path.join(out, "TBX_%s_OPERATOR.json" % spec["name"].upper()))
        print("verdict:", cert["verdict"])
        return 0 if cert["verdict"] == "OK" else 1
    sys.stderr.write("usage: pfop.py --spec S.json --out DIR | --self-test\n")
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
