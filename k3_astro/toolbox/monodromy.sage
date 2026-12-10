# k3_astro/toolbox/monodromy.sage -- toolbox module 2 (DESIGN.md section 3): generic certified monodromy, 2026-12-10.
#
# Written as plain Python against the Sage library (explicit imports, no preparser syntax), so both
#     sage monodromy.sage ...           (the documented form; Sage then leaves monodromy.sage.py next to this file)
#     sage -python monodromy.sage ...   (no preparse artifact)
# behave identically.
#
# CLI:
#   sage monodromy.sage --operator DIR/TBX_<NAME>_OPERATOR.json --spec S.json --out DIR   -> DIR/TBX_<NAME>_MONODROMY.json
#   sage monodromy.sage --spec S.json --out DIR      (allowed only when the spec has no transforms: the operator is then
#                                                     built from the spec's integer coefficient lists)
#   sage monodromy.sage --self-test
#
# Method (DESIGN.md 3.1-3.4):
#   * singular points = all complex roots (QQbar) of the leading coefficient, grouped by irreducible factor over QQ, labelled
#     "f:[c0,c1,...]#k" (roots of a factor sorted by (Re, Im)); rational points also get the alias str(q) ("0", "1/256");
#   * base point: rational, checked non-singular (spec value, or "auto");
#   * one star loop per finite singular point, ore_algebra monodromy_matrices(dop, base, eps, sing=[p]) (works for QQbar points);
#   * the loop at infinity is computed INDEPENDENTLY by numerical_transition_matrix along an explicit polygon: a vertical tail
#     from the base, the axis-parallel square with corners +-R +-iR traversed counterclockwise, and the tail back; it is then
#     matched, by ball containment, to a product of the finite loops (angular orderings first, then a capped permutation search);
#   * apparent points: loops whose ball matrix contains the identity;
#   * MUM point: Jordan size m read from ball ranks ((M-1)^k contains 0 entrywise, (M-1)^(k-1) has an entry excluding 0);
#     MUM vector = column of largest midpoint magnitude of (M-1)^(m-1);
#   * orbit basis: BFS over words of length <= 2 applied to the MUM vector, a vector accepted iff the ball determinant of the
#     pivot minor EXCLUDES 0; change of basis X = B^-1 M B entirely in ComplexBallField(working_prec_bits);
#   * rational recognition strictly inside balls: imaginary part contains 0, radius < 10^max_radius_exp10, candidate from the
#     continued fraction of the exact midpoint with denominator <= max_denominator, accepted iff real.contains_exact(q);
#   * exact QQ layer: relations, invariant form = kernel of {A^T B A = B, B symmetric}, signature exact (Descartes on the
#     real-rooted characteristic polynomial, cross-checked with AA roots), normalised to the spec sign convention, orbit lattice
#     per MUM point (primitive Gram, det, Smith, evenness); optional index-2 pushdown subgroup (Reidemeister-Schreier
#     generators, image in O(A_L), word search) and Zassenhaus spinor-norm classes;
#   * negative control on a perturbed operator (recognition must fail with an ACCEPTED orbit basis).
#
# Reuse (read, not modified): independent/{apery,quartic,f32_half}_monodromy.sage, banana_second_path.sage (recognise),
#   independent/cosmo_box_s_monodromy.sage (monodromy_matrices per point, exact invariant form, R-S subgroup, O(A_L), Zassenhaus),
#   independent/cosmo_box_monodromy.sage (MUM orbit basis).
# What this module does not prove: that the recognised rational matrices ARE the monodromy (recognition step, not a theorem);
#   orbit lattice of a MUM vector is not the transcendental lattice T; nothing about physics.
# Generated-by: Claude Opus 5.5 | Verified-by: assertions in this file (producer = verifier) | Reviewed-by: --

import argparse
import hashlib
import itertools
import json
import os
import shutil
import sys
import tempfile
from fractions import Fraction

# `sage monodromy.sage` preparses this file (integer literals become Sage Integers, which common.dump_json refuses and which
# change int/Fraction semantics). Re-run the very same file unpreparsed with `sage -python`, so both invocations behave
# identically, and remove the preparse artifact monodromy.sage.py left next to this file.
if any(k.startswith("_sage_const_") for k in list(globals())) and os.environ.get("TBX_MONODROMY_NOPREPARSE") != "1":
    _src = os.path.realpath(os.path.abspath(sys.argv[0]))
    if _src.endswith(".sage.py"):
        _src = _src[:-3]
    _art = _src + ".py"
    if _src.endswith("monodromy.sage") and os.path.exists(_art):
        try:
            os.remove(_art)
        except OSError:
            pass
    os.environ["TBX_MONODROMY_NOPREPARSE"] = "1"
    sys.stdout.flush()
    os.execvp("sage", ["sage", "-python", _src] + sys.argv[1:])

from sage.all import (QQ, ZZ, AA, QQbar, CC, RR, RBF, RealField, RealBallField, ComplexBallField, PolynomialRing,
                      QuadraticField, matrix, vector, identity_matrix, lcm, gcd, floor, ceil, sign, continued_fraction,
                      SymmetricGroup, sage_eval, version)
from ore_algebra import DifferentialOperators
from ore_algebra.analytic.monodromy import monodromy_matrices

_THIS = os.path.realpath(os.path.abspath(sys.argv[0])) if (sys.argv and sys.argv[0]) else ""
TOOLBOX_DIR = os.path.dirname(_THIS) if _THIS.endswith(("monodromy.sage", "monodromy.sage.py")) else \
    os.path.dirname(os.path.realpath(os.path.abspath(__file__ if "__file__" in globals() else ".")))
if TOOLBOX_DIR not in sys.path:
    sys.path.insert(0, TOOLBOX_DIR)
import common  # noqa: E402  (sibling, DESIGN.md 0.1: guard_out, dump_json, spec_sha256, inputs_sha256, load_cert)

FAILS = []


def expect(cond, label):
    ok = bool(cond)
    print(("ok    " if ok else "FAIL  ") + label)
    if not ok:
        FAILS.append(label)
    return ok


# ======================================================================================================================
# operator construction
# ======================================================================================================================
def make_algebra(var):
    Dops, z, Dz = DifferentialOperators(QQ, str(var))
    return Dops, z, Dz


def operator_from_coefficients(coeffs, form, var="z"):
    """Integer coefficient lists (lowest degree first), form 'theta' (sum c_j theta^j) or 'd' (sum c_j D^j)."""
    Dops, z, Dz = make_algebra(var)
    Pz = Dops.base_ring()
    th = z * Dz
    L = Dops(0)
    for j, c in enumerate(coeffs):
        p = Pz([QQ(t) for t in c])
        if form == "theta":
            L = L + p * th ** j
        elif form == "d":
            L = L + p * Dz ** j
        else:
            raise ValueError("unknown operator form %r" % (form,))
    return L


def operator_from_tbx(path):
    """Read operator_d_form from a module-1 certificate. Accepted shapes: list of integer coefficient lists, or a dict with
    'coefficients' (and optional 'variable')."""
    with open(path, encoding="utf-8") as fh:
        cert = json.load(fh)
    dform = cert.get("operator_d_form")
    if dform is None:
        raise KeyError("operator_d_form missing in %s" % path)
    var = cert.get("variable", "z")
    if isinstance(dform, dict):
        var = dform.get("variable", var)
        dform = dform["coefficients"]
    return operator_from_coefficients(dform, "d", var)


def perturb(L, control, form):
    """Negative-control perturbation of L, as operator addition (no conversion between forms needed):
       {"coefficient": j, "add": [poly]}        L + poly * X^j
       {"add_coefficients": {j: poly, ...}}     (or a list indexed by j)  L + sum poly_j * X^j
    with X = theta (form 'theta') or D (form 'd')."""
    Dops = L.parent()
    z = Dops.base_ring().gen()
    Dz = Dops.gen()
    X = z * Dz if form == "theta" else Dz
    Pz = Dops.base_ring()
    adds = {}
    if "coefficient" in control:
        adds[int(control["coefficient"])] = control["add"]
    ac = control.get("add_coefficients")
    if isinstance(ac, dict):
        for k, v in ac.items():
            adds[int(k)] = v
    elif isinstance(ac, list):
        for k, v in enumerate(ac):
            if v:
                adds[k] = v
    if not adds:
        raise ValueError("negative control has no perturbation")
    out = L
    for j, poly in adds.items():
        out = out + Pz([QQ(t) for t in poly]) * X ** j
    return out


# ======================================================================================================================
# 3.1 singular points, base point, loops
# ======================================================================================================================
def _poly_label(f):
    """Primitive integer coefficient list, positive leading coefficient, lowest degree first."""
    c = [QQ(t) for t in f.list()]
    d = lcm([t.denominator() for t in c])
    ci = [ZZ(t * d) for t in c]
    g = gcd(ci)
    ci = [t // g for t in ci]
    if ci[-1] < 0:
        ci = [-t for t in ci]
    return "f:[" + ",".join(str(int(t)) for t in ci) + "]"


def singular_points(L):
    """All finite singular points (roots of the leading coefficient), one entry per root, grouped by irreducible factor.
    Returns a list of dicts {label, alias, name, point (QQbar), factor, cc} sorted by factor then (Re, Im)."""
    lc = L.leading_coefficient()
    P = lc.parent()
    out = []
    for f, _mult in sorted(lc.factor(), key=lambda fm: (fm[0].degree(), str(fm[0]))):
        if f.degree() == 0:
            continue
        roots = sorted(f.roots(QQbar, multiplicities=False), key=lambda r: (CC(r).real(), CC(r).imag()))
        lab = _poly_label(f)
        for k, r in enumerate(roots):
            label = "%s#%d" % (lab, k)
            alias = str(QQ(r)) if (f.degree() == 1) else None
            out.append({"label": label, "alias": alias, "name": alias if alias is not None else label,
                        "point": r, "factor": lab, "cc": CC(r)})
    out.sort(key=lambda s: (s["cc"].real(), s["cc"].imag()))
    return out


def pick_base_point(L, sing, base_spec="auto"):
    """Rational, non-singular base point. 'auto': from the point nearest to 0 (or 0 itself if singular), step to the right by
    the largest power of 2 not exceeding half the distance to the nearest other singular point."""
    lc = L.leading_coefficient()
    if base_spec not in (None, "auto"):
        b = QQ(base_spec)
        if lc(b) == 0:
            raise ValueError("base point %s is singular" % b)
        return b
    if not sing:
        return QQ(0)
    centre = min(sing, key=lambda s: abs(s["cc"]))
    c0 = QQ(round(centre["cc"].real() * 2 ** 20)) / 2 ** 20 if centre["alias"] is None else QQ(centre["alias"])
    others = [abs(s["cc"] - CC(c0)) for s in sing if abs(s["cc"] - CC(c0)) > 0]
    dmin = min(others) if others else RR(1)
    step = QQ(2) ** floor(RR(dmin / 2).log(2))
    b = c0 + step
    while lc(b) == 0 or min(abs(s["cc"] - CC(b)) for s in sing) < RR(step) / 2:
        step = step / 2
        b = c0 + step
    return b


def star_loops(L, base, sing, eps):
    """One counterclockwise star loop per finite singular point (ore_algebra monodromy_matrices, sing=[p])."""
    return {s["name"]: monodromy_matrices(L, base, eps=eps, sing=[s["point"]])[0] for s in sing}


def _seg_dist_exact(p, x0, y0, y1):
    """Euclidean distance (RR upper/lower approx via AA) from point p to the vertical segment {x0} x [y0, y1]."""
    px, py = AA(p.real()), AA(p.imag())
    lo, hi = min(y0, y1), max(y0, y1)
    if lo <= py <= hi:
        return abs(px - x0)
    yy = lo if py < lo else hi
    return ((px - x0) ** 2 + (py - yy) ** 2).sqrt()


def infinity_path(base, sing):
    """Explicit polygon for the loop at infinity: vertical tail base -> base + s*i*R, then the square with corners +-R +-iR
    counterclockwise, then back down the tail. R is a power of 2 with every finite singular point strictly inside the square
    (checked exactly) and |Re base| < R. The tail must clear every singular point by margin = (min |p - base|)/2."""
    K = QuadraticField(-1, 'i')
    I = K.gen()
    m = max([AA(abs(s["point"])) for s in sing] + [AA(abs(base))])
    R = QQ(2) ** (ceil(RR(m).log(2)) + 1)
    margin = min(AA(abs(s["point"] - base)) for s in sing) / 2 if sing else AA(1)
    for sgn in (1, -1):
        if all(_seg_dist_exact(s["point"], AA(base), AA(0), AA(sgn * R)) >= margin for s in sing):
            break
    else:
        raise ValueError("no vertical tail clears the singular points")
    for s in sing:
        if not (abs(AA(s["point"].real())) < R and abs(AA(s["point"].imag())) < R):
            raise ValueError("singular point outside the square")
    top = base + sgn * R * I
    if sgn == 1:   # enter on the top edge, go left: (-R+iR) -> (-R-iR) -> (R-iR) -> (R+iR) -> top
        corners = [-R + R * I, -R - R * I, R - R * I, R + R * I]
    else:          # enter on the bottom edge, go right: (R-iR) -> (R+iR) -> (-R+iR) -> (-R-iR) -> bottom
        corners = [R - R * I, R + R * I, -R + R * I, -R - R * I]
    path = [K(base), top] + corners + [top, K(base)]
    return path, {"R": str(R), "tail_direction": "+i" if sgn == 1 else "-i", "margin": str(RR(margin)),
                  "vertices": [str(v) for v in path]}


def infinity_loop(L, base, sing, eps):
    """Transition matrix along the explicit big polygon (counterclockwise around every finite singular point)."""
    path, info = infinity_path(base, sing)
    return L.numerical_transition_matrix(path, eps), info


def _contains(Pm, Q):
    return all(e.contains_zero() for e in (Pm - Q).list())


def match_infinity_order(loops, Minf, base, sing, cap=50000):
    """Search orderings (names, first loop applied first; ore_algebra composition: product = M_last * ... * M_first) whose
    product contains Minf (kind 'product') or Minf^-1 (kind 'inverse'). Angular orderings around the base (and rotations,
    reversals) first, then a capped full permutation search. Returns dict or None."""
    names = [s["name"] for s in sing if s["name"] in loops]
    if not names:
        return None
    n = Minf.nrows()
    Minv = Minf.inverse()

    def prod(order):
        P = identity_matrix(Minf.base_ring(), n)
        for nm in order:
            P = loops[nm] * P
        return P
    ang = {}
    for s in sing:
        if s["name"] in names:
            a = (s["cc"] - CC(base)).arg()
            t = a - RR.pi() / 2
            while t < 0:
                t += 2 * RR.pi()
            ang[s["name"]] = t
    angular = sorted(names, key=lambda nm: ang[nm])
    tried = set()
    cands = []
    for k in range(len(angular)):
        rot = angular[k:] + angular[:k]
        cands += [tuple(rot), tuple(reversed(rot))]
    count = 0
    for order in itertools.chain(cands, itertools.permutations(names)):
        if order in tried:
            continue
        tried.add(order)
        count += 1
        if count > cap:
            break
        P = prod(order)
        if _contains(P, Minf):
            return {"order": list(order), "kind": "product", "orderings_tried": count}
        if _contains(P, Minv):
            return {"order": list(order), "kind": "inverse", "orderings_tried": count}
    return None


def apparent_confirmed(loops):
    """Names of loops whose ball matrix contains the identity."""
    out = []
    for nm, M in loops.items():
        if _contains(M, identity_matrix(M.base_ring(), M.nrows())):
            out.append(nm)
    return out


# ======================================================================================================================
# 3.2 MUM vector and orbit basis (balls)
# ======================================================================================================================
def jordan_size(M):
    """m = smallest k with (M-1)^k containing 0 entrywise; (M-1)^(k-1) then has an entry excluding 0 (certified nonzero).
    None if no k <= n."""
    n = M.nrows()
    N = M - identity_matrix(M.base_ring(), n)
    P = identity_matrix(M.base_ring(), n)
    for k in range(1, n + 1):
        P = P * N
        if all(e.contains_zero() for e in P.list()):
            return k
    return None


def mum_vector(M, m):
    """Column of largest midpoint magnitude of (M-1)^(m-1) (a ball vector)."""
    n = M.nrows()
    N = M - identity_matrix(M.base_ring(), n)
    P = N ** (m - 1) if m > 1 else identity_matrix(M.base_ring(), n)
    col = max(range(n), key=lambda c: max(abs(CC(P[r, c].mid())) for r in range(n)))
    return P.column(col)


def _pivot_minor_det(cols):
    """Rows chosen by partial pivoting on midpoints; returns the ball determinant of that k x k minor."""
    C = matrix(cols).transpose()            # n x k ball matrix
    n, k = C.nrows(), C.ncols()
    Mm = matrix(CC, [[CC(C[r, c].mid()) for c in range(k)] for r in range(n)])
    rows, avail = [], list(range(n))
    for c in range(k):
        r = max(avail, key=lambda rr: abs(Mm[rr, c]))
        rows.append(r)
        avail.remove(r)
        if Mm[r, c] != 0:
            for rr in avail:
                Mm.add_multiple_of_row(rr, r, -Mm[rr, c] / Mm[r, c])
    return C.matrix_from_rows(sorted(rows)).det()


def orbit_basis(gens, f, words="auto"):
    """Basis (as columns) of n vectors w*f, w a word in the generators (names joined by '.', applied right to left as in
    cosmo_box_s_monodromy.sage: 'g.h' = M_g M_h f). A candidate is accepted iff the pivot-minor ball det excludes 0."""
    n = len(f)
    names = list(gens)
    if words == "auto":
        cand_words = ["f"] + names + [g + "." + h for g in names for h in names]
    else:
        cand_words = list(words)
    basis, used = [], []
    for w in cand_words:
        v = f
        if w != "f":
            for nm in reversed(w.split(".")):
                v = gens[nm] * v
        d = _pivot_minor_det(basis + [v])
        if not d.contains_zero():
            basis.append(v)
            used.append(w)
        if len(basis) == n:
            break
    if len(basis) < n:
        return None, used, None
    B = matrix(basis).transpose()
    dB = B.det()
    if dB.contains_zero():
        return None, used, dB
    return B, used, dB


# ======================================================================================================================
# 3.3 recognition strictly inside balls
# ======================================================================================================================
def recognise(z, max_radius_exp10=-40, max_denominator=10 ** 8):
    """Rational q with: imag contains 0, radius < 10^max_radius_exp10, q from the continued fraction of the exact real
    midpoint with denominator <= max_denominator, and real.contains_exact(q). Returns (q or None, radius, reason)."""
    re_, im_ = z.real(), z.imag()
    rad = max(re_.rad(), im_.rad())
    if not im_.contains_zero():
        return None, rad, "imaginary part excludes 0"
    if not (RR(rad) < RR(10) ** max_radius_exp10):
        return None, rad, "radius too large"
    mid = re_.mid().exact_rational()          # exact dyadic rational
    for q in continued_fraction(mid).convergents():
        if q.denominator() > max_denominator:
            break
        if re_.contains_exact(q):
            return q, rad, "ok"
    return None, rad, "no rational with bounded denominator inside the ball"


def recognise_matrix(X, max_radius_exp10=-40, max_denominator=10 ** 8):
    n, k = X.nrows(), X.ncols()
    Q = matrix(QQ, n, k)
    failing, worst_rad, worst_den = 0, RR(0), 1
    for a in range(n):
        for c in range(k):
            q, rad, _ = recognise(X[a, c], max_radius_exp10, max_denominator)
            worst_rad = max(worst_rad, RR(rad))
            if q is None:
                failing += 1
            else:
                Q[a, c] = q
                worst_den = max(worst_den, q.denominator())
    return (Q if failing == 0 else None), failing, worst_rad, worst_den


# ======================================================================================================================
# 3.4 exact layer
# ======================================================================================================================
def exact_relations(Rq, m, n):
    """Type of each exact generator: identity / reflection / unipotent(index) / finite order / other."""
    I = identity_matrix(QQ, n)
    out = {}
    for nm, A in Rq.items():
        if A == I:
            out[nm] = "identity"
            continue
        if A * A == I and A.det() == -1 and A.trace() == n - 2:
            out[nm] = "reflection"
            continue
        N = A - I
        k = next((j for j in range(1, n + 1) if N ** j == 0), None)
        if k is not None:
            out[nm] = "unipotent_index_%d" % k + (" (MUM, (A-1)^%d = 0 != (A-1)^%d)" % (m, m - 1) if k == m else "")
            continue
        order = next((j for j in range(2, 61) if A ** j == I), None)
        out[nm] = ("finite_order_%d" % order) if order else "other"
    return out


def invariant_form(gens):
    """Kernel over QQ of {A^T B A = B, B symmetric} for all generators. Returns (B or None, kernel dimension)."""
    n = gens[0].nrows()
    vars_ = [(i, j) for i in range(n) for j in range(i, n)]
    rows = []
    for A in gens:
        cols = []
        for (i, j) in vars_:
            E = matrix(QQ, n, n)
            E[i, j] = 1
            E[j, i] = 1
            cols.append((A.transpose() * E * A - E).list())
        for p in range(n * n):
            rows.append([c[p] for c in cols])
    K = matrix(QQ, rows).right_kernel()
    if K.dimension() != 1:
        return None, K.dimension()
    v = K.basis()[0]
    B = matrix(QQ, n, n)
    for c, (i, j) in zip(v, vars_):
        B[i, j] = c
        B[j, i] = c
    return B, 1


def _sign_changes(cs):
    s = [c for c in cs if c != 0]
    return sum(1 for a, b in zip(s, s[1:]) if (a > 0) != (b > 0))


def signature_exact(B):
    """(p, q) exactly: Descartes' rule on the characteristic polynomial (all roots real for symmetric B, so the count is
    exact), cross-checked with the AA roots."""
    chi = B.charpoly()
    cs = chi.list()
    z0 = next(k for k, c in enumerate(cs) if c != 0)
    core = cs[z0:]
    p = _sign_changes(core)
    q = _sign_changes([c * (-1) ** k for k, c in enumerate(core)])
    rts = chi.roots(AA)
    p2 = sum(mu for t, mu in rts if t > 0)
    q2 = sum(mu for t, mu in rts if t < 0)
    if (p, q) != (p2, q2):
        raise ArithmeticError("signature cross-check failed")
    return (int(p), int(q))


def normalise_sign(B, convention):
    """Overall sign so that signature(B) == convention '(p,q)'. Returns (B', signature, ok)."""
    want = tuple(int(t) for t in convention.strip("()").split(","))
    sg = signature_exact(B)
    if sg == want:
        return B, sg, True
    if (sg[1], sg[0]) == want:
        return -B, signature_exact(-B), True
    return B, sg, False


def _zspan(vs):
    den = lcm([t.denominator() for w in vs for t in w] + [1])
    H = matrix(ZZ, [[ZZ(t * den) for t in w] for w in vs]).echelon_form()
    return [vector(QQ, r) / den for r in H.rows() if not r.is_zero()]


def _orbit_closure(gens, start, max_iter=200):
    gl = list(gens) + [A.inverse() for A in gens]
    L = _zspan(start)
    for _ in range(max_iter):
        new = _zspan(L + [A * w for A in gl for w in L])
        if new == L:
            return L
        L = new
    raise RuntimeError("orbit closure did not stabilise")


def orbit_lattice(gens, start, B):
    """Z-span closure of `start` under the generators and inverses; primitive Gram w.r.t. B, det, Smith, evenness."""
    L = _orbit_closure(gens, start)
    Bm = matrix(QQ, L).transpose()
    G = Bm.transpose() * B * Bm
    G = G * lcm([t.denominator() for t in G.list()])
    content = gcd([ZZ(t) for t in G.list()])
    Gp = (G / content).change_ring(ZZ)
    closed = all(all(t in ZZ for t in (Bm.inverse() * A * Bm).list()) for A in gens) if Bm.is_square() else False
    ed = [int(abs(d)) for d in Gp.elementary_divisors()]
    return {"basis": [[str(t) for t in v] for v in L], "rank": len(L), "closed_under_generators": bool(closed),
            "primitive_gram": [[int(t) for t in r] for r in Gp.rows()], "det": int(Gp.det()),
            "smith": ed, "smith_nontrivial": [d for d in ed if d not in (0, 1)],
            "even": bool(all(Gp[a, a] % 2 == 0 for a in range(Gp.nrows())))}, L, Gp


def _sqfree_class(qv):
    qv = QQ(qv)
    n = qv.numerator() * qv.denominator()
    return ZZ(sign(n)) * ZZ(abs(n)).squarefree_part()


def zassenhaus_spinor(g, B):
    """Zassenhaus spinor-norm class of g w.r.t. B (square class of det of the form (w_i, (g-1)^-1 w_j) on im(g-1))."""
    n = g.nrows()
    I = identity_matrix(QQ, n)
    W = (g - I).column_space()
    if W.dimension() == 0:
        return 1
    ws = W.basis()
    pre = [(g - I).solve_right(w) for w in ws]
    chi = matrix(QQ, len(ws), len(ws), lambda i, j: ws[i] * B * pre[j])
    return int(_sqfree_class(chi.det()))


def pushdown_subgroup_index(Rq, center, B, start, max_word_length=5, max_elements=400000):
    """Index-2 pushdown subgroup (k = 2): Reidemeister-Schreier generators {M_p, R0 M_p R0 : p != center} with R0 the loop
    at `center` (R0^2 = 1 required). Orbit lattices of `start` under G and under the subgroup H, images of both in O(A_L)
    (permutations of the discriminant group of the G-orbit lattice), index decision: 2 iff R0's image lies outside H's
    image; else a word search for +-R0; else 'undecided'."""
    n = B.nrows()
    I = identity_matrix(QQ, n)
    R0 = Rq[center]
    if R0 * R0 != I:
        return {"error": "loop at the center is not an involution"}
    others = [Rq[k] for k in sorted(Rq) if k != center]
    G_gens = [R0] + others
    H_gens = others + [R0 * A * R0 for A in others]
    infoG, LG, GG = orbit_lattice(G_gens, start, B)
    infoH, LH, GH = orbit_lattice(H_gens, start, B)
    idx = abs(matrix(QQ, LH).det() / matrix(QQ, LG).det())
    Lb = matrix(QQ, LG).transpose()
    G_L = Lb.transpose() * B * Lb
    GLi = (G_L * G_L.denominator()).change_ring(ZZ)
    Dsm, Usm, Vsm = GLi.smith_form()
    invs = [int(abs(Dsm[i, i])) for i in range(n)]
    gensA = [GLi.inverse() * vector(QQ, Usm.inverse().column(i)) for i in range(n)]
    elems = []
    for cvec in itertools.product(*[range(t) for t in invs]):
        w = sum((c * g for c, g in zip(cvec, gensA)), vector(QQ, n))
        elems.append(vector(QQ, [t - floor(t) for t in w]))
    key = lambda w: tuple(t - floor(t) for t in w)
    index_of = {key(w): i for i, w in enumerate(elems)}

    def perm_of(A):
        Ac = Lb.inverse() * A * Lb
        return [index_of[key(Ac * w)] + 1 for w in elems]
    out = {"orbit_lattice_G": {k: infoG[k] for k in ("det", "smith", "even", "primitive_gram")},
           "orbit_lattice_H_det_primitive": int(GH.det()), "orbit_lattice_index_H_in_G": str(idx),
           "discriminant_group": {"invariants": invs, "order": len(index_of)}}
    if len(index_of) == 1:
        img_out = False
    else:
        SG = SymmetricGroup(len(elems))
        Himg = SG.subgroup([SG(perm_of(A)) for A in H_gens])
        img_out = SG(perm_of(R0)) not in Himg
        out["discriminant_group"]["order_image_H"] = int(Himg.order())
    out["discriminant_group"]["R0_image_outside_image_of_H"] = bool(img_out)
    if img_out:
        out["index"] = 2
        out["decided_by"] = "O(A_L) image"
        return out
    gl = H_gens + [A.inverse() for A in H_gens]
    seen = {tuple(I.list())}
    frontier, found, length = [I], None, 0
    for length in range(1, max_word_length + 1):
        nxt = []
        for X in frontier:
            for A in gl:
                Y = X * A
                ky = tuple(Y.list())
                if ky in seen:
                    continue
                seen.add(ky)
                nxt.append(Y)
                if Y == R0 or Y == -R0:
                    found = (length, "R0" if Y == R0 else "-R0")
        frontier = nxt
        if found or len(seen) > max_elements:
            break
    out["word_search"] = {"max_length": int(length), "elements_seen": len(seen), "found": str(found)}
    if found:
        out["index"] = 1 if found[1] == "R0" else "1 projectively (-R0 in H)"
        out["decided_by"] = "word search"
    else:
        out["index"] = "undecided (1 or 2)"
        out["decided_by"] = None
    return out


# ======================================================================================================================
# the certified pipeline
# ======================================================================================================================
def default_cfg():
    return {"base_point": "auto", "eps_exp10": -70, "working_prec_bits": 400,
            "recognition": {"max_radius_exp10": -40, "max_denominator": 100000000},
            "mum_point": "auto", "orbit_basis_words": "auto", "infinity_loop": True}


def _resolve_point(name, sing):
    if name in (None, "auto"):
        return None
    for s in sing:
        if name in (s["name"], s["label"], s["alias"]):
            return s["name"]
    try:
        q = QQ(name)
        for s in sing:
            if s["alias"] is not None and QQ(s["alias"]) == q:
                return s["name"]
    except (TypeError, ValueError):
        pass
    if name == "inf":
        return "inf"
    raise KeyError("mum_point %r is not a singular point" % (name,))


def certified_run(L, cfg, with_infinity=True):
    """Balls part of the pipeline. Returns a dict with ball matrices, recognised exact matrices (or failures), and logs."""
    eps = RBF(10) ** int(cfg["eps_exp10"])
    prec = int(cfg["working_prec_bits"])
    rec = cfg["recognition"]
    CBp = ComplexBallField(prec)
    n = L.order()
    sing = singular_points(L)
    base = pick_base_point(L, sing, cfg.get("base_point", "auto"))
    raw = star_loops(L, base, sing, eps)
    loops = {k: matrix(CBp, M) for k, M in raw.items()}
    max_rad = max([max(max(e.real().rad(), e.imag().rad()) for e in M.list()) for M in raw.values()] + [RR(0)])
    app = apparent_confirmed(loops)
    gens = {k: M for k, M in loops.items() if k not in app}
    res = {"n": n, "sing": sing, "base": base, "loops": loops, "apparent": app, "gens": gens,
           "max_ball_radius": RR(max_rad)}
    # infinity
    Minf, inf_info, match = None, None, None
    if with_infinity and sing:
        Minf_raw, inf_info = infinity_loop(L, base, sing, eps)
        Minf = matrix(CBp, Minf_raw)
        match = match_infinity_order(gens, Minf, base, [s for s in sing if s["name"] in gens])
    res.update({"Minf": Minf, "infinity_path": inf_info, "infinity_match": match})
    # MUM
    jsz = {k: jordan_size(M) for k, M in gens.items()}
    if Minf is not None:
        jsz["inf"] = jordan_size(Minf)
    res["jordan_sizes"] = jsz
    mp = _resolve_point(cfg.get("mum_point", "auto"), sing)
    if mp is None:
        cands = [k for k, v in jsz.items() if v is not None and k != "inf"]
        mp = max(cands, key=lambda k: jsz[k]) if cands else None
    res["mum_point"] = mp
    if mp is None or jsz.get(mp) is None:
        res["error"] = "no unipotent loop for the MUM point"
        return res
    m = jsz[mp]
    Mmum = Minf if mp == "inf" else gens[mp]
    f = mum_vector(Mmum, m)
    B, words, dB = orbit_basis(gens, f, cfg.get("orbit_basis_words", "auto"))
    res.update({"m": m, "orbit_basis_words": words, "orbit_basis_det": dB})
    if B is None:
        res["error"] = "orbit basis not accepted (ball determinant contains 0 or too few vectors)"
        return res
    Binv = B.inverse()
    Rq, failing, worst_rad, worst_den, total = {}, 0, RR(0), 1, 0
    for k, M in gens.items():
        Q, fl, wr, wd = recognise_matrix(Binv * M * B, rec["max_radius_exp10"], rec["max_denominator"])
        failing += fl
        total += n * n
        worst_rad, worst_den = max(worst_rad, wr), max(worst_den, wd)
        Rq[k] = Q
    Rinf = None
    if Minf is not None:
        Rinf, fl_inf, _, _ = recognise_matrix(Binv * Minf * B, rec["max_radius_exp10"], rec["max_denominator"])
        res["infinity_failing_entries"] = fl_inf
    res.update({"B": B, "Rq": Rq, "Rinf": Rinf, "failing": failing, "total_entries": total,
                "worst_recognised_radius": worst_rad, "worst_denominator": worst_den})
    return res


def exact_layer(res, sign_convention):
    n = res["n"]
    I = identity_matrix(QQ, n)
    Rq = res["Rq"]
    m = res["m"]
    out = {}
    out["relations"] = exact_relations(Rq, m, n)
    match = res["infinity_match"]
    if match is not None and res.get("Rinf") is not None:
        P = I
        for nm in match["order"]:
            P = Rq[nm] * P
        tgt = res["Rinf"] if match["kind"] == "product" else res["Rinf"].inverse()
        out["infinity_product_exact"] = bool(P == tgt)
        out["relations"]["inf"] = exact_relations({"inf": res["Rinf"]}, m, n)["inf"]
    gens = [Rq[k] for k in sorted(Rq)]
    Bf, kdim = invariant_form(gens)
    out["invariant_form_kernel_dim"] = int(kdim)
    if Bf is None:
        return out, None
    Bf, sg, ok = normalise_sign(Bf, sign_convention)
    out["invariant_form"] = Bf
    out["signature"] = sg
    out["signature_matches_convention"] = ok
    # MUM points: every generator (and inf when exact) whose exact unipotency index is m
    mum_mats = {k: A for k, A in Rq.items() if (A - I) ** m == 0 and (A - I) ** (m - 1) != 0}
    if res.get("Rinf") is not None:
        A = res["Rinf"]
        if (A - I) ** m == 0 and (A - I) ** (m - 1) != 0:
            mum_mats["inf"] = A
    mvec, olat = {}, {}
    for k, A in sorted(mum_mats.items()):
        if k == res["mum_point"]:
            start = [vector(QQ, [1] + [0] * (n - 1))]          # the orbit basis starts with f
        else:
            start = ((A - I) ** (m - 1)).column_space().basis()
            start = [vector(QQ, v) for v in start]
        mvec[k] = [[str(t) for t in v] for v in start]
        olat[k] = orbit_lattice(gens, start, Bf)[0]
    out["mum_vectors"] = mvec
    out["orbit_lattice"] = olat
    return out, Bf


def analyse(L, cfg, sign_convention, with_infinity=True):
    res = certified_run(L, cfg, with_infinity)
    if "error" in res or res["failing"] > 0:
        return res, None, None
    ex, Bf = exact_layer(res, sign_convention)
    return res, ex, Bf


def negative_control(Lbad, cfg):
    """Certified pipeline on the perturbed operator. 'failed_as_designed' requires an ACCEPTED orbit basis (ball det excludes
    0) and at least one entry refused by recognition; an exception or a degenerate basis is not counted as a designed fail."""
    try:
        res = certified_run(Lbad, cfg, with_infinity=False)
    except Exception as e:  # reported, never counted as a designed failure
        return {"failing_entries": None, "basis_accepted": False, "failed_as_designed": False,
                "error": "%s: %s" % (type(e).__name__, e)}
    accepted = "B" in res and res.get("B") is not None
    fl = res.get("failing")
    return {"failing_entries": None if fl is None else int(fl), "total_entries": int(res.get("total_entries", 0)),
            "basis_accepted": bool(accepted), "orbit_basis_words": res.get("orbit_basis_words"),
            "base_point": str(res["base"]), "singular_points": {s["name"]: str(s["cc"]) for s in res["sing"]},
            "failed_as_designed": bool(accepted and fl is not None and fl > 0), "error": res.get("error")}


def build_certificate(name, res, ex, neg, extra):
    def mstr(A):
        return [[str(t) for t in r] for r in A.rows()]
    cert = {
        "certificate": "TBX_%s_MONODROMY" % name.upper(),
        "module": "k3_astro/toolbox/monodromy.sage",
        "status": "toolbox output; recognition inside certified balls (not a theorem); producer = verifier",
        "base_point": str(res["base"]),
        "singular_points": {s["name"]: str(s["cc"]) for s in res["sing"]},
        "singular_point_labels": {s["name"]: s["label"] for s in res["sing"]},
        "apparent_confirmed": sorted(res["apparent"]),
        "max_ball_radius": "%.3e" % res["max_ball_radius"],
        "worst_recognised_radius": "%.3e" % res["worst_recognised_radius"],
        "worst_denominator": int(res["worst_denominator"]),
        "jordan_sizes_from_balls": {k: (None if v is None else int(v)) for k, v in res["jordan_sizes"].items()},
        "mum_point": res["mum_point"], "jordan_size_m": int(res["m"]),
        "infinity_path": res["infinity_path"],
        "infinity_order": None if res["infinity_match"] is None else res["infinity_match"],
        "infinity_product_exact": ex.get("infinity_product_exact"),
        "orbit_basis_words": list(res["orbit_basis_words"]),
        "orbit_basis_det_ball": str(res["orbit_basis_det"]),
        "R_orbit_basis": {k: mstr(A) for k, A in res["Rq"].items()},
        "R_infinity_orbit_basis": None if res.get("Rinf") is None else mstr(res["Rinf"]),
        # review fix 2026-12-10 (MEDIUM): entries of the infinity loop refused by recognition (None: loop not computed)
        "infinity_failing_entries": None if res.get("infinity_failing_entries") is None
        else int(res["infinity_failing_entries"]),
        "relations": ex["relations"],
        "invariant_form_kernel_dim": ex["invariant_form_kernel_dim"],
        "invariant_form_orbit_basis": mstr(ex["invariant_form"]) if "invariant_form" in ex else None,
        "signature": list(ex["signature"]) if "signature" in ex else None,
        "mum_vectors": ex.get("mum_vectors"),
        "orbit_lattice": ex.get("orbit_lattice"),
        "negative_control": neg,
    }
    cert.update(extra)
    return cert


def write_certificate(cert, out_dir, name, runinfo=None):
    d = common.guard_out(out_dir)
    path = os.path.join(d, "TBX_%s_MONODROMY.json" % name.upper())
    common.dump_json(cert, path)
    if runinfo is not None:
        common.dump_json(runinfo, os.path.join(d, "RUNINFO_MONODROMY_%s.json" % name.upper()))
    return path


# ======================================================================================================================
# CLI
# ======================================================================================================================
def run_spec(spec_path, operator_path, out_dir):
    with open(spec_path, encoding="utf-8") as fh:
        spec = json.load(fh)
    name = spec["name"]
    op = spec["operator"]
    var = op.get("variable", "z")
    has_tr = bool(op.get("transforms"))
    if operator_path:
        L = operator_from_tbx(operator_path)
        if not has_tr:
            Ls = operator_from_coefficients(op["coefficients"], op["form"], var)
            if str(L.parent().base_ring().gen()) != var or L.order() != Ls.order():
                print("FAIL  module-1 operator does not match the spec operator (variable or order)")
                return 1
            n_ = L.order()
            Ls = L.parent()(Ls)
            if not all(L[j] * Ls[n_] == Ls[j] * L[n_] for j in range(n_ + 1)):
                print("FAIL  module-1 operator is not proportional to the spec operator")
                return 1
        inputs = common.inputs_sha256([operator_path])
    else:
        if has_tr:
            print("REFUSED: spec has transforms; pass --operator DIR/TBX_<NAME>_OPERATOR.json from pfop.py")
            return 2
        L = operator_from_coefficients(op["coefficients"], op["form"], var)
        inputs = {}
    mcfg = dict(default_cfg())
    mcfg.update({k: v for k, v in spec.get("monodromy", {}).items() if k in default_cfg()})
    conv = spec.get("lattice", {}).get("sign_convention", "(2,1)")
    res, ex, Bf = analyse(L, mcfg, conv, with_infinity=bool(mcfg.get("infinity_loop", True)))
    neg = None
    nc = spec.get("monodromy", {}).get("negative_control")
    tbx_neg = None
    if operator_path:
        with open(operator_path, encoding="utf-8") as fh:
            tbx_neg = (json.load(fh).get("negative_control") or {}).get("operator_d_form")
    if nc:
        if tbx_neg is not None:            # the perturbed operator as built by module 1 (pfop.py)
            Lbad = operator_from_coefficients(tbx_neg, "d", str(L.parent().base_ring().gen()))
            neg_src = "module-1 negative_control.operator_d_form"
        else:
            form = nc.get("form", "d" if (has_tr or operator_path) else op["form"])
            base_op = L if (has_tr or operator_path) and form == "d" else operator_from_coefficients(op["coefficients"], op["form"], var)
            Lbad = perturb(base_op, nc, form)
            neg_src = "spec negative_control applied in %s-form" % form
        neg = negative_control(Lbad, mcfg)
        neg["perturbed_operator_source"] = neg_src
    if ex is None:
        print("FAIL  certified part did not complete: %s" % res.get("error", "%s entries not recognised" % res.get("failing")))
        cert = {"certificate": "TBX_%s_MONODROMY" % name.upper(), "verdict": "FAILED: certified part",
                "error": res.get("error"), "failing_entries": res.get("failing"), "negative_control": neg,
                "spec_sha256": common.spec_sha256(spec), "inputs_sha256": inputs}
        write_certificate(cert, out_dir, name)
        return 1
    extra = {"spec_sha256": common.spec_sha256(spec), "inputs_sha256": inputs, "sign_convention": conv}
    sub = spec.get("lattice", {}).get("subgroup_index")
    if sub and Bf is not None:
        if sub.get("kind") == "pushdown_even_winding" and int(sub.get("k", 2)) == 2:
            centre = _resolve_point(sub.get("center", "0"), res["sing"])
            extra["subgroup_index"] = pushdown_subgroup_index(res["Rq"], centre, Bf, [vector(QQ, [1] + [0] * (res["n"] - 1))])
        else:
            extra["subgroup_index"] = {"error": "unsupported subgroup_index %r" % (sub,)}
        extra["spinor_norm_classes_zassenhaus"] = {k: zassenhaus_spinor(A, Bf) for k, A in res["Rq"].items()}
    ok = (ex["invariant_form_kernel_dim"] == 1 and ex.get("signature_matches_convention", False)
          and (neg is None or nc.get("expect", "recognition_fails") != "recognition_fails" or neg["failed_as_designed"]))
    cert = build_certificate(name, res, ex, neg, extra)
    cert["verdict"] = "ALL_EXPECTATIONS_MET" if ok else "FAILED"
    if ok and bool(mcfg.get("infinity_loop", True)) and res.get("Rinf") is None:
        # review fix 2026-12-10 (MEDIUM): never an unqualified ALL_EXPECTATIONS_MET when the infinity loop was asked
        # for and not recognised (its ball match to a product of the finite loops, if any, is recorded separately)
        cert["verdict"] = ("ALL_EXPECTATIONS_MET (finite loops); infinity loop not recognised (%s entries refused)"
                           % cert.get("infinity_failing_entries"))
    write_certificate(cert, out_dir, name, {"sage_version": version(), "module": "monodromy.sage"})
    print("verdict:", cert["verdict"])
    return 0 if ok else 1


# ======================================================================================================================
# self-test (quartic mirror, DESIGN.md section 3 "Self-test")
# ======================================================================================================================
QUARTIC_PIN = ("k3_astro/independent/quartic_monodromy.sage", 31)
QUARTIC_CERT = "k3_astro/certificates/K3_ASTRO_QUARTIC_MONODROMY.json"
COSMO_S_CERT = "k3_astro/certificates/K3_ASTRO_COSMO_BOX_S_MONODROMY.json"


def quartic_from_pin(c3):
    """The quartic-mirror operator read from the pinned repo line (read-only), evaluated with th = x*Dx and c3."""
    path, line = QUARTIC_PIN
    with open(common.repo_path(path), encoding="utf-8") as fh:
        src = fh.read().splitlines()[line - 1].strip()
    if not src.startswith("return "):
        raise ValueError("pinned line changed: %r" % src)
    Dops, x, Dx = make_algebra("x")
    return sage_eval(src[len("return "):], locals={"th": x * Dx, "x": x, "c3": ZZ(c3)}), src


def self_test():
    del FAILS[:]
    print("== monodromy.sage self-test: quartic mirror (pinned %s:%d)" % QUARTIC_PIN)
    L, src = quartic_from_pin(4)
    expect(L.order() == 3, "operator read from the pinned line: %s (c3 = 4), order 3" % src)
    cfg = default_cfg()
    cfg["mum_point"] = "0"
    res, ex, Bf = analyse(L, cfg, "(2,1)")
    sing = res["sing"]
    print("      singular points:", {s["name"]: s["label"] for s in sing}, " base point:", res["base"])
    expect(res["base"] != 0 and L.leading_coefficient()(res["base"]) != 0, "base point rational and non-singular")
    expect(len(res["gens"]) == 2 and not res["apparent"], "2 finite generators, no apparent point")
    expect(res["m"] == 3, "Jordan size at the MUM point 0 read from ball ranks: m = %s" % res["m"])
    expect(not res["orbit_basis_det"].contains_zero(), "orbit basis accepted: ball determinant excludes 0 (words %s)"
           % res["orbit_basis_words"])
    expect(res["failing"] == 0, "all %d entries recognised inside their balls (worst radius %.2e, worst denominator %s)"
           % (res["total_entries"], res["worst_recognised_radius"], res["worst_denominator"]))
    if ex is None:
        expect(False, "exact layer reached")
        return finish(None)
    I3 = identity_matrix(QQ, 3)
    refl = [k for k, t in ex["relations"].items() if t == "reflection"]
    expect(len(refl) == 1 and refl[0] != "0", "exact: the loop around the other finite point is a reflection "
           "(A^2 = 1, det -1, trace 1): %s" % refl)
    A0 = res["Rq"]["0"]
    expect((A0 - I3) ** 3 == 0 and (A0 - I3) ** 2 != 0, "exact: MUM relation (A0-1)^3 = 0 != (A0-1)^2")
    expect(ex["invariant_form_kernel_dim"] == 1, "exact invariant form unique up to scale")
    expect(ex["signature"] == (2, 1) and Bf == Bf.transpose(), "signature normalised to (2,1): %s" % (ex["signature"],))
    expect(all(A.transpose() * Bf * A == Bf for A in res["Rq"].values()), "A^T B A = B for every generator (exact)")
    ol = ex["orbit_lattice"]["0"]
    ref_det = common.load_cert(QUARTIC_CERT, "orbit_lattice_det")
    expect(ol["closed_under_generators"] and Fraction(ol["det"]) == Fraction(str(ref_det)),
           "primitive det of the orbit lattice %s == %s orbit_lattice_det %s" % (ol["det"], QUARTIC_CERT, ref_det))
    match = res["infinity_match"]
    expect(match is not None, "infinity loop (explicit square, R = %s) contained in a product of the finite loops: %s"
           % (res["infinity_path"]["R"], match))
    expect(ex.get("infinity_product_exact") is True, "exact: recognised infinity matrix equals the exact product")
    expect(res["Rinf"] is not None and ex["relations"].get("inf", "").startswith("finite_order"),
           "infinity loop recognised exactly, relation: %s" % ex["relations"].get("inf"))
    # ∞-matching negative: a wrong matrix (the MUM loop alone) must not be matched
    wrong = match_infinity_order(res["gens"], res["loops"]["0"], res["base"], sing)
    expect(wrong is None, "NEGATIVE: the MUM loop alone is not matched as the infinity loop")
    # Zassenhaus on unipotent: class 1 (exact layer smoke test)
    expect(zassenhaus_spinor(A0, Bf) == 1, "Zassenhaus spinor class of the unipotent MUM loop is 1")

    # ---- recognition: containment, not closeness
    print("== recognition: containment vs closeness")
    RB = RealBallField(400)
    CB = ComplexBallField(400)
    q = QQ(-4)
    good = CB(RB(q, RR(10) ** -50), RB(0, RR(10) ** -50))
    shifted = CB(RB(q + QQ(1) / 10 ** 35, RR(10) ** -50), RB(0, RR(10) ** -50))
    rq, rrad, _ = recognise(good)
    expect(rq == q and RR(rrad) < RR(10) ** -40, "unshifted ball (radius %.1e) recognised as %s" % (rrad, rq))
    sq, srad, sreason = recognise(shifted)
    expect(RR(srad) < RR(10) ** -40, "shifted ball passes the radius bound (radius %.1e): refusal must come from containment"
           % srad)
    close = abs(RealField(400)(shifted.real().mid()) - q) < RealField(400)(10) ** -30
    expect(close, "a closeness test |mid - q| < 1e-30 WOULD accept the shifted ball (control is discriminating)")
    expect(sq is None, "NEGATIVE: ball with midpoint shifted by 1e-35 refused (%s)" % sreason)
    big = CB(RB(q, RR(10) ** -20), 0)
    expect(recognise(big)[0] is None, "NEGATIVE: ball of radius 1e-20 refused (radius bound)")
    im = CB(RB(q, RR(10) ** -50), RB(QQ(1) / 10 ** 30, RR(10) ** -50))
    expect(recognise(im)[0] is None, "NEGATIVE: ball whose imaginary part excludes 0 refused")

    # ---- negative control (4θ+3) -> (5θ+3)
    print("== negative control: (4θ+3) -> (5θ+3)")
    Lbad, src_bad = quartic_from_pin(5)
    neg = negative_control(Lbad, cfg)
    ref_neg = common.load_cert(QUARTIC_CERT, "negative_control_failing_entries")
    expect(Fraction(str(ref_neg)) > Fraction("0"), "reference %s negative_control_failing_entries = %s > 0" % (QUARTIC_CERT, ref_neg))
    expect(neg["basis_accepted"], "perturbed operator: orbit basis ACCEPTED (ball det excludes 0), base %s, points %s"
           % (neg.get("base_point"), neg.get("singular_points")))
    expect(neg["failed_as_designed"] and neg["failing_entries"] > 0,
           "NEGATIVE CONTROL fails as designed: %s of %s entries refused by recognition"
           % (neg["failing_entries"], neg.get("total_entries")))

    # ---- exact-layer unit test of the pushdown subgroup / Zassenhaus code (NOT a regression: the inputs are the recognised
    #      exact matrices already stored in the certificate, no balls are recomputed here)
    print("== exact-layer unit test: pushdown subgroup + Zassenhaus on %s (stored exact matrices)" % COSMO_S_CERT)
    cs = common.load_cert(COSMO_S_CERT)
    Rs = {k: matrix(QQ, [[QQ(t) for t in r] for r in v]) for k, v in cs["R_orbit_basis"].items()}
    Bs = matrix(QQ, [[QQ(t) for t in r] for r in cs["invariant_form_orbit_basis"]])
    expect(all(A.transpose() * Bs * A == Bs for A in Rs.values()), "stored generators preserve the stored form (exact)")
    sub = pushdown_subgroup_index(Rs, "0", Bs, [vector(QQ, [1, 0, 0, 0, 0])])
    expect(str(sub.get("index")) == str(cs["index_Gs_over_GSigma"]) and sub.get("decided_by") == "O(A_L) image",
           "pushdown_subgroup_index: index %s (decided by %s) == certificate index_Gs_over_GSigma %s"
           % (sub.get("index"), sub.get("decided_by"), cs["index_Gs_over_GSigma"]))
    expect([str(t) for t in sub["discriminant_group"]["invariants"]] == [str(t) for t in cs["discriminant_group"]["invariants"]]
           and str(sub["orbit_lattice_H_det_primitive"]) == str(cs["orbit_lattice_GSigma_det_primitive"]),
           "discriminant invariants %s and subgroup orbit-lattice det %s match the certificate"
           % (sub["discriminant_group"]["invariants"], sub["orbit_lattice_H_det_primitive"]))
    zs = {k: zassenhaus_spinor(A, Bs) for k, A in Rs.items()}
    expect({k: str(v) for k, v in zs.items()} == {k: str(v) for k, v in cs["spinor_norm_classes_zassenhaus"].items()}, "Zassenhaus classes %s match the certificate" % zs)
    Rbad = dict(Rs)
    Rbad["a"] = Rs["0"]                      # NEGATIVE: replace a generator; R0 then lies in the subgroup
    sub_bad = pushdown_subgroup_index(Rbad, "0", Bs, [vector(QQ, [1, 0, 0, 0, 0])])
    expect(str(sub_bad.get("index")) != "2", "NEGATIVE: with R_a := R0 the subgroup contains R0 and index 2 is NOT reported "
           "(got %s)" % sub_bad.get("index"))

    # ---- certificate (temp dir only), determinism, --out guard
    print("== certificate")
    tmp = tempfile.mkdtemp(prefix="tbx_monodromy_")
    try:
        spec_like = {"name": "quartic_mirror_selftest", "operator": {"repo_transcription": "%s:%d" % QUARTIC_PIN,
                                                                     "args": {"c3": 4}}}
        extra = {"spec_sha256": common.spec_sha256(spec_like), "inputs_sha256": {}, "sign_convention": "(2,1)",
                 "spinor_norm_classes_zassenhaus": {k: zassenhaus_spinor(A, Bf) for k, A in res["Rq"].items()},
                 "self_test": True}
        cert = build_certificate("quartic_mirror_selftest", res, ex, neg, extra)
        cert["verdict"] = "ALL_EXPECTATIONS_MET" if not FAILS else "FAILED: " + "; ".join(FAILS)
        p1 = write_certificate(cert, os.path.join(tmp, "a"), "quartic_mirror_selftest")
        # review fix 2026-12-10 (LOW): determinism is tested by RECOMPUTING (balls, recognition, exact layer, negative
        # control) a second time from the operator, not by writing the same dict twice
        res2, ex2, Bf2 = analyse(L, cfg, "(2,1)")
        neg2 = negative_control(Lbad, cfg)
        extra2 = dict(extra, spinor_norm_classes_zassenhaus={k: zassenhaus_spinor(A, Bf2) for k, A in res2["Rq"].items()})
        cert2 = build_certificate("quartic_mirror_selftest", res2, ex2, neg2, extra2)
        cert2["verdict"] = cert["verdict"]
        p2 = write_certificate(cert2, os.path.join(tmp, "b"), "quartic_mirror_selftest")
        b1, b2 = open(p1, "rb").read(), open(p2, "rb").read()
        expect(b1 == b2, "certificate deterministic (byte-identical across two independent recomputations)")
        back = json.loads(b1.decode("utf-8"))
        expect(back["orbit_lattice"]["0"]["det"] == ol["det"] and back["negative_control"]["failing_entries"] > 0,
               "certificate re-read: orbit_lattice.0.det and negative_control.failing_entries")
        expect(common.out_refusal(common.repo_path("k3_astro/certificates")) is not None,
               "--out guard refuses k3_astro/certificates")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    return finish(neg)


def finish(neg):
    print("monodromy.sage self-test: %s (%d failure(s))" % ("PASS" if not FAILS else "FAIL", len(FAILS)))
    for f in FAILS:
        print("   failed:", f)
    return 0 if not FAILS else 1


def main(argv):
    ap = argparse.ArgumentParser(prog="monodromy.sage")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--operator")
    ap.add_argument("--spec")
    ap.add_argument("--out")
    a = ap.parse_args(argv)
    if a.self_test:
        return self_test()
    if not a.spec:
        ap.error("--spec is required (or --self-test)")
    if common.out_refusal(a.out) is not None:
        common.guard_out(a.out)   # exits 2
    return run_spec(a.spec, a.operator, a.out)


if __name__ == "__main__":
    sys.exit(int(main(sys.argv[1:])))
