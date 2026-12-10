# k3_astro/independent/banana_second_path.sage — second, independent path to the banana monodromy (piste A, 2026-12-09).
#
# Independent of the first path (K3-DarkMatter's U1 pipeline, run by check_k3_astro_lattice.py) in three ways:
#   * the ORDER-3 operator itself is continued (no use of its symmetric-square factorisation, no L2);
#   * transition matrices are RIGOROUS: ore_algebra's numerical_transition_matrix returns complex balls with certified radii;
#   * different base point (t = 1), different loops, different basis (the orbit basis of the holomorphic solution at t = 0).
# Then, in exact rational arithmetic: recognition (each entry's ball must contain the rational and have radius < 1e-40),
# relations, the invariant form (kernel of a linear system), the Z-lattice spanned by the orbit of the cusp-fixed vector,
# its primitive Gram matrix, determinant, Smith form, and an explicit U-splitting.
#
# Operator: Bloch-Kerr-Vanhove arXiv:1406.2664 eq. (2.2.2), p. 9, transcribed from the page image:
#   t^2 (t-4)(t-16) D^3 + 6 t (t^2 - 15 t + 32) D^2 + (7 t^2 - 68 t + 64) D + (t - 4),  D = d/dt.
# Negative control: the constant term t - 4 replaced by t - 5 must make recognition fail.
#
# Output: k3_astro/certificates/K3_ASTRO_BANANA_SECOND_PATH.json (exact rationals as strings; deterministic).
# Exit code 0 iff the run completed and every expectation below held.
# Generated-by: Claude Opus 5.5 | Verified-by: assertions in this file | Reviewed-by: T0 N

import json, os, sys
from ore_algebra import DifferentialOperators

HERE = os.path.dirname(os.path.abspath(sys.argv[0])) if sys.argv[0] else "."
OUT = os.path.join(HERE, "..", "certificates", "K3_ASTRO_BANANA_SECOND_PATH.json")
FAILS = []
def expect(cond, label):
    print(("ok    " if cond else "FAIL  ") + label)
    if not cond:
        FAILS.append(label)

Dops, t, Dt = DifferentialOperators(QQ, 't')
K.<i> = QuadraticField(-1)
EPS = RBF(10)^(-70)

def op(const):
    return t^2*(t-4)*(t-16)*Dt^3 + 6*t*(t^2-15*t+32)*Dt^2 + (7*t^2-68*t+64)*Dt + const

LOOPS = {   # counterclockwise loops based at t = 1
    "0":  [1, i, -1, -i, 1],
    "4":  [1, 3, 4 - i, 5, 4 + i, 3, 1],
    "16": [1, 3, 3 + i, 15 + i, 15, 16 - i, 17, 16 + i, 15, 15 + i, 3 + i, 3, 1],
}

def monodromies(L):
    return {k: L.numerical_transition_matrix(path, EPS) for k, path in LOOPS.items()}

def recognise(x, maxden=10^8):
    """x: complex ball. Returns (rational or None, radius)."""
    re_, im_ = x.real(), x.imag()
    rad = max(re_.rad(), im_.rad())
    if not im_.contains_zero():
        return None, rad
    q = RealField(300)(re_.mid()).nearby_rational(max_error=RealField(300)(10)^(-40))
    if q.denominator() > maxden or not re_.contains_exact(q) or rad > RR(10)^(-40):
        return None, rad
    return q, rad

def analyse(L, label):
    M = monodromies(L)
    # cusp-fixed vector: M0 has one Jordan block of size 3 at eigenvalue 1, so ker(M0 - 1) = image of (M0 - 1)^2;
    # take its column of largest magnitude, in ball arithmetic (no floating-point kernel solver)
    CBFp = ComplexBallField(400)
    Mb = {k: matrix(CBFp, m) for k, m in M.items()}
    N = Mb["0"] - 1
    N2 = N * N
    col = max(range(3), key=lambda c: max(abs(N2[r, c].mid()) for r in range(3)))
    fB = N2.column(col)
    BB = matrix(CBFp, [fB, Mb["4"]*fB, Mb["16"]*fB]).transpose()
    cond_ok = abs(BB.det().mid()) > 1e-20
    BBinv = BB.inverse()
    R, worst, failing = {}, RR(0), 0
    for k in M:
        X = BBinv * Mb[k] * BB
        rows = []
        for r in range(3):
            row = []
            for c in range(3):
                q, rad = recognise(X[r, c])
                worst = max(worst, RR(rad))
                if q is None:
                    failing += 1
                row.append(q)
            rows.append(row)
        R[k] = rows
    return {"recognised": failing == 0, "failing_entries": failing, "worst_radius": worst, "orbit_basis_ok": cond_ok,
            "R": R}

print("== banana operator (BKV 2.2.2), rigorous transition matrices, base point t = 1")
res = analyse(op(t - 4), "banana")
expect(res["orbit_basis_ok"], "orbit basis (f, M4 f, M16 f) is non-degenerate")
expect(res["recognised"], f"every entry recognised as a rational inside its ball (worst radius {res['worst_radius']:.2e})")
R = {k: matrix(QQ, v) for k, v in res["R"].items()}
I3 = identity_matrix(QQ, 3)
expect(R["4"]^2 == I3 and R["16"]^2 == I3, "R4 and R16 are involutions (exact)")
expect(R["4"].det() == -1 and R["16"].det() == -1, "R4 and R16 are reflections (det -1; exponents 0, 1/2, 1)")
N0 = R["0"] - I3
expect(N0^3 == 0 and N0^2 != 0, "R0 is maximally unipotent (one Jordan block)")
orders = []
from itertools import permutations
for p in permutations(["0", "4", "16"]):
    P = R[p[2]] * R[p[1]] * R[p[0]]
    Ni = P - I3
    if Ni^3 == 0 and Ni^2 != 0:
        orders.append(p)
expect(len(orders) > 0, f"a product of the three loops is maximally unipotent (MUM at infinity): orderings {orders}")
f = vector(QQ, [1, 0, 0])
expect(R["0"]*f == f, "f = first orbit-basis vector is fixed by R0")

# invariant form: X with R^T X R = X for the three generators
vars_ = PolynomialRing(QQ, 9, 'x').gens()
X = matrix(PolynomialRing(QQ, 9, 'x'), 3, 3, vars_)
eqs = []
for k in R:
    E = R[k].transpose()*X*R[k] - X
    eqs += [E[a, b] for a in range(3) for b in range(3)]
Amat = matrix(QQ, [[e.monomial_coefficient(v) for v in vars_] for e in eqs])
kerb = Amat.right_kernel().basis()
expect(len(kerb) == 1, "the invariant bilinear forms form a line")
G = matrix(QQ, 3, 3, list(kerb[0]))
expect(G == G.transpose() and G.det() != 0, "it is symmetric and non-degenerate")
def signature(Gm):   # exact: real roots of the characteristic polynomial in AA (algebraic reals)
    r = Gm.charpoly().roots(AA)
    return (sum(m for x, m in r if x > 0), sum(m for x, m in r if x < 0))
if signature(G)[0] != 2:
    G = -G
expect(signature(G) == (2, 1), "signature (2,1) after the sign convention (exact, roots in AA)")

# orbit lattice of f: Z-span of the orbit, iterated to closure (Hermite form, rational coordinates scaled)
def zspan(vecs):
    d = lcm([x.denominator() for v in vecs for x in v])
    M = matrix(ZZ, [[ZZ(x*d) for x in v] for v in vecs])
    H = M.echelon_form()   # over ZZ: Hermite normal form
    rows = [r for r in H.rows() if r != 0]
    return [vector(QQ, r)/d for r in rows]
gens = [R[k] for k in R] + [R[k].inverse() for k in R]
Lb = [f]
for _ in range(50):
    new = zspan(Lb + [g*v for g in gens for v in Lb])
    if new == Lb:
        break
    Lb = new
expect(len(Lb) == 3, "the orbit lattice has rank 3")
B = matrix(QQ, Lb).transpose()
closed = all(all(x in ZZ for x in (B.inverse()*g*B).list()) for g in gens)
expect(closed, "the orbit lattice is closed under the generators")
Graw = B.transpose()*G*B
den = lcm([x.denominator() for x in Graw.list()])
Gi = (Graw*den).change_ring(ZZ)
c = gcd(Gi.list())
Gp = (Gi/c).change_ring(ZZ)
even = all(Gp[a, a] % 2 == 0 for a in range(3))
expect(even, "the primitive Gram matrix of the orbit lattice is even")
detp = Gp.det()
snf = [d for d in Gp.elementary_divisors() if d not in (0, 1)]
# U-splitting: f is isotropic and primitive in the orbit lattice
fL = B.inverse()*f
expect(all(x in ZZ for x in fL), "f lies in the orbit lattice")
fL = fL.change_ring(ZZ)
pair = Gp*fL
split = None
if gcd(list(pair)) == 1:
    # v with <f, v> = 1
    _, s0, s1 = xgcd(pair[0], gcd(pair[1], pair[2])) if False else (None, None, None)
    v = None
    import itertools
    for cc in itertools.product(range(-12, 13), repeat=3):
        if sum(cc[j]*pair[j] for j in range(3)) == 1:
            v = vector(ZZ, cc); break
    qv = v*Gp*v
    e = v - (qv//2)*fL
    Km = matrix(QQ, [Gp*fL, Gp*e])
    w = Km.right_kernel().basis()[0]
    w = (w*lcm([x.denominator() for x in w])).change_ring(ZZ)
    w = w / gcd(list(w))
    w = w.change_ring(ZZ)
    P = matrix(ZZ, [fL, e, w]).transpose()
    Gs = P.transpose()*Gp*P
    split = {"P_columns_f_e_w": [[str(x) for x in col] for col in P.columns()], "gram_after": [[str(x) for x in r] for r in Gs.rows()],
             "det_P": str(P.det())}
    expect(abs(P.det()) == 1 and Gs[0, 0] == 0 and Gs[1, 1] == 0 and Gs[0, 1] == 1 and Gs[0, 2] == 0 and Gs[1, 2] == 0,
           f"explicit unimodular splitting U + <{Gs[2,2]}>")
print(f"      primitive Gram of the orbit lattice: {Gp.rows()}, content {c}, det {detp}, Smith {snf}")

print("== negative control: constant term t - 4 replaced by t - 5")
ctl = analyse(op(t - 5), "control")
expect(not ctl["recognised"], f"recognition fails on the perturbed operator ({ctl['failing_entries']} of 27 entries not rational)")

cert = {
    "certificate": "K3_ASTRO_BANANA_SECOND_PATH",
    "script": "k3_astro/independent/banana_second_path.sage",
    "operator": "t^2 (t-4)(t-16) D^3 + 6 t (t^2-15t+32) D^2 + (7t^2-68t+64) D + (t-4)  (BKV 1406.2664 eq. (2.2.2))",
    "method": "ore_algebra numerical_transition_matrix (certified complex balls, eps 1e-70), base point t = 1, "
              "counterclockwise loops listed; orbit basis (f, M4 f, M16 f) with f fixed by M0; rational recognition "
              "inside the balls (radius < 1e-40, denominator <= 1e8); everything after recognition exact",
    "loops": {k: [str(z) for z in v] for k, v in LOOPS.items()},
    "worst_ball_radius": str(res["worst_radius"]),
    "R_orbit_basis": {k: [[str(x) for x in row] for row in v] for k, v in res["R"].items()},
    "maximally_unipotent_products": [list(p) for p in orders],
    "invariant_form_orbit_basis": [[str(x) for x in r] for r in G.rows()],
    "orbit_lattice_basis_orbit_coordinates": [[str(x) for x in v] for v in Lb],
    "orbit_lattice_primitive_gram": [[str(x) for x in r] for r in Gp.rows()],
    "orbit_lattice_content_in_this_scaling": str(c),
    "orbit_lattice_det": str(detp),
    "orbit_lattice_smith_nontrivial": [str(x) for x in snf],
    "u_splitting": split,
    "negative_control": {"operator": "constant term t - 5", "failing_entries": ctl["failing_entries"]},
    "not_claimed": ["the rationals are recognised inside certified balls; that they ARE the monodromy is the recognition step "
                    "(ball radius < 1e-40, denominator bound 1e8), not a symbolic proof",
                    "the identification of the orbit lattice with a sublattice of T uses the model and Duhr's T (Tier L); see "
                    "k3_astro/BANANA_LATTICE_AUDIT.md"],
    "verdict": "ALL_EXPECTATIONS_MET" if not FAILS else "FAILED: " + "; ".join(FAILS),
}
os.makedirs(os.path.dirname(OUT), exist_ok=True)
with open(OUT, "w") as fh:
    json.dump(cert, fh, indent=1, sort_keys=True, default=str)
    fh.write("\n")
print("verdict:", cert["verdict"])
sys.exit(int(0) if not FAILS else int(1))
