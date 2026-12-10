# k3_astro/independent/f32_half_monodromy.sage — target no. 5 of the literature review (₃F₂(½,½,½) family), 2026-12-10.
#
# Operator: model K_C = X_{2,2,2} of Klemm–Lerche–Mayr hep-th/9506112 (cached PDF text l. 185), θ³ − 8x(2θ+1)³, θ = x d/dx;
#   singular points 0 (MUM), 1/64, ∞ (exponents 1/2, 1/2, 1/2); holomorphic solution Σ C(2n,n)³ xⁿ (checked below).
# Prediction to TEST, fixed and committed before the run (F32_HALF_AUDIT.md, commit d75c2b8): group Γ0(4)+ (KLM table; DHNT15
#   arXiv:1312.6434 Monodromy.tex l. 1182/1186), T = H ⊕ ⟨8⟩ (DHNT15: M4-polarised, l. 1166, 113, 790); in the binary-form model
#   T_4 = U ⊕ ⟨8⟩, Γ0(4)+ gives orbit-lattice index 1 (Γ0(4) alone: index 8); primitive determinant −8.
# Method: as quartic_monodromy.sage — certified ball transition matrices (ore_algebra), base point x = 1/128, orbit basis
#   (f, M₁ f, M₀ M₁ f) with f spanning the image of (M₀ − 1)², rationals recognised inside balls, exact afterwards.
# Negative control: one factor (2θ+1) → (3θ+1) (exponents at ∞ become 1/2, 1/2, 1/3) must fail recognition.
# Output: k3_astro/certificates/K3_ASTRO_F32_HALF_MONODROMY.json. Exit 0 iff every expectation held.
# Generated-by: Claude Opus 5.5 | Verified-by: assertions in this file | Reviewed-by: T0 N

import json, os, sys, itertools
from ore_algebra import DifferentialOperators

HERE = os.path.dirname(os.path.abspath(sys.argv[0])) if sys.argv[0] else "."
OUT = os.path.join(HERE, "..", "certificates", "K3_ASTRO_F32_HALF_MONODROMY.json")
FAILS = []
def expect(cond, label):
    print(("ok    " if cond else "FAIL  ") + label)
    if not cond:
        FAILS.append(label)

Dops, x, Dx = DifferentialOperators(QQ, 'x')
th = x*Dx
K.<i> = QuadraticField(-1)
EPS = RBF(10)^(-70)

def op(c3):
    return th^3 - 8*x*(2*th+1)^2*(c3*th+1)

b = QQ(1)/128
c1, r = QQ(1)/64, QQ(1)/128
LOOPS = {   # counterclockwise loops based at x = 1/128 (between 0 and 1/64)
    "0":  [b, b*i, -b, -b*i, b],
    "x1": [b, c1 - r*i, c1 + r, c1 + r*i, b],
}

def recognise(z, maxden=10^8):
    re_, im_ = z.real(), z.imag()
    rad = max(re_.rad(), im_.rad())
    if not im_.contains_zero():
        return None, rad
    q = RealField(300)(re_.mid()).nearby_rational(max_error=RealField(300)(10)^(-40))
    if q.denominator() > maxden or not re_.contains_exact(q) or rad > RR(10)^(-40):
        return None, rad
    return q, rad

def analyse(L):
    M = {k: L.numerical_transition_matrix(p, EPS) for k, p in LOOPS.items()}
    CBFp = ComplexBallField(400)
    Mb = {k: matrix(CBFp, m) for k, m in M.items()}
    N = Mb["0"] - 1
    N2 = N*N
    col = max(range(3), key=lambda c: max(abs(N2[rr, c].mid()) for rr in range(3)))
    f = N2.column(col)
    BB = matrix(CBFp, [f, Mb["x1"]*f, Mb["0"]*Mb["x1"]*f]).transpose()
    ok = abs(BB.det().mid()) > 1e-20
    BBinv = BB.inverse()
    R, worst, failing = {}, RR(0), 0
    for k in M:
        X = BBinv*Mb[k]*BB
        rows = []
        for a in range(3):
            row = []
            for c in range(3):
                q, rad = recognise(X[a, c]); worst = max(worst, RR(rad))
                if q is None: failing += 1
                row.append(q)
            rows.append(row)
        R[k] = rows
    return {"ok": ok, "failing": failing, "worst": worst, "R": R}

print("== holomorphic solution: Σ C(2n,n)³ xⁿ is annihilated (exact, to order 60)")
Rx.<xx> = PowerSeriesRing(QQ, default_prec=61)
yser = sum(binomial(2*n, n)^3 * xx^n for n in range(61)).add_bigoh(61)
def th_s(g): return xx*g.derivative()
def apply_op(g):
    t1 = th_s(g); t2 = th_s(t1); t3 = th_s(t2)
    h = 8*t3 + 12*t2 + 6*t1 + g          # (2θ+1)³ g
    return t3 - 8*xx*h
expect(apply_op(yser).truncate(60) == 0, "θ³ − 8x(2θ+1)³ annihilates Σ C(2n,n)³ xⁿ to order 60, PASS(60)")
print("== ₃F₂(½,½,½) operator, certified transition matrices, base point x = 1/128")
res = analyse(op(2))
expect(res["ok"], "orbit basis non-degenerate")
expect(res["failing"] == 0, f"all 18 entries recognised as rationals inside their balls (worst radius {res['worst']:.2e})")
R = {k: matrix(QQ, v) for k, v in res["R"].items()}
I3 = identity_matrix(QQ, 3)
expect(R["x1"]^2 == I3 and R["x1"].det() == -1, "the loop around 1/64 is a reflection")
N0 = R["0"] - I3
expect(N0^3 == 0 and N0^2 != 0, "loop around 0: maximally unipotent")
Minf = (R["x1"]*R["0"]).inverse()
Ninf = Minf + I3
expect(Ninf^3 == 0 and Ninf != 0, "loop around ∞ (inverse of the product): −(unipotent), (M∞ + 1)³ = 0, M∞ ≠ −1 (exponents ½,½,½)")
print(f"      (M∞ + 1)² = 0 ? {Ninf^2 == 0}")
vars_ = PolynomialRing(QQ, 9, 'y').gens(); X = matrix(PolynomialRing(QQ, 9, 'y'), 3, 3, vars_)
eqs = []
for k in R:
    E = R[k].transpose()*X*R[k] - X
    eqs += [E[a, c] for a in range(3) for c in range(3)]
A = matrix(QQ, [[e.monomial_coefficient(v) for v in vars_] for e in eqs])
kb = A.right_kernel().basis()
expect(len(kb) == 1, "invariant bilinear forms: a line")
G = matrix(QQ, 3, 3, list(kb[0]))
def sig(Gm):
    rts = Gm.charpoly().roots(AA); return (sum(m for t, m in rts if t > 0), sum(m for t, m in rts if t < 0))
if sig(G)[0] != 2: G = -G
expect(G == G.transpose() and sig(G) == (2, 1), "symmetric, signature (2,1)")
def zspan(vecs):
    d = lcm([t.denominator() for v in vecs for t in v])
    H = matrix(ZZ, [[ZZ(t*d) for t in v] for v in vecs]).echelon_form()
    return [vector(QQ, rw)/d for rw in H.rows() if rw != 0]
f = vector(QQ, [1, 0, 0])
gens = list(R.values()) + [g.inverse() for g in R.values()]
L = [f]
for _ in range(60):
    new = zspan(L + [g*v for g in gens for v in L])
    if new == L: break
    L = new
B = matrix(QQ, L).transpose()
expect(all(all(t in ZZ for t in (B.inverse()*g*B).list()) for g in gens), "orbit lattice closed under the generators")
Gr = B.transpose()*G*B
den = lcm([t.denominator() for t in Gr.list()]); Gi = (Gr*den).change_ring(ZZ); c = gcd(Gi.list()); Gp = (Gi/c).change_ring(ZZ)
expect(all(Gp[a, a] % 2 == 0 for a in range(3)), "primitive Gram of the orbit lattice is even")
print(f"      primitive Gram {Gp.rows()}, det {Gp.det()}, Smith {[d for d in Gp.elementary_divisors() if d not in (0,1)]}")
print("== negative control: one factor (2θ+1) → (3θ+1)")
ctl = analyse(op(3))
expect(ctl["failing"] > 0, f"recognition fails on the perturbed operator ({ctl['failing']} of 18 entries)")
cert = {"certificate": "K3_ASTRO_F32_HALF_MONODROMY", "script": "k3_astro/independent/f32_half_monodromy.sage",
        "operator": "θ³ − 8x(2θ+1)³ (Klemm–Lerche–Mayr hep-th/9506112, model K_C = X_{2,2,2})",
        "prediction_fixed_before_run": "group Γ0(4)+ (KLM; DHNT15), T = H+<8> (DHNT15) => orbit lattice index 1 in U+<8>, det -8 (commit d75c2b8)",
        "loops": {k: [str(p) for p in v] for k, v in LOOPS.items()}, "worst_ball_radius": str(res["worst"]),
        "R_orbit_basis": {k: [[str(t) for t in row] for row in v] for k, v in res["R"].items()},
        "invariant_form_orbit_basis": [[str(t) for t in rw] for rw in G.rows()],
        "orbit_lattice_basis": [[str(t) for t in v] for v in L], "orbit_lattice_primitive_gram": [[str(t) for t in rw] for rw in Gp.rows()],
        "orbit_lattice_det": str(Gp.det()), "negative_control_failing_entries": str(ctl["failing"]),
        "verdict": "ALL_EXPECTATIONS_MET" if not FAILS else "FAILED: " + "; ".join(FAILS)}
with open(OUT, "w") as fh:
    json.dump(cert, fh, indent=1, sort_keys=True, default=str); fh.write("\n")
print("verdict:", cert["verdict"])
sys.exit(int(0) if not FAILS else int(1))
