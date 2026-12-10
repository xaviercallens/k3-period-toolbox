# k3_astro/independent/quartic_monodromy.sage — target no. 4 of the literature review (quartic mirror), 2026-12-10.
#
# Operator: model K_A = X4 of Klemm–Lerche–Mayr hep-th/9506112 (PDF text, operator table), credited there to Lian–Yau,
#   θ³ − 4x(4θ+3)(4θ+2)(4θ+1),  θ = x d/dx;  singular points 0 (MUM), 1/256, ∞ (exponents 1/4, 1/2, 3/4).
# Prediction to TEST, fixed and committed before the run (QUARTIC_MIRROR_AUDIT.md, commit e11cc64): group Γ0(2)+ (KLM table;
#   Smith arXiv:0705.3658 "Fricke modular group of level 2"), T = U ⊕ ⟨4⟩ (Smith, Prop. 78912isom); in the binary-form model
#   Γ0(2)+ gives orbit-lattice index 1, Γ0(2) alone index 4.
# Method: as apery_monodromy.sage — certified ball transition matrices (ore_algebra), base point x = 1/512, orbit basis
#   (f, M₁ f, M₀ M₁ f) with f spanning the image of (M₀ − 1)², rationals recognised inside balls, exact afterwards.
# Negative control: (4θ+3) → (5θ+3) (exponents at ∞ become 1/4, 1/2, 3/5: no rational monodromy) must fail recognition.
# Output: k3_astro/certificates/K3_ASTRO_QUARTIC_MONODROMY.json. Exit 0 iff every expectation held.
# Generated-by: Claude Opus 5.5 | Verified-by: assertions in this file | Reviewed-by: T0 N

import json, os, sys, itertools
from ore_algebra import DifferentialOperators

HERE = os.path.dirname(os.path.abspath(sys.argv[0])) if sys.argv[0] else "."
OUT = os.path.join(HERE, "..", "certificates", "K3_ASTRO_QUARTIC_MONODROMY.json")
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
    return th^3 - 4*x*(c3*th+3)*(4*th+2)*(4*th+1)

b = QQ(1)/512
c1, r = QQ(1)/256, QQ(1)/512
LOOPS = {   # counterclockwise loops based at x = 1/512 (between 0 and 1/256)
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

print("== quartic-mirror operator, certified transition matrices, base point x = 1/512")
res = analyse(op(4))
expect(res["ok"], "orbit basis non-degenerate")
expect(res["failing"] == 0, f"all 18 entries recognised as rationals inside their balls (worst radius {res['worst']:.2e})")
R = {k: matrix(QQ, v) for k, v in res["R"].items()}
I3 = identity_matrix(QQ, 3)
expect(R["x1"]^2 == I3 and R["x1"].det() == -1, "the loop around 1/256 is a reflection")
N0 = R["0"] - I3
expect(N0^3 == 0 and N0^2 != 0, "loop around 0: maximally unipotent")
Minf = (R["x1"]*R["0"]).inverse()
expect(Minf^4 == I3 and Minf^2 != I3, "loop around ∞ (inverse of the product): order 4")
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
print("== negative control: (4θ+3) → (5θ+3)")
ctl = analyse(op(5))
expect(ctl["failing"] > 0, f"recognition fails on the perturbed operator ({ctl['failing']} of 18 entries)")
cert = {"certificate": "K3_ASTRO_QUARTIC_MONODROMY", "script": "k3_astro/independent/quartic_monodromy.sage",
        "operator": "θ³ − 4x(4θ+3)(4θ+2)(4θ+1) (Klemm–Lerche–Mayr hep-th/9506112, model K_A = X4)",
        "prediction_fixed_before_run": "group Γ0(2)+ (KLM; Smith), T = U+<4> (Smith) => orbit lattice index 1 (commit e11cc64)",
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
