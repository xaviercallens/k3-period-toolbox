# k3_astro/independent/apery_monodromy.sage — target no. 2 of the literature review (Apéry–Fermi), 2026-12-09.
#
# Operator (K3 no. 2 of the pivot): the Apéry operator, KNSP arXiv:2401.07899 eq. (14) = Vanhove arXiv:2612.06116 eq. (68),
#   θ³ − z(2θ+1)(17θ²+17θ+5) + z²(θ+1)³,  θ = z d/dz;  singular points 0, 17 ∓ 12√2, ∞.
# Prediction to TEST, fixed before the run from the literature review (report "Surfaces K3 en physique revue"):
#   transcendental lattice U ⊕ ⟨12⟩ (Peters 1986 Cor. 7.1.3; Peters–Stienstra Cor. 1), group Γ0(6)+6 (Chan–Verrill p. 406).
#   In the binary-form model, Γ0(6)+6 (a Fricke group) gives orbit-lattice index 1, i.e. the orbit lattice IS U ⊕ ⟨12⟩.
# Method: as banana_second_path.sage — certified ball transition matrices (ore_algebra), base point z = 1/100, orbit basis
# (f, M₋ f, M₊ f), rationals recognised inside balls, everything after recognition exact.
# Negative control: 17θ² → 18θ² in the z¹ factor must make recognition fail.
# Output: k3_astro/certificates/K3_ASTRO_APERY_MONODROMY.json. Exit 0 iff every expectation held.
# Generated-by: Claude Opus 5.5 | Verified-by: assertions in this file | Reviewed-by: T0 N

import json, os, sys, itertools
from ore_algebra import DifferentialOperators

HERE = os.path.dirname(os.path.abspath(sys.argv[0])) if sys.argv[0] else "."
OUT = os.path.join(HERE, "..", "certificates", "K3_ASTRO_APERY_MONODROMY.json")
FAILS = []
def expect(cond, label):
    print(("ok    " if cond else "FAIL  ") + label)
    if not cond:
        FAILS.append(label)

Dops, z, Dz = DifferentialOperators(QQ, 'z')
th = z*Dz
K.<i> = QuadraticField(-1)
EPS = RBF(10)^(-70)

def op(a17):
    return th^3 - z*(2*th+1)*(a17*th^2+17*th+5) + z^2*(th+1)^3

b = QQ(1)/100
LOOPS = {   # counterclockwise loops based at z = 1/100; z- ~ 0.0294, z+ ~ 33.97
    "0":  [b, b*i, -b, -b*i, b],
    "zm": [b, QQ(1)/40, QQ(3)/100 - i/200, QQ(17)/500, QQ(3)/100 + i/200, QQ(1)/40, b],
    "zp": [b, b + i/10, 32 + i/10, 32, 34 - 2*i, 36, 34 + 2*i, 32, 32 + i/10, b + i/10, b],
}

def recognise(x, maxden=10^8):
    re_, im_ = x.real(), x.imag()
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
    col = max(range(3), key=lambda c: max(abs(N2[r, c].mid()) for r in range(3)))
    f = N2.column(col)
    BB = matrix(CBFp, [f, Mb["zm"]*f, Mb["zp"]*f]).transpose()
    ok = abs(BB.det().mid()) > 1e-20
    BBinv = BB.inverse()
    R, worst, failing = {}, RR(0), 0
    for k in M:
        X = BBinv*Mb[k]*BB
        rows = []
        for r in range(3):
            row = []
            for c in range(3):
                q, rad = recognise(X[r, c]); worst = max(worst, RR(rad))
                if q is None: failing += 1
                row.append(q)
            rows.append(row)
        R[k] = rows
    return {"ok": ok, "failing": failing, "worst": worst, "R": R}

print("== Apéry operator, certified transition matrices, base point z = 1/100")
res = analyse(op(17))
expect(res["ok"], "orbit basis non-degenerate")
expect(res["failing"] == 0, f"all 27 entries recognised as rationals inside their balls (worst radius {res['worst']:.2e})")
R = {k: matrix(QQ, v) for k, v in res["R"].items()}
I3 = identity_matrix(QQ, 3)
expect(R["zm"]^2 == I3 and R["zp"]^2 == I3 and R["zm"].det() == -1 and R["zp"].det() == -1, "the two finite loops are reflections")
N0 = R["0"] - I3
expect(N0^3 == 0 and N0^2 != 0, "loop around 0: maximally unipotent")
mum = [p for p in itertools.permutations(["0", "zm", "zp"]) if (lambda P: (P-I3)^3 == 0 and (P-I3)^2 != 0)(R[p[2]]*R[p[1]]*R[p[0]])]
expect(len(mum) > 0, f"a product of the three loops is maximally unipotent (MUM at infinity): {mum}")
vars_ = PolynomialRing(QQ, 9, 'x').gens(); X = matrix(PolynomialRing(QQ, 9, 'x'), 3, 3, vars_)
eqs = []
for k in R:
    E = R[k].transpose()*X*R[k] - X
    eqs += [E[a, c] for a in range(3) for c in range(3)]
A = matrix(QQ, [[e.monomial_coefficient(v) for v in vars_] for e in eqs])
kb = A.right_kernel().basis()
expect(len(kb) == 1, "invariant bilinear forms: a line")
G = matrix(QQ, 3, 3, list(kb[0]))
def sig(Gm):
    r = Gm.charpoly().roots(AA); return (sum(m for x, m in r if x > 0), sum(m for x, m in r if x < 0))
if sig(G)[0] != 2: G = -G
expect(G == G.transpose() and sig(G) == (2, 1), "symmetric, signature (2,1)")
def zspan(vecs):
    d = lcm([x.denominator() for v in vecs for x in v])
    H = matrix(ZZ, [[ZZ(x*d) for x in v] for v in vecs]).echelon_form()
    return [vector(QQ, r)/d for r in H.rows() if r != 0]
f = vector(QQ, [1, 0, 0])
gens = list(R.values()) + [g.inverse() for g in R.values()]
L = [f]
for _ in range(60):
    new = zspan(L + [g*v for g in gens for v in L])
    if new == L: break
    L = new
B = matrix(QQ, L).transpose()
expect(all(all(x in ZZ for x in (B.inverse()*g*B).list()) for g in gens), "orbit lattice closed under the generators")
Gr = B.transpose()*G*B
den = lcm([x.denominator() for x in Gr.list()]); Gi = (Gr*den).change_ring(ZZ); c = gcd(Gi.list()); Gp = (Gi/c).change_ring(ZZ)
expect(all(Gp[a, a] % 2 == 0 for a in range(3)), "primitive Gram of the orbit lattice is even")
print(f"      primitive Gram {Gp.rows()}, det {Gp.det()}, Smith {[d for d in Gp.elementary_divisors() if d not in (0,1)]}")
print("== negative control: 17θ² → 18θ²")
ctl = analyse(op(18))
expect(ctl["failing"] > 0, f"recognition fails on the perturbed operator ({ctl['failing']} of 27 entries)")
cert = {"certificate": "K3_ASTRO_APERY_MONODROMY", "script": "k3_astro/independent/apery_monodromy.sage",
        "operator": "θ³ − z(2θ+1)(17θ²+17θ+5) + z²(θ+1)³ (KNSP (14) = Vanhove (68))",
        "prediction_fixed_before_run": "T = U+<12> (Peters; Peters–Stienstra), group Γ0(6)+6 (Chan–Verrill) => orbit lattice index 1",
        "loops": {k: [str(p) for p in v] for k, v in LOOPS.items()}, "worst_ball_radius": str(res["worst"]),
        "R_orbit_basis": {k: [[str(x) for x in row] for row in v] for k, v in res["R"].items()},
        "maximally_unipotent_products": [list(p) for p in mum],
        "invariant_form_orbit_basis": [[str(x) for x in r] for r in G.rows()],
        "orbit_lattice_basis": [[str(x) for x in v] for v in L], "orbit_lattice_primitive_gram": [[str(x) for x in r] for r in Gp.rows()],
        "orbit_lattice_det": str(Gp.det()), "negative_control_failing_entries": str(ctl["failing"]),
        "verdict": "ALL_EXPECTATIONS_MET" if not FAILS else "FAILED: " + "; ".join(FAILS)}
with open(OUT, "w") as fh:
    json.dump(cert, fh, indent=1, sort_keys=True, default=str); fh.write("\n")
print("verdict:", cert["verdict"])
sys.exit(int(0) if not FAILS else int(1))
