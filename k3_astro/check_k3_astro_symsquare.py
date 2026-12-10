#!/usr/bin/env python3
"""
check_k3_astro_symsquare.py — K3-Astro pivot, step 2 (December 2026).

What this script does, in exact arithmetic (SymPy, rationals only, no float anywhere):

  A. Almkvist-van Straten criterion (arXiv:2103.08651, pp. 4-5; the same differential polynomial
     as scripts/check_C3_symsquare.py, which this file does not modify). For a monic order-3
     operator D^3 + a2 D^2 + a1 D + a0:
        W = (1/3) a2'' + (2/3) a2 a2' + (4/27) a2^3 + 2 a0 - (2/3) a1 a2 - a1'.
     W == 0 identically  <=>  the operator is the symmetric square of an order-2 operator.
  B. The order-2 partner. For monic operators it is FORCED: p = a2/3, q = (a1 - 2p^2 - p')/4
     (the Agora/SymSquare.lean formula Sym^2(D^2+pD+q) = D^3 + 3p D^2 + (2p^2+p'+4q) D + (4pq+2q')
     read backwards), and W == 0 is exactly the remaining equation a0 = 4pq + 2q'. So
     L3 = P * Sym^2(L2) with P the leading coefficient of L3. The partner is compared with the
     order-2 operator printed in the literature, when one is printed.
  C. Consistency of two transcriptions of the same operator (K3 no. 1 printed in z by KNSP and in x
     by Vanhove).
  D. Membership in the Stream 1 template (Gorodetsky eq. 1.7, the operator family of
     Agora/Sequences/PartnerOperators.lean at 3cddac4):
        theta^3 - z(2theta+1)(a theta^2 + a theta + b) + z^2 (c (theta+1)^3 + d (theta+1)),
     after an explicit gauge y = z^g F and an explicit change of variable. The parameters are
     SOLVED for, not typed in.
  E. Riemann schemes (singular points and local exponents), exact, for the three operators and for
     the Stream 1 candidates s7, s10, s18. Exponents are reported; no Kodaira type is read from them
     (K3-DarkMatter ledger item 3 applies to every operator in this file).

Operators, transcribed from rendered page images (not from pdftotext output); sources and pages in
papers/foundations/k3_astro_pf_extracts.md:
  K3 no. 1 (4PM; reappears at 5PM 1SF diagrams 4,5,6 and 2SF diagrams 38,39):
      KNSP arXiv:2401.07899 eq. (8), p. 4, in z = x^2;  Vanhove arXiv:2612.06116 eq. (54), p. 34, in x.
  K3 no. 2 (5PM 2SF, diagram 40, even parity):
      Apery operator, KNSP eq. (14), p. 5  =  Vanhove eq. (68), p. 38, in z = x^2.
  K3 U+<12> (three-loop equal-mass banana; lattice from Duhr arXiv:2502.15325 eq. (5.7), p. 32):
      Bloch-Kerr-Vanhove arXiv:1406.2664 eq. (2.2.2), p. 9, in t. Duhr prints no operator.

Controls:
  positive: Sym^2(D^2+1) = D^3+4D and Sym^2(D^2+D) = D^3+3D^2+2D (the Agora/SymSquare.lean goldens),
            and the Stream 1 template with symbolic (a,b,c,d) (W == 0 identically; E-004).
  negative: D^3 + 1 (W = 2); the Apery operator plus z*theta (W != 0); the banana operator with the
            constant term t-4 mistyped as t-5 (W != 0) — a transcription slip would be caught;
            the template fit refuses the mistyped banana operator.

Exit 0 iff every expectation below holds. Writes k3_astro/certificates/K3_ASTRO_SYMSQUARE.json
unless --no-write. Deterministic: no timestamp, sorted keys.

Tier: exact symbolic computation by one system, producer = verifier. Not a Lean kernel proof.
The symmetric-square relation is a statement about differential operators; it carries no physical
content (K3-DarkMatter VISION §1.3), and because W == 0 holds on the whole template it selects nothing.

Generated-by: Claude Opus 5.5 | Verified-by: sympy exact (controls in this file) | Reviewed-by: T0 N
"""
import hashlib
import json
import os
import sys

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.join(HERE, "certificates", "K3_ASTRO_SYMSQUARE.json")

T = sp.Symbol("T")          # stands for theta = v d/dv in theta-polynomials
z, x, t, w = sp.symbols("z x t w")
a_, b_, c_, d_ = sp.symbols("a b c d")
R = sp.Rational

FAILS = []


def expect(cond, label):
    print(("ok    " if cond else "FAIL  ") + label)
    if not cond:
        FAILS.append(label)
    return cond


# ───────────────────────── operator representations ─────────────────────────
# A theta-form operator is a dict {j: P_j(T)} meaning  sum_j v^j P_j(theta)  (v^j to the LEFT).
# A D-form operator is a list [c0, c1, c2, c3] meaning c3 D^3 + c2 D^2 + c1 D + c0, D = d/dv.

def th_to_D(op, v):
    """theta-form -> D-form, using v^k D^k = theta(theta-1)...(theta-k+1)."""
    out = [sp.Integer(0)] * 4
    for j, P in op.items():
        P = sp.Poly(sp.expand(P), T)
        # rewrite P(theta) in the basis theta^(k falling) = v^k D^k
        rest = P
        for k in range(P.degree(), -1, -1):
            fall = sp.Poly(sp.prod([T - i for i in range(k)]) if k else 1, T)
            ck = rest.coeff_monomial(T ** k) if rest.degree() >= k else 0
            rest = rest - fall * ck
            out[k] += sp.expand(ck * v ** (j + k))
        assert rest.is_zero
    return [sp.expand(e) for e in out]


def monic(Dop):
    return [sp.cancel(Dop[k] / Dop[3]) for k in range(3)]  # a0, a1, a2


def W_of(Dop, v):
    a0, a1, a2 = monic(Dop)
    W = (R(1, 3) * sp.diff(a2, v, 2) + R(2, 3) * a2 * sp.diff(a2, v) + R(4, 27) * a2 ** 3
         + 2 * a0 - R(2, 3) * a1 * a2 - sp.diff(a1, v))
    return sp.cancel(W)


def forced_partner(Dop, v):
    a0, a1, a2 = monic(Dop)
    p = sp.cancel(a2 / 3)
    q = sp.cancel((a1 - 2 * p ** 2 - sp.diff(p, v)) / 4)
    return p, q


def sym2(p, q, v):
    return [sp.cancel(4 * q * p + 2 * sp.diff(q, v)), sp.cancel(2 * p ** 2 + sp.diff(p, v) + 4 * q),
            sp.cancel(3 * p), sp.Integer(1)]


def order2_monic(op, v):
    """theta-form order-2 operator -> monic (p, q)."""
    D = [sp.Integer(0)] * 3
    for j, P in op.items():
        P = sp.Poly(sp.expand(P), T)
        c2 = P.coeff_monomial(T ** 2); c1 = P.coeff_monomial(T); c0 = P.coeff_monomial(1)
        # theta^2 = v^2 D^2 + v D ; theta = v D
        D[2] += c2 * v ** (j + 2); D[1] += (c2 + c1) * v ** (j + 1); D[0] += c0 * v ** j
    return sp.cancel(D[1] / D[2]), sp.cancel(D[0] / D[2])


def gauge_relation(p_from, q_from, p_to, q_to, v):
    """Is (p_to, q_to) the operator of g*y for y a solution of (p_from, q_from)?  Returns g'/g or None.
    For u = g y:  p_to = p_from - 2r,  q_to = q_from - p_from r - r' + r^2,  r = g'/g."""
    r = sp.cancel((p_from - p_to) / 2)
    ok = sp.cancel(q_from - p_from * r - sp.diff(r, v) + r ** 2 - q_to) == 0
    return r if ok else None


def shift(P, s):
    return sp.expand(sp.sympify(P).subs(T, T + s))


def gauge_right(op, g):
    """op o v^g :  sum v^j P_j(theta) v^g = sum v^(j+g) P_j(theta+g).  Then divide by v^g on the left
    (allowed: the solutions F of the result are y / v^g)."""
    return {j: shift(P, g) for j, P in op.items()}


def scale_var(op, mu):
    """v = mu * u (theta unchanged): v^j -> mu^j u^j."""
    return {j: sp.expand(mu ** j * P) for j, P in op.items()}


def invert_var(op):
    """v = 1/u: theta_v = -theta_u, v^j = u^(-j); returned as {-j: P(-T)} (caller re-normalises)."""
    return {-j: sp.expand(sp.sympify(P).subs(T, -T)) for j, P in op.items()}


def left_mul_power(op, k):
    return {j + k: P for j, P in op.items()}


def D_to_th(Dop, v):
    """D-form with polynomial coefficients -> theta-form, multiplying on the left by v^m so that
    every v^k D^k is available; returns (op, m)."""
    m = 0
    for k in range(4):
        e = sp.Poly(sp.expand(Dop[k]), v)
        low = min((mon[0] for mon in e.monoms()), default=k)
        m = max(m, k - low)
    op = {}
    for k in range(4):
        fall = sp.prod([T - i for i in range(k)]) if k else sp.Integer(1)
        e = sp.Poly(sp.expand(Dop[k] * v ** m), v)
        for (deg,), coef in e.terms():
            op[deg - k] = sp.expand(op.get(deg - k, 0) + coef * fall)
    return {j: P for j, P in op.items() if sp.expand(P) != 0}, m


def normalise(op):
    lo = min(op)
    op = {j - lo: P for j, P in op.items()}
    lead = sp.Poly(op[0], T).LC()
    return {j: sp.expand(P / lead) for j, P in op.items()}


def template(a, b, c, d):
    return {0: T ** 3, 1: -(2 * T + 1) * (a * T ** 2 + a * T + b),
            2: c * (T + 1) ** 3 + d * (T + 1)}


def fit_template(op):
    """Solve op == template(a,b,c,d) coefficientwise. Returns dict or None."""
    op = normalise(op)
    if set(op) - {0, 1, 2}:
        return None
    tpl = template(a_, b_, c_, d_)
    eqs = []
    for j in (0, 1, 2):
        diff = sp.Poly(sp.expand(op.get(j, 0) - tpl[j]), T)
        eqs += diff.coeffs()
    sol = sp.solve(eqs, [a_, b_, c_, d_], dict=True)
    return sol[0] if len(sol) == 1 and len(sol[0]) == 4 else None


def partner_theta(a, b, c, d):
    """partnerP2/P1/P0 of Agora/Sequences/PartnerOperators.lean, as an order-2 theta-form operator
    P2 theta^2 + P1 theta + P0 (coefficients to the left)."""
    P2 = 1 - 2 * a * z + c * z ** 2
    P1 = -a * z + c * z ** 2
    P0 = -R(1, 2) * b * z + R(1, 4) * (c + d) * z ** 2
    op = {}
    for coef, k in ((P2, 2), (P1, 1), (P0, 0)):
        for (deg,), cf in sp.Poly(sp.expand(coef), z).terms():
            op[deg] = sp.expand(op.get(deg, 0) + cf * T ** k)
    return op


def riemann_scheme(Dop, v):
    """Finite singular points (poles of the MONIC coefficients — reading the leading coefficient
    instead misses every point of an operator given already monic), plus infinity, with exponents.
    Points whose exponents are 0, 1, 2 are not reported."""
    a0, a1, a2 = monic(Dop)
    den = sp.lcm([sp.denom(sp.together(e)) for e in (a0, a1, a2)])
    pts = sorted(set(sp.roots(sp.Poly(den, v), v).keys()) | {sp.Integer(0)},
                 key=lambda r: (sp.re(r), sp.im(r)))
    s = sp.Symbol("s")
    out = {}
    for pt in pts:
        # indicial polynomial at pt: s(s-1)(s-2) + A2 s(s-1) + A1 s + A0 with
        # A2 = lim (v-pt) a2, A1 = lim (v-pt)^2 a1, A0 = lim (v-pt)^3 a0
        u = v - pt
        A2 = sp.limit(sp.cancel(u * a2), v, pt)
        A1 = sp.limit(sp.cancel(u ** 2 * a1), v, pt)
        A0 = sp.limit(sp.cancel(u ** 3 * a0), v, pt)
        if any(e in (sp.oo, -sp.oo, sp.zoo) for e in (A2, A1, A0)):
            out[str(pt)] = "irregular"
            continue
        ind = sp.expand(s * (s - 1) * (s - 2) + A2 * s * (s - 1) + A1 * s + A0)
        ex = sp.roots(sp.Poly(ind, s))
        exps = sorted([str(k) for k, m in ex.items() for _ in range(m)])
        if exps == ["0", "1", "2"]:
            continue  # ordinary point (0 is listed only when singular)
        out[str(pt)] = exps
    # infinity: v = 1/u
    u = sp.Symbol("u")
    sub = {v: 1 / u}
    # for y(v) = Y(u), d/dv = -u^2 d/du; indicial at u=0 via y = u^s => v^(-s)
    ind_inf = sp.expand(sum(sp.limit(sp.cancel((Dop[k] / Dop[3]).subs(sub) * u ** (k - 3)), u, 0)
                            * sp.ff(-s, k) for k in range(4)))
    ex = sp.roots(sp.Poly(ind_inf, s))
    out["oo"] = sorted([str(k) for k, m in ex.items() for _ in range(m)])
    return out


def sha(obj):
    return hashlib.sha256(json.dumps(obj, sort_keys=True).encode()).hexdigest()


# ───────────────────────── transcriptions (see the extracts file) ─────────────────────────
KNSP8 = {0: (2 * T - 1) ** 3, 1: -4 * T * (4 * T ** 2 + 1), 2: (2 * T + 1) ** 3}           # in z
APERY_KNSP14 = {0: T ** 3, 1: -(2 * T + 1) * (17 * T ** 2 + 17 * T + 5), 2: (T + 1) ** 3}  # in z
APERY_V68 = {0: T ** 3, 1: -(2 * T + 1) * (17 * T ** 2 + 17 * T + 5), 2: (T + 1) ** 3}     # in z
V69 = {0: T ** 2, 1: -R(1, 2) * (68 * T ** 2 + 34 * T + 5), 2: (T + R(1, 2)) ** 2}         # in z
LEGENDRE = {0: T ** 2, 1: -(T + R(1, 2)) ** 2}                                              # in z
V54 = [4 * (2 * x ** 2 - 1) / (x * (x ** 2 - 1) ** 2), (19 * x ** 4 - 16 * x ** 2 + 1) / (x ** 2 * (x ** 2 - 1) ** 2),
       3 * (3 * x ** 2 - 1) / (x * (x ** 2 - 1)), sp.Integer(1)]                            # in x, monic
V55 = ((3 * x ** 2 - 1) / (x * (x ** 2 - 1)), 1 / (x ** 2 - 1))                             # in x, monic
BKV = [t - 4, 7 * t ** 2 - 68 * t + 64, 6 * t * (t ** 2 - 15 * t + 32), t ** 2 * (t - 4) * (t - 16)]  # in t
BKV_TYPO = [t - 5] + BKV[1:]


def main():
    write = "--no-write" not in sys.argv
    cert = {"certificate": "K3_ASTRO_SYMSQUARE", "checker": "k3_astro/check_k3_astro_symsquare.py",
            "tier": "exact symbolic (sympy), producer = verifier; not a kernel proof",
            "criterion": "Almkvist-van Straten W == 0 (arXiv:2103.08651 pp. 4-5)"}

    print("== controls")
    expect(sym2(sp.Integer(0), sp.Integer(1), z) == [0, 4, 0, 1], "golden Sym^2(D^2+1) = D^3+4D")
    expect(sym2(sp.Integer(1), sp.Integer(0), z) == [0, 2, 3, 1], "golden Sym^2(D^2+D) = D^3+3D^2+2D")
    Wtpl = W_of(th_to_D(template(a_, b_, c_, d_), z), z)
    expect(Wtpl == 0, "positive: Stream 1 template, symbolic (a,b,c,d): W == 0 identically (E-004)")
    Wneg = W_of([sp.Integer(1), 0, 0, sp.Integer(1)], z)
    expect(Wneg == 2, "negative: D^3 + 1 has W = 2 (not a symmetric square)")
    pert = dict(APERY_KNSP14); pert[1] = sp.expand(pert[1] + T)
    Wpert = W_of(th_to_D(pert, z), z)
    expect(Wpert != 0, "negative: Apery operator + z*theta has W != 0")
    Wtypo = W_of(BKV_TYPO, t)
    expect(Wtypo != 0, "negative: banana operator with t-4 mistyped as t-5 has W != 0")
    cert["controls"] = {"W(D^3+1)": str(Wneg), "W(Apery + z theta)": str(sp.factor(Wpert)),
                        "W(banana typo t-5)": str(sp.factor(Wtypo))}

    results = {}

    print("== K3 no. 1 (4PM)")
    D1z = th_to_D(KNSP8, z)
    expect(W_of(D1z, z) == 0, "KNSP (8): W == 0")
    p1, q1 = forced_partner(D1z, z)
    expect(sym2(p1, q1, z) == [sp.cancel(e / D1z[3]) for e in D1z][:3] + [1], "KNSP (8) = P * Sym^2(L2), P = leading coeff")
    pl, ql = order2_monic(LEGENDRE, z)
    r = gauge_relation(pl, ql, p1, q1, z)
    expect(r is not None and sp.cancel(r - R(1, 4) / z) == 0,
           "KNSP (8) partner = Legendre operator up to the gauge y -> z^(1/4) y (not equal as printed)")
    expect(W_of(V54, x) == 0, "Vanhove (54): W == 0")
    p1x, q1x = forced_partner(V54, x)
    expect(sp.cancel(p1x - V55[0]) == 0 and sp.cancel(q1x - V55[1]) == 0, "Vanhove (54) partner == Vanhove (55) exactly")
    # (54) versus the pull-back of KNSP (8) to x (z = x^2, theta_z = theta_x / 2)
    pull = {2 * j: sp.expand(P.subs(T, T / 2)) for j, P in KNSP8.items()}
    pull_g = gauge_right(pull, 1)                      # KNSP-solution = x * (54)-solution
    D_pull = th_to_D(pull_g, x)
    same = all(sp.cancel(D_pull[k] / D_pull[3] - V54[k]) == 0 for k in range(3))
    expect(same, "Vanhove (54) = pull-back of KNSP (8) by z = x^2, with solutions y_KNSP = x * y_(54)")
    op1 = scale_var(gauge_right(KNSP8, R(1, 2)), 2)   # y = z^(1/2) F, z = 2w
    fit1 = fit_template(op1)
    expect(fit1 == {a_: 2, b_: 1, c_: 4, d_: 0},
           "KNSP (8), gauge y = z^(1/2) F and z = 2w: Stream 1 template with (a,b,c,d) = (2,1,4,0)")
    results["K3_no1_4PM"] = {
        "sources": ["KNSP arXiv:2401.07899 eq. (8) p. 4 (z = x^2)", "Vanhove arXiv:2612.06116 eq. (54) p. 34 (x)"],
        "W": "0", "partner_monic_z": [str(sp.factor(p1)), str(sp.factor(q1))],
        "partner_vs_printed": "equal to Vanhove (55) in x; equal to the Legendre operator in z only after y -> z^(1/4) y",
        "transcriptions_consistent": "Vanhove (54) is the pull-back of KNSP (8) by z = x^2 with y_KNSP = x * y_(54)",
        "template_fit": {"gauge": "y = z^(1/2) F", "variable": "z = 2w", "params": [2, 1, 4, 0]},
        "riemann_scheme_z": riemann_scheme(D1z, z), "riemann_scheme_x": riemann_scheme(V54, x)}

    print("== K3 no. 2 (5PM 2SF, diagram 40)")
    expect(APERY_KNSP14 == APERY_V68, "Apery: KNSP (14) and Vanhove (68) transcribe to the same operator")
    D2 = th_to_D(APERY_KNSP14, z)
    expect(W_of(D2, z) == 0, "Apery: W == 0")
    p2, q2 = forced_partner(D2, z)
    p69, q69 = order2_monic(V69, z)
    expect(sp.cancel(p2 - p69) == 0 and sp.cancel(q2 - q69) == 0, "Apery partner == Vanhove (69) exactly")
    fit2 = fit_template(APERY_KNSP14)
    expect(fit2 == {a_: 17, b_: 5, c_: 1, d_: 0}, "Apery: Stream 1 template with (a,b,c,d) = (17,5,1,0), no gauge")
    pt = partner_theta(17, 5, 1, 0)
    ptp, ptq = order2_monic(pt, z)
    expect(sp.cancel(ptp - p69) == 0 and sp.cancel(ptq - q69) == 0,
           "PartnerOperators.lean partnerP2/P1/P0 at (17,5,1,0) reproduce Vanhove (69)")
    results["K3_no2_5PM_diagram40"] = {
        "sources": ["KNSP arXiv:2401.07899 eq. (14) p. 5", "Vanhove arXiv:2612.06116 eqs. (68), (69) p. 38"],
        "W": "0", "partner_monic_z": [str(sp.factor(p2)), str(sp.factor(q2))],
        "partner_vs_printed": "equal to Vanhove (69)",
        "template_fit": {"gauge": "none", "variable": "z", "params": [17, 5, 1, 0]},
        "riemann_scheme_z": riemann_scheme(D2, z)}

    print("== K3 U+<12> (three-loop equal-mass banana)")
    expect(W_of(BKV, t) == 0, "BKV (2.2.2): W == 0")
    p3, q3 = forced_partner(BKV, t)
    opB, m = D_to_th(BKV, t)
    op3 = gauge_right(normalise(invert_var(opB)), 1)   # t = 1/z, y = z F
    fit3 = fit_template(op3)
    expect(fit3 is not None and all(v.is_integer for v in fit3.values()),
           "BKV (2.2.2), t = 1/z and y = z F: an integer instance of the Stream 1 template")
    opT, _ = D_to_th(BKV_TYPO, t)
    expect(fit_template(gauge_right(normalise(invert_var(opT)), 1)) is None,
           "negative: the mistyped banana operator is not a template instance")
    params3 = [int(fit3[k]) for k in (a_, b_, c_, d_)] if fit3 else None
    results["K3_U+<12>_banana"] = {
        "sources": ["Bloch-Kerr-Vanhove arXiv:1406.2664 eq. (2.2.2) p. 9 (t)",
                    "lattice only: Duhr arXiv:2502.15325 eq. (5.7) p. 32 (printed page number)"],
        "W": "0", "partner_monic_t": [str(sp.factor(p3)), str(sp.factor(q3))],
        "partner_vs_printed": "no order-2 operator printed in the pinned sources, in the variable t",
        "template_fit": {"gauge": "y = z F", "variable": "t = 1/z", "params": params3},
        "riemann_scheme_t": riemann_scheme(BKV, t)}

    print("== Stream 1 template candidates, for comparison")
    s1 = {}
    for name, prm in (("s7", (13, 4, -27, 3)), ("s10", (6, 2, -64, 4)), ("s18", (14, 6, 192, -12))):
        Dn = th_to_D(template(*prm), z)
        expect(W_of(Dn, z) == 0, f"{name}: W == 0")
        s1[name] = {"params": list(prm), "riemann_scheme_z": riemann_scheme(Dn, z)}
    results["stream1_template_comparison"] = s1
    # template discriminant: leading theta^3 coefficient 1 - 2a z + c z^2 has a double root iff c = a^2
    disc = {k: (v["template_fit"]["params"][2] - v["template_fit"]["params"][0] ** 2)
            for k, v in results.items() if k != "stream1_template_comparison" and v["template_fit"]["params"]}
    disc.update({k: v["params"][2] - v["params"][0] ** 2 for k, v in s1.items()})
    cert["c_minus_a_squared"] = {
        "_what": ("c - a^2 = -(discriminant of 1 - 2a z + c z^2)/4, a property of a polynomial in the template's "
                  "variable; it changes under z -> mu z. It is NOT a lattice discriminant and no reading of it is made."),
        "values": disc}
    expect(disc["K3_no1_4PM"] == 0, "K3 no. 1 is the degenerate template case c = a^2 (double singular point)")
    # the singular points printed in Vanhove Fig. 5 for L_K3: x = 0, +-1, infinity
    rsx = results["K3_no1_4PM"]["riemann_scheme_x"]
    expect(set(rsx) == {"-1", "0", "1", "oo"}, "Vanhove (54): finite singular points 0, -1, 1 (Fig. 5 prints 0, +-1, oo)")

    cert["results"] = results
    cert["not_claimed"] = [
        "no physical statement; W == 0 holds on the whole template, so it selects nothing",
        "no monodromy group is computed; the groups quoted in docs/PIVOT_K3_ASTRO_2026-12.md are Tier L",
        "no Kodaira type is read from any exponent",
        "the gauges and changes of variable of part D are checked here, not in Lean",
        "the transcriptions are checked against each other where two sources print the same operator; the banana operator has one source"]
    cert["verdict"] = "ALL_EXPECTATIONS_MET" if not FAILS else "FAILED: " + "; ".join(FAILS)
    cert["content_sha256"] = sha({k: v for k, v in cert.items() if k != "content_sha256"})
    print("verdict:", cert["verdict"])
    if write:
        os.makedirs(os.path.dirname(CERT), exist_ok=True)
        with open(CERT, "w") as fh:
            json.dump(cert, fh, indent=2, sort_keys=True, ensure_ascii=False)
            fh.write("\n")
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
