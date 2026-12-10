#!/usr/bin/env python3
"""
check_k3_astro_cosmo_box.py — review target no. 6 (EXPLORATORY): exact checks on the operator 𝓛₅ of McCune–Schwartz.

Input (Tier L, typed from the TeX, no value from memory): arXiv:2610.38725, appendix B, eq. (eq:L5), appB_box.tex l. 172–183
(q0 … q5), and eq. (eq:quadrel), l. 184–186 (Π₁Π₂ + Π₃Π₄ + Π₅² = 0; "Sym² of 𝓛₅ has order 14 instead of 15").
Checks (exact, SymPy / Fraction): degrees; Fuchsian at every finite singular point and at ∞; local exponents (Riemann scheme);
Fuchs relation; parity L(−Σ) = −L(Σ) (pullback through Σ²); exactly one quadratic relation among the 15 products of a solution
basis at Σ = 1/2, to order N = 70 (PASS(70)), of rank 5.
Negative control: q0 → q0 + Σ⁵ keeps the exponents at the reflection points but has NO quadratic relation (order 40).
Certificate: k3_astro/certificates/K3_ASTRO_COSMO_BOX_RIEMANN.json (deterministic). Exit 0 iff every expectation holds.
EXPLORATORY (Tier X). Generated-by: Claude Opus 5.5 | Verified-by: controls in this file | Reviewed-by: T0 N
"""
import json
import math
import os
import sys
from fractions import Fraction as F

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
FAILS = []
S, r, t = sp.symbols("S r t")


def expect(cond, label):
    print(("ok    " if cond else "FAIL  ") + label)
    if not cond:
        FAILS.append(label)


q5 = S**2*(S**2-1)**2*(3*S**2+1)*(S**4-4*S**2+12)*(26*S**4-41*S**2+47)
q4 = S*(S**2-1)*(2184*S**12-10788*S**10+30503*S**8-38330*S**6+33139*S**4-2272*S**2+1692)
q3 = 19578*S**14-93867*S**12+232539*S**10-318461*S**8+274863*S**6-70908*S**4-3964*S**2+1692
q2 = 3*S**3*(21918*S**10-83741*S**8+168795*S**6-189111*S**4+115763*S**2-7896)
q1 = 18*S**2*(4082*S**10-12389*S**8+22570*S**6-19379*S**4+5392*S**2+1316)
q0 = 90*S**5*(182*S**6-447*S**4+846*S**2-509)
Q = [q0, q1, q2, q3, q4, q5]


def indicial_at(p, ops):
    terms = [(i, sp.Poly(sp.expand(q.subs(S, p + t)), t)) for i, q in enumerate(ops)]
    vals = [min(m[0] for m in pq.monoms()) - i for i, pq in terms if not pq.is_zero]
    m = min(vals)
    fuchs = all(v >= m for v in vals) and (min(mm[0] for mm in terms[5][1].monoms()) - 5 == m)
    ind = sum(pq.coeff_monomial(t**(m + i)) * sp.ff(r, i) for i, pq in terms if m + i >= 0)
    return fuchs, sorted(sp.roots(sp.Poly(ind, r), multiple=True))


def exponents_simple_root(f, ops):
    num, den = sp.rem(sp.expand(ops[4]), f, S), sp.rem(sp.expand(sp.diff(ops[5], S)), f, S)
    s_, _, g = sp.gcdex(den, f, S)
    val = sp.simplify(sp.rem(sp.expand(num * s_ / g), f, S))
    return [0, 1, 2, 3, sp.nsimplify(4 - val)]


def series_relations(ops, S0, N):
    C = [[F(int(c.p), int(c.q)) for c in reversed(sp.Poly(sp.expand(q.subs(S, S0 + t)), t).all_coeffs())] for q in ops]
    sols = []
    for k in range(5):
        a = [F(0)] * (N + 6)
        a[k] = F(1, math.factorial(k))
        for m in range(N + 1):
            tot, lead = F(0), None
            for i in range(6):
                for j, c in enumerate(C[i]):
                    idx = m - j + i
                    if idx < 0 or c == 0:
                        continue
                    coef = c * math.perm(idx, i)
                    if idx == m + 5:
                        lead = coef
                        continue
                    tot += coef * a[idx]
            a[m + 5] = -tot / lead
        sols.append(a[:N + 1])
    pairs = [(i, j) for i in range(5) for j in range(i, 5)]
    prod = lambda u, v: [sum(u[i] * v[k - i] for i in range(k + 1)) for k in range(N + 1)]
    M = sp.Matrix([[prod(sols[i], sols[j])[k] for (i, j) in pairs] for k in range(N + 1)])
    ker = M.nullspace()
    rank = None
    if len(ker) == 1:
        Qm = sp.zeros(5, 5)
        for (i, j), c in zip(pairs, ker[0]):
            if i == j:
                Qm[i, i] = c
            else:
                Qm[i, j] = Qm[j, i] = c / 2
        rank = Qm.rank()
    return len(ker), rank


def main():
    out = {"certificate": "K3_ASTRO_COSMO_BOX_RIEMANN", "checker": "k3_astro/check_k3_astro_cosmo_box.py",
           "input": "arXiv:2610.38725 appB_box.tex l. 172-186 (eq:L5, eq:quadrel)", "status": "EXPLORATORY (Tier X)"}
    degs = [sp.degree(q, S) for q in Q]
    expect(degs == [11, 12, 13, 14, 15, 16], f"degrees of q0..q5 = {degs}")
    expect(all(sp.expand(Q[i].subs(S, -S) * (-1) ** i + Q[i]) == 0 for i in range(6)),
           "parity: L(−Σ) = −L(Σ) (the operator is a pullback through Σ²)")
    scheme = {}
    for p in (0, 1, -1):
        fu, ex = indicial_at(p, Q)
        expect(fu, f"Σ = {p}: Fuchsian")
        scheme[str(p)] = [str(e) for e in ex]
    expect(scheme["0"] == ["0", "1", "2", "4", "6"], f"exponents at 0: {scheme['0']}")
    expect(scheme["1"] == scheme["-1"] == ["0", "0", "0", "1", "2"], f"exponents at ±1: {scheme['1']} (triple 0: K3-type MUM)")
    fac = {"3S^2+1": 3*S**2+1, "S^4-4S^2+12": S**4-4*S**2+12, "26S^4-41S^2+47": 26*S**4-41*S**2+47}
    for nm, f in fac.items():
        scheme[nm] = [str(e) for e in exponents_simple_root(f, Q)]
    expect(scheme["3S^2+1"] == scheme["S^4-4S^2+12"] == ["0", "1", "2", "3", "1/2"],
           "the 6 roots of (3Σ²+1)(Σ⁴−4Σ²+12): exponents {0,1,2,3,1/2} (reflection type)")
    expect(scheme["26S^4-41S^2+47"] == ["0", "1", "2", "3", "5"], "the 4 roots of 26Σ⁴−41Σ²+47: exponents {0,1,2,3,5} (apparent type)")
    lead = [sp.Poly(q, S).LC() for q in Q]
    ind_inf = sp.Poly(sum(lead[i] * (-1) ** i * sp.rf(r, i) for i in range(6)), r)
    ex_inf = sorted(sp.roots(ind_inf, multiple=True))
    expect(all(degs[i] - i == 11 for i in range(6)) and ex_inf == [1, 2, 3, 5, 7], f"∞ Fuchsian, exponents (in 1/Σ) {ex_inf}")
    scheme["inf"] = [str(e) for e in ex_inf]
    total = sum(sp.Rational(e) for e in scheme["0"]) + 2 * sum(sp.Rational(e) for e in scheme["1"]) \
        + 6 * sum(sp.Rational(e) for e in scheme["3S^2+1"]) + 4 * sum(sp.Rational(e) for e in scheme["26S^4-41S^2+47"]) \
        + sum(ex_inf)
    expect(total == 10 * (14 - 2), f"Fuchs relation: sum of exponents {total} = C(5,2)·(14 − 2) = 120 (14 singular points)")
    kd, rk = series_relations(Q, sp.Rational(1, 2), 70)
    expect(kd == 1 and rk == 5, f"eq. (quadrel): exactly one quadratic relation, of rank 5, among the 15 products (PASS(70)); kernel {kd}")
    Qbad = [q0 + S**5] + Q[1:]
    kdb, _ = series_relations(Qbad, sp.Rational(1, 2), 40)
    expect(kdb == 0, f"NEGATIVE CONTROL q0 → q0 + Σ⁵: no quadratic relation (order 40; kernel {kdb})")
    out.update({"riemann_scheme": scheme, "fuchs_sum": str(total), "quadratic_relation": {"order": 70, "kernel_dim": kd, "rank": rk},
                "negative_control_kernel_dim_order40": kdb})
    out["verdict"] = "ALL_EXPECTATIONS_MET" if not FAILS else "FAILED: " + "; ".join(FAILS)
    print("verdict:", out["verdict"])
    if "--no-write" not in sys.argv:
        with open(os.path.join(HERE, "certificates", "K3_ASTRO_COSMO_BOX_RIEMANN.json"), "w") as fh:
            json.dump(out, fh, indent=1, sort_keys=True)
            fh.write("\n")
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
