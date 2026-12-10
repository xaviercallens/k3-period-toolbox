#!/usr/bin/env python3
"""
check_k3_astro_orbit_lattice_model.py — why the banana gives "24" where Duhr prints "12".

QUESTION. k3_astro/check_k3_astro_lattice.py computes, from the banana operator, the Z-lattice spanned by the orbit of the
cusp-invariant vector under the monodromy group, and finds U + <24>. Duhr (arXiv:2502.15325 eq. (5.7)) prints the
transcendental lattice T = H + <12>. Bloch-Kerr-Vanhove (arXiv:1406.2664 pp. 4, 27) quote the monodromy group Gamma_1(6)^{+3},
i.e. projectively Gamma_0(6)+3, a subgroup of index 2 of the full Gamma_0(6)^+.

WHAT THIS SCRIPT COMPUTES (exact integer arithmetic, no numerics, nothing typed in but the levels):
  * the model T_n = U + <2n> as the lattice of binary quadratic forms [n x, 2n z, y] with norm disc/(2n) = 2n z^2 - 2xy,
    on which Gamma_0(n)^+ acts by Q -> (Q o g)/det g (isometries; integrality is CHECKED for every generator used);
  * generators of Gamma_0(n) by Schreier's lemma from coset representatives of Gamma_0(n) in SL2(Z) (P^1(Z/n)), so the
    generating set is provably generating; Atkin-Lehner elements W_e for every e || n;
  * for every group G between Gamma_0(n) and Gamma_0(n)^+ : the lattice L_G spanned by the G-orbit of the cusp vector
    f = Y^2 (the vector fixed by tau -> tau+1), its index in T_n, the content c of its Gram matrix, and the isometry class
    of the primitive form Gram/c through an explicit splitting U + <d>.

READING. If L_G for G = Gamma_0(6)+3 has index 4, content 2 and d = 24, then the "24" of the operator-side computation is
what the index-2 monodromy group produces inside Duhr's lattice U + <12>: the two results agree, and the rule
"orbit lattice of the cusp vector = T" is valid only when the monodromy group is the full Gamma_0(n)^+.

Controls: n = 7 and n = 10 with the FULL group must give index 1 (the operator-side pipeline finds U+<14>, U+<20> for
cooper_s7, cooper_s10, whose groups are the full Gamma_0(7)^+ and Gamma_0(10)^+ per the K3-DarkMatter ledger);
a deliberately wrong "Atkin-Lehner" matrix (determinant not dividing n exactly) must be rejected by the integrality check.

Exit 0 iff every expectation holds. Certificate: k3_astro/certificates/K3_ASTRO_ORBIT_LATTICE_MODEL.json (deterministic).

Tier: exact computation in a model; that the banana family's monodromy IS Gamma_0(6)+3 is BKV's statement (Tier L) and is
tested separately against the computed monodromy (check_k3_astro_lattice.py, link block). Producer = verifier. No physics.

Generated-by: Claude Fable 5.2 | Verified-by: controls in this file | Reviewed-by: T0 N
"""
import itertools
import json
import os
import sys
from fractions import Fraction as Fr
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.join(HERE, "certificates", "K3_ASTRO_ORBIT_LATTICE_MODEL.json")
FAILS = []


def expect(cond, label):
    print(("ok    " if cond else "FAIL  ") + label)
    if not cond:
        FAILS.append(label)


# ───────────────────────── 2x2 integer matrices ─────────────────────────
def mul(a, b):
    return ((a[0][0] * b[0][0] + a[0][1] * b[1][0], a[0][0] * b[0][1] + a[0][1] * b[1][1]),
            (a[1][0] * b[0][0] + a[1][1] * b[1][0], a[1][0] * b[0][1] + a[1][1] * b[1][1]))


def det2(a):
    return a[0][0] * a[1][1] - a[0][1] * a[1][0]


def inv_sl2(a):
    assert det2(a) == 1
    return ((a[1][1], -a[0][1]), (-a[1][0], a[0][0]))


I2 = ((1, 0), (0, 1))
S = ((0, -1), (1, 0))
T = ((1, 1), (0, 1))


def p1_key(c, d, n):
    """Canonical representative of (c : d) in P^1(Z/n)."""
    units = [u for u in range(1, n + 1) if gcd(u, n) == 1]
    return min(((u * c) % n, (u * d) % n) for u in units)


def gamma0_generators(n):
    """Schreier generators of Gamma_0(n) in SL2(Z) = <S, T>: cosets Gamma_0(n) g <-> bottom row of g in P^1(Z/n)."""
    reps = {p1_key(0, 1, n): I2}
    frontier = [I2]
    while frontier:
        new = []
        for r in frontier:
            for s in (S, T, inv_sl2(T)):
                g = mul(r, s)
                k = p1_key(g[1][0], g[1][1], n)
                if k not in reps:
                    reps[k] = g
                    new.append(g)
        frontier = new
    gens = set()
    for r in reps.values():
        for s in (S, T):
            g = mul(r, s)
            h = mul(g, inv_sl2(reps[p1_key(g[1][0], g[1][1], n)]))
            assert det2(h) == 1 and h[1][0] % n == 0, "Schreier generator not in Gamma_0(n)"
            if h not in (I2, ((-1, 0), (0, -1))):
                gens.add(h)
    return sorted(gens), len(reps)


def atkin_lehner(n, e):
    """One matrix [[e a, b], [n c, e d]] of determinant e (e || n), found by search."""
    assert n % e == 0 and gcd(e, n // e) == 1
    for a, d, c in itertools.product(range(-6, 7), repeat=3):
        num = e * e * a * d - e
        if n * c != 0 and num % (n * c) == 0:
            b = num // (n * c)
            m = ((e * a, b), (n * c, e * d))
            if det2(m) == e:
                return m
    raise RuntimeError("no Atkin-Lehner matrix found")


# ───────────────────────── action on T_n = { [n x, 2n z, y] }, coordinates (x, y, z) ─────────────────────────
def form_action(g, n):
    """3x3 rational matrix of Q -> (Q o g)/det g in coordinates (x, y, z), Q = n x X^2 + 2n z XY + y Y^2."""
    (p, q), (r, s) = g
    D = Fr(det2(g))
    cols = []
    for (x, y, z) in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
        A, B, C = n * x, 2 * n * z, y
        A2 = (A * p * p + B * p * r + C * r * r) / D
        B2 = (2 * A * p * q + B * (p * s + q * r) + 2 * C * r * s) / D
        C2 = (A * q * q + B * q * s + C * s * s) / D
        cols.append((A2 / n, C2, B2 / (2 * n)))
    return [[cols[j][i] for j in range(3)] for i in range(3)]


def is_integral(M):
    return all(Fr(v).denominator == 1 for row in M for v in row)


def mat_vec(M, v):
    return tuple(sum(M[i][j] * v[j] for j in range(3)) for i in range(3))


def mat_inv3(M):
    a = [[Fr(v) for v in row] + [Fr(int(i == j)) for j in range(3)] for i, row in enumerate(M)]
    for c in range(3):
        piv = next(r for r in range(c, 3) if a[r][c] != 0)
        a[c], a[piv] = a[piv], a[c]
        a[c] = [v / a[c][c] for v in a[c]]
        for r in range(3):
            if r != c and a[r][c] != 0:
                a[r] = [vr - a[r][c] * vc for vr, vc in zip(a[r], a[c])]
    return [row[3:] for row in a]


def bil(u, v, n):
    return 2 * n * u[2] * v[2] - u[0] * v[1] - u[1] * v[0]


def hnf_rows(vectors):
    """Row-style Hermite normal form of the Z-span of integer vectors (rank <= 3); returns a basis."""
    rows = [list(map(int, v)) for v in vectors if any(v)]
    basis = []
    col = 0
    while rows and col < 3:
        rows = [r for r in rows if any(r)]
        nz = [r for r in rows if r[col] != 0]
        if not nz:
            col += 1
            continue
        while len(nz) > 1:
            nz.sort(key=lambda r: abs(r[col]))
            p = nz[0]
            for r in nz[1:]:
                q = r[col] // p[col]
                for j in range(3):
                    r[j] -= q * p[j]
            nz = [r for r in nz if r[col] != 0]
        p = nz[0]
        if p[col] < 0:
            p[:] = [-v for v in p]
        basis.append((col, list(p)))
        rows = [r for r in rows if r is not p and any(r)]
        col += 1
    # reduce the entries above each pivot, so that the basis is the canonical (reduced) Hermite form
    for j in range(len(basis)):
        cj, rj = basis[j]
        for i in range(j):
            q = basis[i][1][cj] // rj[cj]
            if q:
                basis[i][1][:] = [a - q * b for a, b in zip(basis[i][1], rj)]
    return [tuple(r) for _, r in basis]


def orbit_lattice(mats, n):
    f = (0, 1, 0)
    ops = mats + [mat_inv3(M) for M in mats]
    basis = [f]
    for _ in range(60):
        vecs = list(basis)
        for M in ops:
            for v in basis:
                w = mat_vec(M, v)
                assert all(Fr(c).denominator == 1 for c in w)
                vecs.append(tuple(int(c) for c in w))
        new = hnf_rows(vecs)
        if new == basis:
            return basis
        basis = new
    raise RuntimeError("orbit lattice did not stabilise")


def det3(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))


def split_U(G):
    """G: even integral 3x3 Gram whose first basis vector is isotropic. Returns d with G ~ U + <d> via an explicit
    unimodular base change, or None when the isotropic vector has divisibility > 1."""
    assert G[0][0] == 0
    pair = [G[0][j] for j in range(3)]
    if gcd(gcd(pair[0], pair[1]), pair[2]) != 1:
        return None
    v = next(c for c in itertools.product(range(-8, 9), repeat=3) if sum(c[j] * pair[j] for j in range(3)) == 1)
    b = lambda u, w: sum(u[i] * G[i][j] * w[j] for i in range(3) for j in range(3))
    f = (1, 0, 0)
    qv = b(v, v)
    assert qv % 2 == 0
    e = tuple(v[i] - (qv // 2) * f[i] for i in range(3))
    assert b(e, e) == 0 and b(f, e) == 1
    # w spans the orthogonal complement of <f, e>: cross product of the two functionals
    r1 = [sum(f[i] * G[i][j] for i in range(3)) for j in range(3)]
    r2 = [sum(e[i] * G[i][j] for i in range(3)) for j in range(3)]
    w = (r1[1] * r2[2] - r1[2] * r2[1], r1[2] * r2[0] - r1[0] * r2[2], r1[0] * r2[1] - r1[1] * r2[0])
    g = gcd(gcd(abs(w[0]), abs(w[1])), abs(w[2]))
    w = tuple(c // g for c in w)
    P = [[f[i], e[i], w[i]] for i in range(3)]
    assert abs(det3(P)) == 1, "splitting base change not unimodular"
    d = b(w, w)
    assert b(f, w) == 0 and b(e, w) == 0
    return {"d": d, "base_change_columns_f_e_w": [list(f), list(e), list(w)]}


def analyse(n, al_set, gens0, wl):
    mats = [form_action(g, n) for g in gens0] + [form_action(wl[e], n) for e in al_set]
    assert all(is_integral(M) for M in mats), "a generator does not preserve T_n"
    basis = orbit_lattice(mats, n)
    idx = abs(det3([list(b) for b in basis]))
    gram = [[bil(u, v, n) for v in basis] for u in basis]
    c = 0
    for row in gram:
        for val in row:
            c = gcd(c, abs(val))
    prim = [[val // c for val in row] for row in gram]
    even = all(prim[i][i] % 2 == 0 for i in range(3))
    # put the cusp vector first for the splitting: find its coordinates in the basis
    f = (0, 1, 0)
    Binv = mat_inv3([[basis[j][i] for j in range(3)] for i in range(3)])
    fc = [sum(Binv[i][j] * f[j] for j in range(3)) for i in range(3)]
    assert all(Fr(v).denominator == 1 for v in fc)
    fc = [int(v) for v in fc]
    # complete fc to a unimodular basis by search
    U = None
    for a in itertools.product(range(-2, 3), repeat=6):
        cand = [[fc[0], a[0], a[3]], [fc[1], a[1], a[4]], [fc[2], a[2], a[5]]]
        if abs(det3(cand)) == 1:
            U = cand
            break
    assert U is not None
    G2 = [[sum(U[k][i] * prim[k][l] * U[l][j] for k in range(3) for l in range(3)) for j in range(3)] for i in range(3)]
    sp = split_U(G2) if even else None
    return {"atkin_lehner_added": sorted(al_set), "basis_in_T_coordinates_x_y_z": [list(b) for b in basis],
            "index_in_T": idx, "gram_of_restricted_form": gram, "content": c, "primitive_gram": prim,
            "primitive_gram_even": even, "det_primitive": det3(prim), "U_splitting_of_primitive": sp}


def al_subgroups(n):
    """All subgroups of the elementary 2-group of Atkin-Lehner involutions W_e, e || n (as sorted lists of e > 1)."""
    exact = [e for e in range(2, n + 1) if n % e == 0 and gcd(e, n // e) == 1]
    seen = set()
    for k in range(len(exact) + 1):
        for sub in itertools.combinations(exact, k):
            elems = {1}
            changed = True
            while changed:
                changed = False
                for a in list(elems):
                    for e in sub:
                        prod = a * e // gcd(a, e) ** 2
                        if prod not in elems:
                            elems.add(prod)
                            changed = True
            seen.add(frozenset(elems - {1}))
    return [sorted(x) for x in seen]


def main():
    write = "--no-write" not in sys.argv
    cert = {"certificate": "K3_ASTRO_ORBIT_LATTICE_MODEL", "checker": "k3_astro/check_k3_astro_orbit_lattice_model.py",
            "model": "T_n = { n x X^2 + 2n z XY + y Y^2 }, norm 2n z^2 - 2xy  (= U + <2n>); cusp vector f = Y^2",
            "tier": "exact integer computation in a model; producer = verifier", "levels": {}}

    # negative control on the integrality check
    bad = ((2, 1), (6, 5))   # determinant 4, not an Atkin-Lehner element of level 6
    expect(not is_integral(form_action(bad, 6)), "negative: a matrix of determinant 4 does not preserve T_6")

    for n in (6, 7, 10):
        gens0, ncos = gamma0_generators(n)
        wl = {}
        for sub in al_subgroups(n):
            for e in sub:
                wl.setdefault(e, atkin_lehner(n, e))
        res = {"index_of_Gamma0_in_SL2Z": ncos, "number_of_Schreier_generators": len(gens0),
               "atkin_lehner_matrices": {str(e): [list(r) for r in m] for e, m in sorted(wl.items())}, "groups": []}
        expect(all(is_integral(form_action(g, n)) for g in gens0) and all(is_integral(form_action(m, n)) for m in wl.values()),
               f"n = {n}: every generator used preserves T_{n}")
        for sub in sorted(al_subgroups(n), key=lambda s: (len(s), s)):
            r = analyse(n, sub, gens0, wl)
            res["groups"].append(r)
            name = f"Gamma_0({n})" + ("" if not sub else "+" + ",".join(map(str, sub)))
            d = r["U_splitting_of_primitive"]["d"] if r["U_splitting_of_primitive"] else None
            print(f"      {name:22s} index {r['index_in_T']:3d}  content {r['content']:2d}  det(prim) {r['det_primitive']:5d}  "
                  f"primitive ~ U + <{d}>" if d else
                  f"      {name:22s} index {r['index_in_T']:3d}  content {r['content']:2d}  det(prim) {r['det_primitive']:5d}  no U-splitting by f")
        cert["levels"][str(n)] = res

    def get(n, sub):
        return next(g for g in cert["levels"][str(n)]["groups"] if g["atkin_lehner_added"] == sub)

    full6, w3, full7, full10 = get(6, [2, 3, 6]), get(6, [3]), get(7, [7]), get(10, [2, 5, 10])
    expect(full6["index_in_T"] == 1 and full6["U_splitting_of_primitive"]["d"] == 12,
           "full Gamma_0(6)^+: orbit lattice = T = U + <12> (Duhr's lattice)")
    expect(full7["index_in_T"] == 1 and full7["U_splitting_of_primitive"]["d"] == 14,
           "control: full Gamma_0(7)^+ gives U + <14>, index 1 (operator side: cooper_s7 -> 14)")
    expect(full10["index_in_T"] == 1 and full10["U_splitting_of_primitive"]["d"] == 20,
           "control: full Gamma_0(10)^+ gives U + <20>, index 1 (operator side: cooper_s10 -> 20)")
    expect(w3["index_in_T"] == 4 and w3["content"] == 2 and w3["U_splitting_of_primitive"]["d"] == 24,
           "Gamma_0(6)+3: orbit lattice has index 4 in U + <12>, form 2 * (U + <24>)  -> explains the operator-side 24")
    cert["reading"] = ("Inside Duhr's T = U + <12>, the orbit of the cusp vector under Gamma_0(6)+3 spans a sublattice of "
                       "index 4 whose form is twice U + <24>. The operator-side U + <24> is that sublattice with its "
                       "form made primitive. It is not the transcendental lattice. The identification "
                       "'orbit lattice = T' needs the full Gamma_0(n)^+ (index 1 in the three full-group rows).")
    cert["verdict"] = "ALL_EXPECTATIONS_MET" if not FAILS else "FAILED: " + "; ".join(FAILS)
    print("verdict:", cert["verdict"])
    if write:
        os.makedirs(os.path.dirname(CERT), exist_ok=True)
        with open(CERT, "w") as fh:
            json.dump(cert, fh, indent=1, sort_keys=True)
            fh.write("\n")
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
