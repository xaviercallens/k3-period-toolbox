#!/usr/bin/env python3
"""
k3_astro/toolbox/lattice.py — module 3 of the K3-Astro toolbox (see toolbox/DESIGN.md §4): exact lattice algebra of rank n.

Pure Python, `fractions.Fraction` / `int`. Sage is used only for genus symbols, through a small JSON-in/JSON-out helper
(the source of `genus_helper.sage` is embedded below as GENUS_HELPER_SAGE and written into a temporary directory at call
time; if `sage` is not on PATH every genus field is "unavailable" and every comparison using it is SKIP, never pass).

Contents
  * linear algebra over Q / Z: det, inv, solve, nullspace, hnf (row HNF, rank n), zspan, orbit_lattice, smith (with
    transforms U A V = D), signature (exact congruence diagonalisation);
  * genus, same_genus (Sage subprocess, batched);
  * normal forms: parse_normal_form ("U", "H", "U(k)", "<d>", "A1", "A2", "A2(k)", "E8", "E8(-1)"), split_U (recursive),
    isometry_to (split + bounded complement search);
  * discriminant form A_L = L*/L, all isotropic subgroups (no order cap), invariant even overlattices;
  * rank-3 binary-form model Γ0(N)+e: form_action, is_integral, bil, gamma0_generators (Schreier), atkin_lehner,
    al_subgroups, involutions(N, e, K), intertwiners, search_link (k reflections, sign read from determinants), words_for,
    orbit_into_model, model_orbit_lattice, scan_models (exploratory, tier X);
  * integral_matrices_for_lean (integer data for module 4).

Algorithms are ported (re-implemented, not imported) from check_k3_astro_orbit_lattice_model.py,
check_k3_astro_banana_link.py, check_k3_astro_banana_audit.py, check_k3_astro_f32_half_lattice.py and
independent/cosmo_box_lattice.sage; the self-test reads the existing certificates read-only and compares at run time.

CLI
  python3 lattice.py --self-test
  python3 lattice.py --monodromy DIR/TBX_<NAME>_MONODROMY.json --spec S.json --out DIR   -> DIR/TBX_<NAME>_LATTICE.json

Tier: exact computation; results about T itself stay with the cited sources (tier L); scans are exploratory (tier X).
No physics. Producer = verifier (the self-test is written by the producer of this module).

Generated-by: Claude Opus 5.5 | Verified-by: self-test in this file (producer = verifier) | Reviewed-by: —
"""
import hashlib
import itertools
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from collections import Counter
from fractions import Fraction as Fr
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
K3A = os.path.dirname(HERE)
CERTS = os.path.join(K3A, "certificates")

try:  # sibling helper module (DESIGN §0); the self-test does not depend on it
    sys.path.insert(0, HERE)
    import common as _common  # noqa: E402
except Exception:  # pragma: no cover - sibling may not exist yet
    _common = None


# ═════════════════════════════════════════════════ small helpers ═════════════════════════════════════════════════
class Checker:
    def __init__(self):
        self.fails = []
        self.skips = []

    def expect(self, cond, label):
        print(("ok    " if cond else "FAIL  ") + label)
        if not cond:
            self.fails.append(label)
        return bool(cond)

    def skip(self, label):
        print("SKIP  " + label)
        self.skips.append(label)


def F(x):
    """Exact rational from int / str / Fraction (certificates mix "-24", 128, "1/2")."""
    return x if isinstance(x, Fr) else Fr(str(x))


def Fmat(M):
    return [[F(x) for x in row] for row in M]


def is_int(x):
    return F(x).denominator == 1


def ident(n):
    return [[Fr(int(i == j)) for j in range(n)] for i in range(n)]


def tp(A):
    return [list(r) for r in zip(*A)]


def mm(A, B):
    Bt = list(zip(*B))
    return [[sum(a * b for a, b in zip(row, col)) for col in Bt] for row in A]


def mv(A, v):
    return [sum(a * b for a, b in zip(row, v)) for row in A]


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def tr(A):
    return sum(A[i][i] for i in range(len(A)))


def scal(c, A):
    return [[c * x for x in row] for row in A]


def sub(A, B):
    return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def to_int(M):
    assert all(is_int(x) for row in M for x in row), "matrix is not integral"
    return [[int(F(x)) for x in row] for row in M]


def strm(M):
    return [[str(x) for x in row] for row in M]


def lcm(a, b):
    return a * b // gcd(a, b) if a and b else max(a, b)


def content(M):
    c = 0
    for row in M:
        for x in row:
            c = gcd(c, abs(int(x)))
    return c


def is_zero(M):
    return all(x == 0 for row in M for x in row)


def bform(u, G, v):
    return sum(u[i] * G[i][j] * v[j] for i in range(len(u)) for j in range(len(v)) if u[i] and v[j])


# ═════════════════════════════════════════════ linear algebra over Q ═════════════════════════════════════════════
def det(A):
    """Exact determinant (Fraction Gauss), rank n; returns int when the matrix is integral."""
    a = Fmat(A)
    n = len(a)
    d = Fr(1)
    for c in range(n):
        p = next((r for r in range(c, n) if a[r][c] != 0), None)
        if p is None:
            return 0
        if p != c:
            a[c], a[p] = a[p], a[c]
            d = -d
        d *= a[c][c]
        for r in range(c + 1, n):
            if a[r][c] != 0:
                f = a[r][c] / a[c][c]
                a[r] = [x - f * y for x, y in zip(a[r], a[c])]
    return int(d) if d.denominator == 1 else d


def inv(A):
    n = len(A)
    a = [list(map(F, row)) + [Fr(int(i == j)) for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        p = next((r for r in range(c, n) if a[r][c] != 0), None)
        if p is None:
            raise ZeroDivisionError("singular matrix")
        a[c], a[p] = a[p], a[c]
        piv = a[c][c]
        a[c] = [x / piv for x in a[c]]
        for r in range(n):
            if r != c and a[r][c] != 0:
                f = a[r][c]
                a[r] = [x - f * y for x, y in zip(a[r], a[c])]
    return [row[n:] for row in a]


def solve(A, b):
    """x with A x = b (A square, invertible), exact."""
    return mv(inv(A), [F(x) for x in b])


def nullspace(rows, ncols):
    """Basis of {x : rows · x = 0} over Q (reduced row echelon)."""
    a = [list(map(F, r)) for r in rows]
    piv_cols, r = [], 0
    for c in range(ncols):
        p = next((i for i in range(r, len(a)) if a[i][c] != 0), None)
        if p is None:
            continue
        a[r], a[p] = a[p], a[r]
        pv = a[r][c]
        a[r] = [v / pv for v in a[r]]
        for i in range(len(a)):
            if i != r and a[i][c] != 0:
                f = a[i][c]
                a[i] = [vi - f * vr for vi, vr in zip(a[i], a[r])]
        piv_cols.append(c)
        r += 1
        if r == len(a):
            break
    basis = []
    for fc in [c for c in range(ncols) if c not in piv_cols]:
        v = [Fr(0)] * ncols
        v[fc] = Fr(1)
        for i, pc in enumerate(piv_cols):
            v[pc] = -a[i][fc]
        basis.append(v)
    return basis


def rank(rows, ncols):
    return ncols - len(nullspace(rows, ncols))


def kernel_vec(M):
    k = nullspace(M, len(M[0]))
    assert len(k) == 1, f"kernel has dimension {len(k)}, expected 1"
    return k[0]


# ═════════════════════════════════════════════ lattices over Z ═════════════════════════════════════════════
def hnf(vectors):
    """Canonical reduced row Hermite normal form of the Z-span of integer vectors (rank n); returns the nonzero rows."""
    rows = [[int(x) for x in v] for v in vectors]
    rows = [r for r in rows if any(r)]
    if not rows:
        return []
    n = len(rows[0])
    pivots = []
    r0 = 0
    for c in range(n):
        if r0 >= len(rows):
            break
        while True:
            nz = [i for i in range(r0, len(rows)) if rows[i][c] != 0]
            if not nz:
                break
            i0 = min(nz, key=lambda i: abs(rows[i][c]))
            rows[r0], rows[i0] = rows[i0], rows[r0]
            p = rows[r0]
            done = True
            for i in range(r0 + 1, len(rows)):
                if rows[i][c]:
                    q = rows[i][c] // p[c]
                    rows[i] = [a - q * b for a, b in zip(rows[i], p)]
                    if rows[i][c]:
                        done = False
            if done:
                break
        if r0 < len(rows) and rows[r0][c] != 0:
            if rows[r0][c] < 0:
                rows[r0] = [-a for a in rows[r0]]
            pivots.append(c)
            r0 += 1
        rows = rows[:r0] + [r for r in rows[r0:] if any(r)]
    rows = rows[:r0]
    for j, cj in enumerate(pivots):
        for i in range(j):
            q = rows[i][cj] // rows[j][cj]
            if q:
                rows[i] = [a - q * b for a, b in zip(rows[i], rows[j])]
    return [tuple(r) for r in rows]


def zspan(vecs):
    """Z-span of rational vectors, as the canonical reduced HNF basis (list of Fraction lists)."""
    vecs = [[F(x) for x in v] for v in vecs]
    d = 1
    for v in vecs:
        for x in v:
            d = lcm(d, x.denominator)
    basis = hnf([[int(x * d) for x in v] for v in vecs])
    return [[Fr(x, d) for x in b] for b in basis]


def orbit_lattice(gens, start, max_iter=500):
    """Z-span closure of the start vector(s) under the generators and their inverses (rank n)."""
    if start and not isinstance(start[0], (list, tuple)):
        start = [start]
    ops = [Fmat(g) for g in gens] + [inv(g) for g in gens]
    L = zspan(start)
    for _ in range(max_iter):
        new = zspan(L + [mv(g, v) for g in ops for v in L])
        if new == L:
            return L
        L = new
    raise RuntimeError("orbit lattice did not stabilise")


def in_lattice(v, B):
    """Is v in the Z-span of the full-rank square basis B (rows)?"""
    return all(is_int(x) for x in solve(tp(B), v))


def same_lattice(A, B):
    return zspan(A) == zspan(B)


def smith(A):
    """Smith normal form with transforms: returns (D, U, V), U A V = D, U and V unimodular, D diagonal d1 | d2 | ..., di >= 0."""
    S = [[int(x) for x in row] for row in A]
    m, n = len(S), len(S[0])
    U = [[int(i == j) for j in range(m)] for i in range(m)]
    V = [[int(i == j) for j in range(n)] for i in range(n)]

    def swap_rows(i, j):
        S[i], S[j] = S[j], S[i]
        U[i], U[j] = U[j], U[i]

    def swap_cols(i, j):
        for M_ in (S, V):
            for row in M_:
                row[i], row[j] = row[j], row[i]

    def add_row(dst, src, q):  # row dst += q row src
        S[dst] = [a + q * b for a, b in zip(S[dst], S[src])]
        U[dst] = [a + q * b for a, b in zip(U[dst], U[src])]

    def add_col(dst, src, q):  # col dst += q col src
        for M_ in (S, V):
            for row in M_:
                row[dst] += q * row[src]

    for t in range(min(m, n)):
        while True:
            cand = [(abs(S[i][j]), i, j) for i in range(t, m) for j in range(t, n) if S[i][j]]
            if not cand:
                break
            _, i0, j0 = min(cand)
            swap_rows(t, i0)
            swap_cols(t, j0)
            clean = True
            for i in range(t + 1, m):
                if S[i][t]:
                    add_row(i, t, -(S[i][t] // S[t][t]))
                    if S[i][t]:
                        clean = False
            for j in range(t + 1, n):
                if S[t][j]:
                    add_col(j, t, -(S[t][j] // S[t][t]))
                    if S[t][j]:
                        clean = False
            if not clean:
                continue
            bad = next(((i, j) for i in range(t + 1, m) for j in range(t + 1, n) if S[i][j] % S[t][t]), None)
            if bad is None:
                break
            add_row(t, bad[0], 1)
        if t < m and t < n and S[t][t] < 0:
            S[t] = [-x for x in S[t]]
            U[t] = [-x for x in U[t]]
    return S, U, V


def smith_invariants(A):
    D = smith(A)[0]
    return [D[i][i] for i in range(min(len(D), len(D[0])))]


def integer_kernel(A, ncols):
    """Saturated Z-basis (rows) of {x in Z^n : A x = 0}, from the Smith transforms."""
    if not A:
        return [[int(i == j) for j in range(ncols)] for i in range(ncols)]
    D, _, V = smith(A)
    r = sum(1 for i in range(min(len(D), ncols)) if D[i][i])
    return [[V[i][k] for i in range(ncols)] for k in range(r, ncols)]


def signature(G):
    """(n_plus, n_minus, n_zero) of a symmetric rational matrix by exact congruence diagonalisation."""
    a = Fmat(G)
    n = len(a)
    diag = []
    k = 0
    while k < n:
        p = next((i for i in range(k, n) if a[i][i] != 0), None)
        if p is None:
            pair = next(((i, j) for i in range(k, n) for j in range(i + 1, n) if a[i][j] != 0), None)
            if pair is None:
                diag += [Fr(0)] * (n - k)
                break
            i, j = pair
            a[i] = [x + y for x, y in zip(a[i], a[j])]          # row i += row j, col i += col j (congruence)
            for row in a:
                row[i] += row[j]
            p = i
        a[k], a[p] = a[p], a[k]
        for row in a:
            row[k], row[p] = row[p], row[k]
        piv = a[k][k]
        for r in range(k + 1, n):
            if a[r][k] != 0:
                f = a[r][k] / piv
                a[r] = [x - f * y for x, y in zip(a[r], a[k])]      # row r -= f row k
                for row in a:                                       # col r -= f col k (congruence)
                    row[r] -= f * row[k]
        diag.append(piv)
        k += 1
    return (sum(1 for x in diag if x > 0), sum(1 for x in diag if x < 0), sum(1 for x in diag if x == 0))


def is_even(G):
    return all(int(G[i][i]) % 2 == 0 for i in range(len(G)))


# ═════════════════════════════════════════════ genus (Sage, batched) ═════════════════════════════════════════════
GENUS_HELPER_SAGE = r'''
# genus_helper.sage (embedded in k3_astro/toolbox/lattice.py): JSON in -> JSON out. Exact Sage Genus() only.
import json, sys
from sage.quadratic_forms.genera.genus import Genus
req = json.load(open(sys.argv[1]))
out = {"genera": [], "same": []}
gen = []
for g in req["grams"]:
    M = matrix(ZZ, g)
    Gs = Genus(M)
    gen.append(Gs)
    ps = sorted(set(prime_divisors(2 * abs(M.det()))))
    out["genera"].append({"signature_pair": [int(x) for x in Gs.signature_pair()],
                          "det": int(M.det()),
                          "local_symbols": {str(p): str(Gs.local_symbol(p)) for p in ps}})
for i, j in req.get("pairs", []):
    out["same"].append(bool(gen[i] == gen[j]))
json.dump(out, open(sys.argv[2], "w"))
'''


def sage_available():
    return shutil.which("sage") is not None


def genus_batch(grams, pairs=()):
    """Sage genus symbols for integer Grams and genus equality for index pairs. Returns None when Sage is absent."""
    if not sage_available():
        return None
    d = tempfile.mkdtemp(prefix="tbx_genus_")
    try:
        helper = os.path.join(d, "genus_helper.sage")
        with open(helper, "w") as fh:
            fh.write(GENUS_HELPER_SAGE)
        fin, fout = os.path.join(d, "in.json"), os.path.join(d, "out.json")
        with open(fin, "w") as fh:
            json.dump({"grams": [[[int(x) for x in r] for r in g] for g in grams], "pairs": [list(p) for p in pairs]}, fh)
        r = subprocess.run(["sage", helper, fin, fout], capture_output=True, text=True, cwd=d, timeout=900)
        if r.returncode != 0:
            raise RuntimeError("genus_helper.sage failed: " + r.stderr[-2000:])
        with open(fout) as fh:
            return json.load(fh)
    finally:
        shutil.rmtree(d, ignore_errors=True)


def genus_via_helper(grams):
    """review fix 2026-12-10 (MEDIUM): genus symbols through toolbox/genus_helper.sage (sage -python, batch op, JSON on
    stdin). Returns a list of {det, signature, even, smith, two_adic, local_symbols} or the string "SKIP" when Sage is
    absent (never a pass). A helper failure raises."""
    if not sage_available():
        return "SKIP"
    req = {"op": "batch", "requests": [{"op": "genus_of", "gram": [[int(x) for x in r] for r in G]} for G in grams]}
    r = subprocess.run(["sage", "-python", os.path.join(HERE, "genus_helper.sage")], input=json.dumps(req),
                       capture_output=True, text=True, cwd=HERE, timeout=900)
    if r.returncode != 0:
        raise RuntimeError("genus_helper.sage exit %d: %s" % (r.returncode, (r.stdout + r.stderr)[-2000:]))
    ans = json.loads(r.stdout)
    return [{k: a[k] for k in ("det", "signature", "even", "smith", "two_adic", "local_symbols")}
            for a in ans["results"]]


def genus(G):
    res = genus_batch([G])
    return "unavailable" if res is None else res["genera"][0]


def same_genus(G1, G2):
    """True / False from Sage, or "SKIP" when Sage is absent (never a pass)."""
    res = genus_batch([G1, G2], [(0, 1)])
    return "SKIP" if res is None else res["same"][0]


# ═════════════════════════════════════════════ normal forms ═════════════════════════════════════════════
def _e8():
    """Cartan matrix of E8 (Bourbaki numbering: chain 1-3-4-5-6-7-8, node 2 attached to 4). Checked in the self-test:
    even, det 1, positive definite."""
    edges = [(1, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (2, 4)]
    C = [[2 if i == j else 0 for j in range(8)] for i in range(8)]
    for a, b in edges:
        C[a - 1][b - 1] = C[b - 1][a - 1] = -1
    return C


def _block(tok):
    t = tok.strip().replace(" ", "").replace("⟨", "<").replace("⟩", ">").replace("−", "-")
    if t in ("U", "H"):
        return [[0, 1], [1, 0]]
    if (t.startswith("U(") or t.startswith("H(")) and t.endswith(")"):
        k = int(t[2:-1])
        return [[0, k], [k, 0]]
    if t.startswith("<") and t.endswith(">"):
        return [[int(t[1:-1])]]
    if t == "A1":
        return [[2]]
    if t.startswith("A1(") and t.endswith(")"):
        return [[2 * int(t[3:-1])]]
    if t == "A2":
        return [[2, -1], [-1, 2]]
    if t.startswith("A2(") and t.endswith(")"):
        k = int(t[3:-1])
        return [[2 * k, -k], [-k, 2 * k]]
    if t == "E8":
        return _e8()
    if t.startswith("E8(") and t.endswith(")"):
        k = int(t[3:-1])
        return [[k * x for x in r] for r in _e8()]
    raise ValueError(f"unknown normal-form block {tok!r}")


def normal_form_tokens(blocks):
    """Blocks as a '+'-joined string ("U+<4>+<4>+<-8>", "⊕" also accepted) or a list of strings / one-element lists."""
    if isinstance(blocks, str):
        s = blocks.replace("⊕", "+").replace(" ", "")
        toks, depth, cur = [], 0, ""
        for ch in s:
            if ch in "(<":
                depth += 1
            elif ch in ")>":
                depth -= 1
            if ch == "+" and depth == 0:
                toks.append(cur)
                cur = ""
            else:
                cur += ch
        toks.append(cur)
        return [t for t in toks if t]
    out = []
    for b in blocks:
        out.append(b[0] if isinstance(b, (list, tuple)) else b)
    return out


def block_diag(mats):
    n = sum(len(m) for m in mats)
    G = [[0] * n for _ in range(n)]
    o = 0
    for m in mats:
        for i in range(len(m)):
            for j in range(len(m)):
                G[o + i][o + j] = m[i][j]
        o += len(m)
    return G


def parse_normal_form(blocks):
    return block_diag([_block(t) for t in normal_form_tokens(blocks)])


def _xgcd(a, b):
    x0, x1, y0, y1 = 1, 0, 0, 1
    while b:
        q = a // b
        a, b = b, a - q * b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    return a, x0, y0


def xgcd_vec(row):
    g, coeffs = row[0], [1] + [0] * (len(row) - 1)
    for i in range(1, len(row)):
        d, s_, t_ = _xgcd(g, row[i])
        coeffs = [s_ * c for c in coeffs]
        coeffs[i] = t_
        g = d
    if g < 0:
        g, coeffs = -g, [-c for c in coeffs]
    return g, coeffs


def _isotropic_candidates(G, f=None, box=4):
    n = len(G)
    seen = set()
    if f is not None:
        f = [int(x) for x in f]
        g = 0
        for x in f:
            g = gcd(g, abs(x))
        f = tuple(x // g for x in f)
        seen.add(f)
        yield list(f)
    # by increasing max-norm, deterministic
    for r in range(1, box + 1):
        for v in itertools.product(range(-r, r + 1), repeat=n):
            if max(abs(x) for x in v) != r:
                continue
            first = next(x for x in v if x)
            if first < 0:
                continue
            if v in seen:
                continue
            g = 0
            for x in v:
                g = gcd(g, abs(x))
            if g != 1:
                continue
            yield list(v)


def split_one_U(G, v):
    """If v is isotropic of divisibility 1 and the partner can be made isotropic, return (M, C) with M = [v, w, C...]
    (columns) unimodular, Mᵀ G M = U ⊕ G_C; else None."""
    n = len(G)
    if bform(v, G, v) != 0:
        return None
    row = mv(G, v)
    row = [int(x) for x in row]
    g, coeffs = xgcd_vec(row)
    if g != 1:
        return None
    w = coeffs
    ww = bform(w, G, w)
    if ww % 2:
        return None
    w = [a - (ww // 2) * b for a, b in zip(w, v)]
    assert bform(w, G, w) == 0 and bform(v, G, w) == 1
    C = integer_kernel([row, [int(x) for x in mv(G, w)]], n)
    M = tp([v, w] + C)
    if abs(det(M)) != 1:
        return None
    return M, C


def split_U(G, f=None, box=4, max_tries=None):
    """Split one hyperbolic plane U off the even integral lattice G: an isotropic vector v of divisibility 1 (the given f
    first, else a bounded search in [-box, box]^n), an isotropic partner w with v·w = 1 and the saturated complement C.
    Returns {"v", "w", "M" (columns v, w, C), "G_C", "d" (rank-1 complement), "verified"} or None."""
    G = [[int(x) for x in r] for r in G]
    tries = 0
    for v in _isotropic_candidates(G, f, box):
        tries += 1
        if max_tries and tries > max_tries:
            break
        r = split_one_U(G, v)
        if r is None:
            continue
        M, C = r
        Gt = mm(mm(tp(M), G), M)
        GC = [row[2:] for row in Gt[2:]]
        ok = Gt == block_diag([[[0, 1], [1, 0]], GC]) and abs(det(M)) == 1
        return {"v": v, "w": [M[i][1] for i in range(len(G))], "M": M, "G_C": GC,
                "d": GC[0][0] if len(GC) == 1 else None, "verified": ok, "search_box": box}
    return None


def _complement_search(GC, T, box):
    """Basis x_1..x_r of the lattice with Gram GC such that x_i·x_j = T_ij and the basis is unimodular. Backtracking in
    [-box, box]^r. Returns the r x r integer matrix of columns, or None."""
    r = len(T)
    if r == 0:
        return []
    if r == 1:
        if GC == T:
            return [[1]]
        if GC[0][0] == T[0][0]:
            return [[1]]
        return None
    vecs = [v for v in itertools.product(range(-box, box + 1), repeat=r) if any(v)]
    norms_needed = {T[i][i] for i in range(r)}
    by_norm = {}
    Gv = {}
    for v in vecs:
        q = bform(v, GC, v)
        if q in norms_needed:
            by_norm.setdefault(q, []).append(v)
            Gv[v] = mv(GC, v)

    chosen = []

    def bt(k):
        if k == r:
            M = tp([list(x) for x in chosen])
            return M if abs(det(M)) == 1 else None
        for v in by_norm.get(T[k][k], []):
            if all(dot(Gv[chosen[i]], v) == T[i][k] for i in range(k)):
                chosen.append(v)
                res = bt(k + 1)
                if res is not None:
                    return res
                chosen.pop()
        return None

    return bt(0)


def isometry_to(G, target, box=4, complement_box=10, max_splits=None, time_limit=None):
    """Explicit M in GL_n(Z) with Mᵀ G M = parse_normal_form(target), found by recursive U-splitting then a bounded
    complement search. Returns {"found": bool, "M", "verified", "reason", "search"}. found = False from a bounded search
    is NOT a proof of non-existence; callers quote the genus test for that."""
    G = [[int(x) for x in r] for r in G]
    toks = normal_form_tokens(target)
    Tfull = parse_normal_form(toks)
    n = len(G)
    search = {"isotropic_box": box, "complement_box": complement_box, "max_splits": max_splits}
    if len(Tfull) != n:
        return {"found": False, "reason": "rank differs", "search": search}
    if det(G) != det(Tfull):
        return {"found": False, "reason": "determinant differs", "search": search}
    if signature(G) != signature(Tfull):
        return {"found": False, "reason": "signature differs", "search": search}
    if smith_invariants(G) != smith_invariants(Tfull):
        return {"found": False, "reason": "Smith invariants differ", "search": search}
    u_idx = [i for i, t in enumerate(toks) if t in ("U", "H")]
    rest = [t for i, t in enumerate(toks) if i not in u_idx]
    R = block_diag([_block(t) for t in rest]) if rest else []
    t0 = time.time()
    counter = {"splits": 0}

    def rec(Gc, kU):
        if kU == 0:
            return _complement_search(Gc, R, complement_box) if R else ([] if not Gc else None)
        for v in _isotropic_candidates(Gc, None, box):
            if time_limit and time.time() - t0 > time_limit:
                return None
            s = split_one_U(Gc, v)
            if s is None:
                continue
            M, C = s
            Gt = mm(mm(tp(M), Gc), M)
            GC = [row[2:] for row in Gt[2:]]
            want = det(block_diag([[[0, 1], [1, 0]]] * (kU - 1) + ([R] if R else [])))
            if det(GC) != want:
                continue
            counter["splits"] += 1
            if max_splits and counter["splits"] > max_splits:
                return None
            sub_ = rec(GC, kU - 1)
            if sub_ is not None:
                # M = [v, w | C]; compose: new basis = [v, w] + C-basis-in-Gc-coordinates · sub_
                Cm = tp(C)                                   # n x (n-2) columns
                inner = mm(Cm, sub_) if sub_ else []
                cols = [[M[i][0] for i in range(len(Gc))], [M[i][1] for i in range(len(Gc))]]
                if inner:
                    cols += [list(c) for c in zip(*inner)]
                return tp(cols)
        return None

    Mc = rec(G, len(u_idx))
    search["splits_tried"] = counter["splits"]
    if Mc is None:
        return {"found": False, "reason": "bounded search found no isometry", "search": search}
    # Mc columns are in canonical order (U blocks first, then the rest in order): permute to the requested order
    sizes = [len(_block(t)) for t in toks]
    canon_order = u_idx + [i for i in range(len(toks)) if i not in u_idx]
    starts_canon, o = {}, 0
    for i in canon_order:
        starts_canon[i] = o
        o += sizes[i]
    cols = tp(Mc)
    perm_cols = []
    for i in range(len(toks)):
        perm_cols += cols[starts_canon[i]:starts_canon[i] + sizes[i]]
    M = tp(perm_cols)
    ok = mm(mm(tp(M), G), M) == Tfull and abs(det(M)) == 1
    return {"found": ok, "M": M, "verified": ok, "det_M": det(M), "search": search,
            "reason": "explicit isometry verified exactly" if ok else "composition failed verification"}


# ═════════════════════════════════════════════ discriminant form ═════════════════════════════════════════════
class DiscriminantForm:
    """A_L = L*/L for a non-degenerate integral Gram G, elements as residue tuples c in prod Z/d_i (Smith basis)."""

    def __init__(self, G):
        self.G = [[int(x) for x in r] for r in G]
        n = len(G)
        D, U, V = smith(self.G)
        assert mm(mm(U, self.G), V) == D
        self.D, self.U, self.V = D, U, V
        dd = [D[i][i] for i in range(n)]
        assert all(dd), "degenerate lattice"
        self.idx = [i for i in range(n) if dd[i] > 1]
        self.invariants = [dd[i] for i in self.idx]
        # generators g_i = V e_i / d_i (L-coordinates), L* = V D^{-1} Z^n
        self.gens = [[Fr(V[r][i], dd[i]) for r in range(n)] for i in self.idx]
        self.Vinv = inv(V)
        k = len(self.gens)
        self.B = [[bform(self.gens[i], self.G, self.gens[j]) for j in range(k)] for i in range(k)]
        self.even = is_even(self.G)
        self.elements = list(itertools.product(*[range(d) for d in self.invariants]))
        assert len(self.elements) == abs(det(self.G))

    def vec(self, c):
        n = len(self.G)
        x = [sum(ci * g[r] for ci, g in zip(c, self.gens)) for r in range(n)]
        return [xi - (xi.numerator // xi.denominator) for xi in x]

    def add(self, a, b):
        return tuple((x + y) % d for x, y, d in zip(a, b, self.invariants))

    def q(self, c):
        """x·x mod 2Z (even lattice) or mod Z (odd lattice)."""
        k = len(c)
        v = sum(c[i] * c[j] * self.B[i][j] for i in range(k) for j in range(k))
        m = 2 if self.even else 1
        return v - m * ((v.numerator // v.denominator) // m)

    def b(self, a, c):
        k = len(a)
        v = sum(a[i] * c[j] * self.B[i][j] for i in range(k) for j in range(k))
        return v - (v.numerator // v.denominator)

    def coords(self, x):
        """Residue tuple of a vector x of L* (L-coordinates)."""
        y = mv(self.Vinv, x)
        out = []
        for j, i in enumerate(self.idx):
            z = y[i] * self.D[i][i]
            assert is_int(z), "vector not in L*"
            out.append(int(z) % self.invariants[j])
        for i in range(len(self.G)):
            if i not in self.idx:
                assert is_int(y[i]) or self.D[i][i] == 1
        return tuple(out)

    def action(self, A):
        """Permutation of A_L induced by an integral isometry A of L (columns = images, L-coordinates)."""
        img = {}
        for gi, g in enumerate(self.gens):
            img[gi] = self.coords(mv(A, g))
        def act(c):
            r = tuple(0 for _ in self.invariants)
            for gi, ci in enumerate(c):
                for _ in range(ci):
                    r = self.add(r, img[gi])
            return r
        return {c: act(c) for c in self.elements}


def discriminant_form(G):
    A = DiscriminantForm(G)
    return {"invariants": A.invariants, "order": len(A.elements), "even": A.even, "object": A}


def isotropic_subgroups(A, gens=()):
    """All isotropic subgroups H of the discriminant form (q = 0 on H), no order cap. BFS: grow H by an isotropic x
    orthogonal to H, close. Returns [(frozenset H, stable_under_gens: bool)] sorted by (|H|, elements)."""
    zero = tuple(0 for _ in A.invariants)
    iso = [c for c in A.elements if A.q(c) == 0]
    start = frozenset([zero])
    seen = {start}
    frontier = [start]
    while frontier:
        new = []
        for H in frontier:
            for x in iso:
                if x in H or any(A.b(x, h) != 0 for h in H):
                    continue
                # H + <x>
                multiples, y = [zero], x
                while y != zero:
                    multiples.append(y)
                    y = A.add(y, x)
                H2 = frozenset(A.add(h, m) for h in H for m in multiples)
                if H2 in seen:
                    continue
                if all(A.q(h) == 0 for h in H2):
                    seen.add(H2)
                    new.append(H2)
        frontier = new
    acts = [A.action(g) for g in gens]
    out = []
    for H in sorted(seen, key=lambda H: (len(H), sorted(H))):
        stable = all(act[h] in H for act in acts for h in H)
        out.append((H, stable))
    return out


def invariant_overlattices(G, gens, named=None, with_genus=True):
    """Every even overlattice of L given by an isotropic subgroup stable under gens (L-coordinates, integral isometries).
    named: {name: Gram} candidates matched by det + genus (Sage). Returns (list of dicts, all subgroup data)."""
    A = DiscriminantForm(G)
    subs = isotropic_subgroups(A, gens)
    n = len(G)
    over = []
    for H, stable in subs:
        if not stable:
            continue
        basis = zspan([[Fr(int(i == j)) for j in range(n)] for i in range(n)] + [A.vec(h) for h in H])
        Gx = mm(mm(basis, Fmat(G)), tp(basis))
        Gx = to_int(Gx)
        over.append({"order_H": len(H), "basis_rows_L_coordinates": strm(basis), "gram": Gx, "det": det(Gx),
                     "even": is_even(Gx), "smith": smith_invariants(Gx)})
    if with_genus and over:
        names = list((named or {}).items())
        grams = [o["gram"] for o in over] + [g for _, g in names]
        pairs = [(i, len(over) + j) for i in range(len(over)) for j in range(len(names))]
        res = genus_batch(grams, pairs)
        for i, o in enumerate(over):
            if res is None:
                o["genus"] = "unavailable"
                o["genus_of"] = "SKIP"
            else:
                o["genus"] = res["genera"][i]
                o["genus_of"] = [names[j][0] for j in range(len(names))
                                 if det(names[j][1]) == o["det"] and res["same"][i * len(names) + j]]
    over.sort(key=lambda d: (d["order_H"], d["det"]))
    return over, subs


# ═════════════════════════════════════════════ rank-3 binary-form model Γ0(N)+e ═════════════════════════════════════════════
def mul2(a, b):
    return ((a[0][0] * b[0][0] + a[0][1] * b[1][0], a[0][0] * b[0][1] + a[0][1] * b[1][1]),
            (a[1][0] * b[0][0] + a[1][1] * b[1][0], a[1][0] * b[0][1] + a[1][1] * b[1][1]))


def det2(a):
    return a[0][0] * a[1][1] - a[0][1] * a[1][0]


def inv_sl2(a):
    assert det2(a) == 1
    return ((a[1][1], -a[0][1]), (-a[1][0], a[0][0]))


I2 = ((1, 0), (0, 1))
S2 = ((0, -1), (1, 0))
T2 = ((1, 1), (0, 1))


def form_action(g, N):
    """3x3 rational matrix of Q -> (Q o g)/det g on T_N = {N x X^2 + 2N z XY + y Y^2}, coordinates (x, y, z)."""
    (p, q), (r, s) = g
    D = Fr(det2(g))
    cols = []
    for (x, y, z) in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
        A, B, C = N * x, 2 * N * z, y
        A2 = (A * p * p + B * p * r + C * r * r) / D
        B2 = (2 * A * p * q + B * (p * s + q * r) + 2 * C * r * s) / D
        C2 = (A * q * q + B * q * s + C * s * s) / D
        cols.append((A2 / N, C2, B2 / (2 * N)))
    return [[cols[j][i] for j in range(3)] for i in range(3)]


def is_integral(M):
    return all(F(v).denominator == 1 for row in M for v in row)


def bil(u, v, N):
    """Bilinear form of T_N in (x, y, z): 2N z z' - x y' - y x' (norm 2N z^2 - 2xy)."""
    return 2 * N * u[2] * v[2] - u[0] * v[1] - u[1] * v[0]


def gram_T(N):
    E = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    return [[bil(u, v, N) for v in E] for u in E]


def p1_key(c, d, N):
    units = [u for u in range(1, N + 1) if gcd(u, N) == 1]
    return min(((u * c) % N, (u * d) % N) for u in units)


def gamma0_generators(N):
    """Schreier generators of Γ0(N) in SL2(Z) = <S, T> from coset representatives (bottom rows in P^1(Z/N)).
    Returns (sorted generators, index of Γ0(N) in SL2(Z))."""
    reps = {p1_key(0, 1, N): I2}
    frontier = [I2]
    while frontier:
        new = []
        for r in frontier:
            for s in (S2, T2, inv_sl2(T2)):
                g = mul2(r, s)
                k = p1_key(g[1][0], g[1][1], N)
                if k not in reps:
                    reps[k] = g
                    new.append(g)
        frontier = new
    gens = set()
    for r in reps.values():
        for s in (S2, T2):
            g = mul2(r, s)
            h = mul2(g, inv_sl2(reps[p1_key(g[1][0], g[1][1], N)]))
            assert det2(h) == 1 and h[1][0] % N == 0, "Schreier generator not in Γ0(N)"
            if h not in (I2, ((-1, 0), (0, -1))):
                gens.add(h)
    return sorted(gens), len(reps)


def atkin_lehner(N, e):
    """One matrix [[e a, b], [N c, e d]] of determinant e (e || N), found by a deterministic search."""
    assert N % e == 0 and gcd(e, N // e) == 1
    if e == 1:
        return I2
    for a, d, c in itertools.product(range(-6, 7), repeat=3):
        num = e * e * a * d - e
        if N * c != 0 and num % (N * c) == 0:
            m = ((e * a, num // (N * c)), (N * c, e * d))
            if det2(m) == e:
                return m
    raise RuntimeError("no Atkin-Lehner matrix found")


def exact_divisors(N):
    return [e for e in range(1, N + 1) if N % e == 0 and gcd(e, N // e) == 1]


def al_subgroups(N):
    """All subgroups of the elementary 2-group {W_e : e || N}, as sorted lists of e > 1."""
    exact = [e for e in exact_divisors(N) if e > 1]
    seen = set()
    for k in range(len(exact) + 1):
        for sub_ in itertools.combinations(exact, k):
            elems = {1}
            changed = True
            while changed:
                changed = False
                for a in list(elems):
                    for e in sub_:
                        p = a * e // gcd(a, e) ** 2
                        if p not in elems:
                            elems.add(p)
                            changed = True
            seen.add(frozenset(elems - {1}))
    return sorted((sorted(x) for x in seen), key=lambda s: (len(s), s))


def involutions(N, e, K=12):
    """Elements [[e a, b], [N c, -e a]] of determinant e, |a|, |c| <= K, c != 0: W_e-type for e || N, elliptic of order 2
    (in Γ0(N)) for e = 1."""
    out = []
    for a in range(-K, K + 1):
        for c in range(-K, K + 1):
            if c == 0:
                continue
            num = -(e * e * a * a + e)
            if num % (N * c) == 0:
                m = ((e * a, num // (N * c)), (N * c, -e * a))
                if det2(m) == e:
                    out.append(m)
    return out


def intertwiners(Ns, Ms):
    """Basis of all n x n P with P N_i = M_i P for every i."""
    n = len(Ns[0])
    rows = []
    for Nm, Mm in zip(Ns, Ms):
        for i in range(n):
            for j in range(n):
                row = [Fr(0)] * (n * n)
                for k in range(n):
                    row[n * i + k] += F(Nm[k][j])
                    row[n * k + j] -= F(Mm[i][k])
                rows.append(row)
    return [[v[n * i:n * (i + 1)] for i in range(n)] for v in nullspace(rows, n * n)]


def search_link(cusp_gen, reflections, N, types, K=12, max_hits=None):
    """Intertwiners P with P R0 = M(T^s) P and P R_i = sgn_i M(e_i) P, e_i a W_{types[i]}-type involution on T_N, for
    k = len(reflections) reflection generators. sgn_i = det(R_i) det(M(e_i)) (read, not assumed). Candidate tuples are
    filtered by tr(M_i), tr(M0 M_i), tr(M_i M_j), tr(M0 M_i M_j); a hit needs a 1-dimensional invertible intertwiner space.
    Returns the hits sorted by (sum |entries of e_i|, -s)."""
    R0 = Fmat(cusp_gen)
    Rs = [Fmat(R) for R in reflections]
    k = len(Rs)
    assert len(types) == k
    cands = []
    for R, e in zip(Rs, types):
        dR = det(R)
        lst = []
        for g in involutions(N, e, K):
            M0 = form_action(g, N)
            if not is_integral(M0):
                continue
            sg = dR * det(M0)
            lst.append((g, sg, scal(F(sg), M0)))
        cands.append(lst)
    t_single = [tr(R) for R in Rs]
    t_0i = [tr(mm(R0, R)) for R in Rs]
    t_ij = {(i, j): tr(mm(Rs[i], Rs[j])) for i in range(k) for j in range(i + 1, k)}
    t_0ij = {(i, j): tr(mm(mm(R0, Rs[i]), Rs[j])) for i in range(k) for j in range(i + 1, k)}
    hits = []
    for s in (1, -1):
        M0 = form_action(((1, s), (0, 1)), N)
        filt = [[c for c in cands[i] if tr(c[2]) == t_single[i] and tr(mm(M0, c[2])) == t_0i[i]] for i in range(k)]
        chosen = []

        def bt(i):
            if i == k:
                Ps = intertwiners([R0] + Rs, [M0] + [c[2] for c in chosen])
                if len(Ps) == 1 and det(Ps[0]) != 0:
                    hits.append({"s": s, "e": [c[0] for c in chosen], "sign": [int(c[1]) for c in chosen], "P": Ps[0]})
                return
            for c in filt[i]:
                if all(tr(mm(chosen[j][2], c[2])) == t_ij[(j, i)] and tr(mm(mm(M0, chosen[j][2]), c[2])) == t_0ij[(j, i)]
                       for j in range(i)):
                    chosen.append(c)
                    bt(i + 1)
                    chosen.pop()
                    if max_hits and len(hits) >= max_hits:
                        return

        bt(0)
    hits.sort(key=lambda h: (sum(abs(v) for e in h["e"] for row in e for v in row), -h["s"]))
    return hits


def normalise(g):
    d = 0
    for row in g:
        for v in row:
            d = gcd(d, abs(v))
    g = tuple(tuple(v // d for v in row) for row in g)
    first = next(v for row in g for v in row if v != 0)
    return g if first > 0 else tuple(tuple(-v for v in row) for row in g)


def _words_bfs(targets, letters, bound, max_states):
    start = normalise(I2)
    seen = {start: ""}
    frontier = [start]
    todo = {normalise(t): name for name, t in targets.items()}
    found = {}
    if start in todo:
        found[todo.pop(start)] = ""
    while frontier and todo and len(seen) < max_states:
        new = []
        for g in frontier:
            for name, l in letters.items():
                h = normalise(mul2(g, l))
                if h in seen or max(abs(v) for row in h for v in row) > bound:
                    continue
                seen[h] = (seen[g] + " " + name).strip()
                new.append(h)
                if h in todo:
                    found[todo.pop(h)] = seen[h]
        frontier = new
    return found, sorted(todo.values())


def words_for(targets, letters, bounds=(40, 80, 160, 320), max_states=600000):
    """Express each target (PGL2, up to sign/scalar) as a word in the letters, escalating the entry bound; every word is
    re-multiplied and checked. Returns (found {name: word}, missing [names], verified bool)."""
    found, missing = {}, sorted(targets)
    for b in bounds:
        f2, missing = _words_bfs({k: targets[k] for k in missing}, letters, b, max_states)
        found.update(f2)
        if not missing:
            break
    ok = True
    for name, word in found.items():
        g = I2
        for letter in word.split():
            g = mul2(g, letters[letter])
        ok = ok and normalise(g) == normalise(targets[name])
    return found, missing, ok


def group_targets(N, al_set):
    """Distinct projective generators of Γ0(N)+al_set: Schreier generators and one W_e per e in al_set."""
    gens0, _ = gamma0_generators(N)
    targets, seen = {}, set()
    for nm, g in [(f"g{j}", g) for j, g in enumerate(gens0)] + [(f"W{e}", atkin_lehner(N, e)) for e in al_set]:
        if normalise(g) not in seen:
            seen.add(normalise(g))
            targets[nm] = g
    return targets


def _primitive_scale(vectors):
    allx = [F(x) for v in vectors for x in v if F(x) != 0]
    den = 1
    for x in allx:
        den = lcm(den, x.denominator)
    g = 0
    for x in allx:
        g = gcd(g, abs(int(x * den)))
    return Fr(den, g)


def orbit_into_model(cusp, gens, P, N):
    """Orbit lattice of the cusp-fixed vector under gens, carried into T_N by P and rescaled so that it is primitive in
    T_N (gcd of all coordinates 1): index in T_N, content of the restricted form, primitive Gram and det, the explicit
    U ⊕ ⟨2N⟩ splitting of T_N with the cusp vector Y² isotropic (key "splitting", as the existing certificates), and the
    U-splitting of the primitive orbit form (key "primitive_splitting")."""
    n = len(cusp)
    f = kernel_vec(sub(Fmat(cusp), ident(n)))
    Lop = orbit_lattice(gens, f)
    img = [mv(P, v) for v in Lop]
    c = _primitive_scale(img)
    imgT = zspan([[x * c for x in v] for v in img])
    idx = abs(det(imgT))
    Gim = [[bil(u, v, N) for v in imgT] for u in imgT]
    assert all(is_int(x) for row in Gim for x in row)
    cont = content(Gim)
    prim = [[int(x) // cont for x in row] for row in Gim]
    GT = gram_T(N)
    perm = [[0, 1, 0], [1, 0, 0], [0, 0, 1]]
    Gp = mm(mm(tp(perm), GT), perm)
    sp = split_U(Gp, f=[1, 0, 0])
    sp_out = None if sp is None else {"d": sp["d"], "M": sp["M"], "verified": sp["verified"]}
    # primitive splitting with the image of the cusp vector first when it is primitive there
    fT = mv(P, f)
    fc = solve(tp(imgT), [x * c for x in fT])
    psp = None
    if all(is_int(x) for x in fc) and is_even(prim):
        psp = split_U(prim, f=[int(x) for x in fc])
    return {"basis_in_T": imgT, "index_in_T": idx, "content": cont, "primitive_gram": prim, "det_primitive": det(prim),
            "scale": c, "splitting": sp_out,
            "primitive_splitting": None if psp is None else {"d": psp["d"], "M": psp["M"], "v": psp["v"],
                                                             "verified": psp["verified"]}}


def model_orbit_lattice(N, al_set, gens0=None):
    """The model table (check_k3_astro_orbit_lattice_model.analyse, generalised): orbit lattice of f = Y² under
    Γ0(N)+al_set on T_N; index, content, primitive Gram, det, U-splitting of the primitive form with f first."""
    if gens0 is None:
        gens0, _ = gamma0_generators(N)
    mats = [form_action(g, N) for g in gens0] + [form_action(atkin_lehner(N, e), N) for e in al_set]
    assert all(is_integral(M) for M in mats), "a generator does not preserve T_N"
    basis = orbit_lattice(mats, [0, 1, 0])
    idx = abs(det(basis))
    gram = [[bil(u, v, N) for v in basis] for u in basis]
    c = content(gram)
    prim = [[int(x) // c for x in row] for row in gram]
    fc = solve(tp(basis), [0, 1, 0])
    assert all(is_int(x) for x in fc)
    sp = split_U(prim, f=[int(x) for x in fc]) if is_even(prim) else None
    return {"atkin_lehner_added": list(al_set), "basis": basis, "index_in_T": idx, "content": c, "primitive_gram": prim,
            "det_primitive": det(prim), "primitive_gram_even": is_even(prim),
            "U_splitting_of_primitive": None if sp is None else {"d": sp["d"], "M": sp["M"], "verified": sp["verified"]}}


def scan_models(cusp_gen, reflections, N_max=12, K=8, types_from=None):
    """EXPLORATORY (tier X): for N = 1..N_max and every tuple of reflection types e_i || N (e = 1: elliptic), report every
    level/type tuple with an admissible intertwiner, with the orbit-lattice index and primitive det. No prediction."""
    out = []
    k = len(reflections)
    gens = [cusp_gen] + list(reflections)
    for N in range(1, N_max + 1):
        es = types_from(N) if types_from else exact_divisors(N)
        for types in itertools.product(es, repeat=k):
            if list(types) != sorted(types) and k > 1 and False:
                continue
            hits = search_link(cusp_gen, reflections, N, list(types), K, max_hits=1)
            if hits:
                h = hits[0]
                om = orbit_into_model(cusp_gen, gens, h["P"], N)
                out.append({"level": N, "types": list(types), "s": h["s"], "e": [[list(r) for r in e] for e in h["e"]],
                            "index_in_T": om["index_in_T"], "content": om["content"], "det_primitive": om["det_primitive"]})
    return {"tier": "X (exploratory scan, no prediction)", "N_max": N_max, "K": K, "hits": out}


def integral_matrices_for_lean(R, form, lattice_basis, link=None, N=None, split=None):
    """Integer data for module 4: generators and the (primitive) form in the orbit-lattice Z-basis, the intertwiner
    restricted to it and scaled to an integral primitive matrix, the model actions, the split matrix, and a tampered
    generator (first generator, entry (0, 0) + 1) that must break the form invariance (checked here)."""
    Lb = tp(Fmat(lattice_basis))                     # columns: Z-basis in orbit coordinates
    Lbi = inv(Lb)
    gensL = {k: to_int(mm(mm(Lbi, Fmat(A)), Lb)) for k, A in R.items()}
    GL = mm(mm(tp(Lb), Fmat(form)), Lb)
    c = _primitive_scale(GL)
    GL = to_int(scal(c, GL))
    assert all(mm(mm(tp(A), GL), A) == GL for A in gensL.values()), "form not invariant on the orbit lattice"
    first = sorted(gensL)[0]
    bad = [row[:] for row in gensL[first]]
    bad[0][0] += 1
    out = {"generators": gensL, "formQ": GL, "formQ_det": det(GL), "tampered": {"name": first, "matrix": bad,
           "breaks_invariance": mm(mm(tp(bad), GL), bad) != GL}}
    if link is not None and N is not None:
        PL = mm(link["P"], Lb)
        cP = _primitive_scale(PL)
        out["interP"] = to_int(scal(cP, PL))
        out["gramT"] = gram_T(N)
        out["actX"] = {"cusp": to_int(form_action(((1, link["s"]), (0, 1)), N))}
        for i, (e, sg) in enumerate(zip(link["e"], link["sign"])):
            out["actX"][f"refl{i}"] = to_int(scal(sg, form_action(e, N)))
    if split is not None:
        out["split"] = split
    return out


def _lean_name(label):
    """Loop label -> Lean-safe short def name ("0" -> "R0", "-1" -> "Rm1", "zm" -> "Rzm")."""
    s = "".join(("m" if ch == "-" else ch) for ch in str(label) if ch.isalnum() or ch == "-")
    return "R" + s


def lean_schema(imfl, relations):
    """Adapter (integration fix 2026-12-10): rewrite the output of integral_matrices_for_lean into the schema read by
    leangen.py (rank, generators as a list of {name, M, kind[, unipotent_index]}, form, form_det, tampered {name, base,
    M}). Kinds are read from the exact relation strings of the monodromy certificate; nothing is asserted here that
    leangen does not re-check exactly."""
    gens, names = [], {}
    for lab in sorted(imfl["generators"]):
        nm = _lean_name(lab)
        if nm in names.values():
            raise ValueError("lean name collision for loop label %r" % (lab,))
        names[lab] = nm
        rel = str(relations.get(lab, ""))
        g = {"name": nm, "M": imfl["generators"][lab], "doc": f"Recognised monodromy, loop '{lab}', orbit-lattice Z-basis."}
        if rel == "reflection":
            g["kind"] = "reflection"
        elif rel.startswith("unipotent_index_") and "MUM" in rel:
            g["kind"] = "mum"
            g["unipotent_index"] = int(rel.split("_")[2].split()[0])
        else:
            g["kind"] = "other"
        gens.append(g)
    n = len(imfl["formQ"])
    tam = imfl["tampered"]
    return {"rank": n, "generators": gens, "form": imfl["formQ"], "form_det": imfl["formQ_det"],
            "form_doc": "Primitive invariant form on the orbit lattice.",
            "tampered": {"name": names[tam["name"]] + "bad", "base": names[tam["name"]], "M": tam["matrix"]}}


# ═════════════════════════════════════════════ CLI on toolbox certificates ═════════════════════════════════════════════
def _guard_out(d):
    if _common is not None and hasattr(_common, "guard_out"):
        return _common.guard_out(d)
    real = os.path.realpath(d)
    k3 = os.path.realpath(K3A)
    repo = os.path.dirname(k3)
    tbx = os.path.realpath(HERE)
    if real == repo or (real.startswith(k3 + os.sep) or real == k3) and not (real == tbx or real.startswith(tbx + os.sep)):
        print(f"refused: --out {d} resolves inside k3_astro/ outside toolbox/ or to the repository root", file=sys.stderr)
        sys.exit(2)
    os.makedirs(real, exist_ok=True)
    return real


def _dump(obj, path):
    def conv(o):
        if isinstance(o, Fr):
            return str(o)
        if isinstance(o, tuple):
            return list(o)
        if isinstance(o, frozenset):
            return sorted(o)
        raise TypeError(type(o))
    with open(path, "w") as fh:
        json.dump(obj, fh, indent=1, sort_keys=True, ensure_ascii=False, default=conv)
        fh.write("\n")


def _word_matrix(word, R):
    """Product of loop matrices for a word like "0", "zm*zp", "(16*4*0)^-1" (left factor applied last, as written)."""
    w = word.replace(" ", "")
    invert = False
    if w.endswith("^-1"):
        invert, w = True, w[:-3]
    if w.startswith("(") and w.endswith(")"):
        w = w[1:-1]
    M = None
    for lab in w.split("*"):
        A = Fmat(R[lab])
        M = A if M is None else mm(M, A)
    return inv(M) if invert else M


def run(monodromy_path, spec_path, out_dir):
    out_dir = _guard_out(out_dir)
    mono = json.load(open(monodromy_path))
    spec = json.load(open(spec_path))
    name = spec["name"].upper()
    lat_spec = spec.get("lattice", {})
    canon = json.dumps(spec, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()
    cert = {"certificate": f"TBX_{name}_LATTICE", "module": "k3_astro/toolbox/lattice.py",
            "spec_sha256": hashlib.sha256(canon).hexdigest(),
            "inputs_sha256": hashlib.sha256(open(monodromy_path, "rb").read()).hexdigest(),
            "sign_convention": lat_spec.get("sign_convention"), "producer_equals_verifier": True}
    ck = Checker()
    R = {k: Fmat(v) for k, v in mono["R_orbit_basis"].items()}
    B = Fmat(mono["invariant_form_orbit_basis"])
    ol = mono.get("orbit_lattice", {})
    per = {}
    grams = []
    for lab, d in sorted(ol.items()):
        G = [[int(x) for x in r] for r in d["primitive_gram"]]
        per[lab] = {"basis": d["basis"], "primitive_gram": G, "det": det(G), "smith": smith_invariants(G),
                    "signature": list(signature(G)), "even": is_even(G)}
        grams.append(G)
    cert["orbit_lattice"] = per
    # review fix 2026-12-10 (MEDIUM): genus of each primitive orbit lattice (sign convention of the spec) via
    # genus_helper.sage; "SKIP" without Sage. Cross-checked against the Python det / signature / evenness.
    labs = sorted(per)
    gen = genus_via_helper([per[l]["primitive_gram"] for l in labs]) if labs else []
    for i, l in enumerate(labs):
        if gen == "SKIP":
            per[l]["genus"] = "SKIP (sage unavailable)"
            ck.skip("genus of orbit lattice %s (sage unavailable)" % l)
            continue
        per[l]["genus"] = gen[i]
        ck.expect(int(gen[i]["det"]) == int(per[l]["det"]) and list(gen[i]["signature"]) == list(per[l]["signature"][:2])
                  and bool(gen[i]["even"]) == bool(per[l]["even"]),
                  "genus_helper det/signature/evenness agree with the Python values for orbit lattice %s" % l)
    mum = spec.get("monodromy", {}).get("mum_point")
    main_lab = mum if mum in per else (sorted(per)[0] if per else None)
    if main_lab is not None:
        G = per[main_lab]["primitive_gram"]
        Lrows = per[main_lab]["basis"]
        Lb = tp(Fmat(Lrows))
        gensL = []
        for A in R.values():
            AL = mm(mm(inv(Lb), A), Lb)
            ck.expect(is_integral(AL), "generator acts integrally on the orbit lattice")
            gensL.append(to_int(AL))
        # other MUM points (integration fix 2026-12-10, R5 cosmo box; as orbit_spans of cosmo_box_lattice.sage): the MUM
        # line of each other MUM loop, made PRIMITIVE in the main orbit lattice L (Z-basis coordinates), its orbit under
        # the generators, and the index of that orbit lattice in L (|det| of its basis in L coordinates; None if rank < n).
        other = {}
        for lab, vecs in sorted((mono.get("mum_vectors") or {}).items()):
            if lab == main_lab or len(vecs) != 1:
                continue
            c = solve(Lb, [F(x) for x in vecs[0]])
            den = 1
            for x in c:
                den = lcm(den, x.denominator)
            ci = [int(x * den) for x in c]
            g = 0
            for x in ci:
                g = gcd(g, abs(x))
            ci = [x // g for x in ci]
            OL = orbit_lattice(gensL, [[Fr(x) for x in ci]])
            idx = abs(det(OL)) if len(OL) == len(ci) else None
            other[lab] = {"primitive_L_coords": ci, "norm": int(bform(ci, G, ci)), "orbit_rank": len(OL),
                          "index_in_L": None if idx is None else str(idx)}
        if other:
            cert["other_mum_points"] = other
        nf = lat_spec.get("normal_form") or {}
        if nf.get("target"):
            res = isometry_to(G, nf["target"])
            cert["normal_form"] = {"target": nf["target"], "found": res["found"], "M": res.get("M"),
                                   "verified": res.get("verified", False), "reason": res["reason"], "negative_targets": {}}
            # review fix 2026-12-10 (HIGH): a requested normal form that is not found fails the verdict
            ck.expect(bool(res["found"]) and bool(res.get("verified", False)),
                      "isometry to the spec normal form %s found and verified" % (nf["target"],))
            for t in nf.get("negative_targets", []):
                r2 = isometry_to(G, t)
                sg = same_genus(G, parse_normal_form(t))
                cert["normal_form"]["negative_targets"][str(t)] = {"found": r2["found"], "reason": r2["reason"],
                                                                   "genus_differs": "SKIP" if sg == "SKIP" else (not sg)}
        A = DiscriminantForm(G)
        subs = isotropic_subgroups(A, gensL)
        cert["discriminant_group"] = {
            "invariants": A.invariants,
            "isotropic_subgroups_by_order": {str(k): v for k, v in sorted(Counter(len(H) for H, _ in subs).items())},
            "invariant_isotropic_subgroups_by_order": {str(k): v for k, v in sorted(Counter(len(H) for H, s in subs if s).items())}}
        if lat_spec.get("overlattices"):
            over, _ = invariant_overlattices(G, gensL)
            cert["invariant_even_overlattices"] = over
            if over:
                cert["largest_invariant_even_overlattice"] = max(over, key=lambda d: d["order_H"])
        cert["integral_matrices_for_lean"] = lean_schema(integral_matrices_for_lean(R, B, Lrows),
                                                         mono.get("relations", {}))
    model = lat_spec.get("model")
    if model and len(B) == 3:
        N = model["level"]
        cusp = _word_matrix(model["cusp_word"], R)
        refl = [lab for lab, t in mono.get("relations", {}).items() if t == "reflection"]
        reflections = [R[lab] for lab in refl]
        hits = search_link(cusp, reflections, N, model["reflection_types"], model.get("search_box", 12))
        m = {"level": N, "atkin_lehner": model.get("atkin_lehner"), "reflection_labels": refl, "admissible": len(hits)}
        # review fix 2026-12-10 (HIGH): the predicted model link must exist
        ck.expect(len(hits) > 0, "admissible link to the level-%s model with types %s exists"
                  % (N, model["reflection_types"]))
        if hits:
            h = hits[0]
            gens = [cusp] + reflections
            om = orbit_into_model(cusp, gens, h["P"], N)
            letters = {"T": ((1, h["s"]), (0, 1)), "t": ((1, -h["s"]), (0, 1))}
            for i, e in enumerate(h["e"]):
                letters[chr(ord("a") + i)] = e
            found, missing, wok = words_for(group_targets(N, model.get("atkin_lehner", [])), letters)
            m.update({"link": {"s": h["s"], "e_i": h["e"], "P": strm(h["P"]), "sign_i": h["sign"]},
                      "group_words": found, "group_complete": not missing and wok, "index_in_T": om["index_in_T"],
                      "content": om["content"], "det_primitive": om["det_primitive"], "splitting": om["splitting"],
                      "primitive_splitting": om["primitive_splitting"]})
            # per-cusp table (integration fix 2026-12-10, R1 banana, as check_k3_astro_banana_audit.py): the SAME
            # intertwiner P, the orbit of the fixed vector of every MUM loop (and of the infinity loop), and whether its
            # image in T_N equals the model orbit lattice of Y² under Γ0(N)+AL; also counted over all admissible P.
            mo = model_orbit_lattice(N, model.get("atkin_lehner", []))
            mum_mats = {lab: R[lab] for lab, rel in mono.get("relations", {}).items()
                        if lab in R and str(rel).startswith("unipotent_index_") and "MUM" in str(rel)}
            # review fix 2026-12-10 (CRITICAL): the infinity loop is a cusp only when it is MUM, checked here in exact
            # arithmetic ((A-1)^3 = 0 != (A-1)^2, rank 3); otherwise (finite order, "other", identity, ...) it has no
            # fixed isotropic line to carry into T_N and is recorded as skipped, never fed to orbit_into_model.
            skipped = {}
            if mono.get("R_infinity_orbit_basis") is not None:
                Ainf = Fmat(mono["R_infinity_orbit_basis"])
                Ninf = sub(Ainf, ident(len(Ainf)))
                N2 = mm(Ninf, Ninf)
                if is_zero(mm(N2, Ninf)) and not is_zero(N2):
                    mum_mats["inf"] = Ainf
                else:
                    skipped["inf"] = {"reason": "infinity loop not MUM in exact arithmetic ((A-1)^3 = 0 != (A-1)^2 "
                                                "fails): not a cusp, skipped",
                                      "relation_in_monodromy_certificate": mono.get("relations", {}).get("inf")}
            else:
                skipped["inf"] = {"reason": "R_infinity_orbit_basis null in the monodromy certificate "
                                            "(infinity loop not recognised or not computed)"}
            m["per_cusp_skipped"] = skipped
            pc = {}
            for lab, A in sorted(mum_mats.items()):
                oc = orbit_into_model(A, gens, h["P"], N)
                eq_all = sum(1 for hh in hits if same_lattice(orbit_into_model(A, gens, hh["P"], N)["basis_in_T"],
                                                              mo["basis"]))
                pc[lab] = {"index_in_T": oc["index_in_T"], "content": oc["content"], "det_primitive": oc["det_primitive"],
                           "basis_in_T": strm(oc["basis_in_T"]),
                           "equals_model_orbit_of_Y2": bool(same_lattice(oc["basis_in_T"], mo["basis"])),
                           "equals_model_orbit_of_Y2_over_all_admissible_P": "%d/%d" % (eq_all, len(hits))}
            m["per_cusp"] = pc
            m["per_cusp_equal_count"] = sum(1 for v in pc.values() if v["equals_model_orbit_of_Y2"])
            m["model_orbit_of_Y2"] = {"atkin_lehner_added": list(model.get("atkin_lehner", [])),
                                      "index_in_T": mo["index_in_T"], "content": mo["content"],
                                      "det_primitive": mo["det_primitive"],
                                      "U_splitting_d": None if mo["U_splitting_of_primitive"] is None
                                      else mo["U_splitting_of_primitive"]["d"]}
        box = model.get("search_box", 12)
        neg = {}
        for nm in model.get("negative_models", []):
            key = f"level{nm['level']}_types{nm['reflection_types']}"
            nint = len(search_link(cusp, reflections, nm["level"], nm["reflection_types"], box))
            # candidates of each requested type acting integrally on T_level (0 = the control is vacuous)
            cand = [sum(1 for g in involutions(nm["level"], e, box) if is_integral(form_action(g, nm["level"])))
                    for e in nm["reflection_types"]]
            # review fix 2026-12-10 (HIGH): 0 intertwiners is a real control only if every requested type has integral
            # candidates in the search box; otherwise the control could not have failed and is marked 'vacuous'
            ctl = "real" if cand and all(c > 0 for c in cand) else "vacuous"
            neg[key] = {"level": nm["level"], "intertwiners": nint, "candidates_integral": cand, "control": ctl,
                        "failed_as_designed": bool(nint == 0 and ctl == "real")}
            ck.expect(nint == 0, "negative model %s: no admissible intertwiner (%d found)" % (key, nint))
            if ctl == "vacuous":
                print("WARN  negative model %s is VACUOUS (integral candidates per type %s): not counted as a control"
                      % (key, cand))
        m["negative_models"] = neg
        m["negative_models_real_count"] = sum(1 for v in neg.values() if v["control"] == "real")
        # cross models (DESIGN.md §1, lattice.model.cross_models): other (level, types) whose index/content/det are
        # REPORTED, never compared with the main model (an index is meaningless without its level)
        cross = {}
        for cm in model.get("cross_models", []):
            L = cm["level"]
            hits_c = search_link(cusp, reflections, L, cm["reflection_types"], box)
            entry = {"level": L, "reflection_types": cm["reflection_types"], "intertwiners": len(hits_c)}
            if hits_c:
                hc = hits_c[0]
                omc = orbit_into_model(cusp, [cusp] + reflections, hc["P"], L)
                entry.update({"e_i": hc["e"], "s": hc["s"], "sign_i": hc["sign"], "index_in_T": omc["index_in_T"],
                              "content": omc["content"], "det_primitive": omc["det_primitive"]})
            cross[f"level{L}_types{cm['reflection_types']}"] = entry
        m["cross_models"] = cross
        cert["model"] = m
    cert["verdict"] = ("ALL_EXPECTATIONS_MET" + (" (with %d SKIP, not passed)" % len(ck.skips) if ck.skips else "")) \
        if not ck.fails else "FAILED: " + "; ".join(ck.fails)
    _dump(cert, os.path.join(out_dir, f"TBX_{name}_LATTICE.json"))
    return 0 if not ck.fails else 1


# ═════════════════════════════════════════════ self-test ═════════════════════════════════════════════
def _cert(name):
    with open(os.path.join(CERTS, name)) as fh:
        return json.load(fh)


def self_test():
    t_start = time.time()
    ck = Checker()
    neg = {}                     # negative controls: name -> failed as designed (bool)
    tmp = tempfile.mkdtemp(prefix="tbx_lattice_selftest_")
    print(f"self-test scratch directory: {tmp}")

    # ---------------------------------------------------------------- 0. primitives
    rng_mats = [[[2, 4, 4], [-6, 6, 12], [10, -4, -16]], [[0, 1, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 4, 0, 0], [0, 0, 0, 4, 0],
                [0, 0, 0, 0, -8]]]
    try:
        from sympy import Matrix
        from sympy.matrices.normalforms import smith_normal_form
        have_sympy = True
    except Exception:
        have_sympy = False
    for Mx in rng_mats:
        D, U, V = smith(Mx)
        dd = [D[i][i] for i in range(len(D))]
        ok = mm(mm(U, Mx), V) == D and abs(det(U)) == 1 and abs(det(V)) == 1 and all(
            dd[i + 1] % dd[i] == 0 if dd[i] else dd[i + 1] == 0 for i in range(len(dd) - 1))
        ck.expect(ok, f"smith: U A V = D, U, V unimodular, divisibility chain {dd}")
        if have_sympy:
            sd = smith_normal_form(Matrix(Mx))
            ck.expect(sorted(abs(int(sd[i, i])) for i in range(len(dd))) == sorted(dd),
                      "smith cross-check against sympy.smith_normal_form")
    E8 = parse_normal_form("E8")
    ck.expect(det(E8) == 1 and is_even(E8) and signature(E8) == (8, 0, 0), "E8 block: even, det 1, positive definite")
    ck.expect(signature(parse_normal_form("E8(-1)")) == (0, 8, 0), "E8(-1) block: negative definite")
    ck.expect(signature(parse_normal_form("U+U+<2>")) == (3, 2, 0), "signature of U ⊕ U ⊕ ⟨2⟩ = (3, 2)")
    sp = split_U(parse_normal_form("U+U+<-4>"))
    ck.expect(sp is not None and sp["verified"] and len(sp["G_C"]) == 3, "split_U splits one U off U ⊕ U ⊕ ⟨-4⟩ (rank 5 -> 3)")
    iso2 = isometry_to(parse_normal_form("U+U+<-4>"), "U+U+<-4>")
    ck.expect(iso2["found"], "isometry_to: recursive U-splitting reaches U ⊕ U ⊕ ⟨-4⟩")
    h1 = hnf([[4, 6, 0], [6, 9, 3], [2, 3, 3]])
    ck.expect(h1 == hnf([[2, 3, 3], [0, 0, 6]]) and same_lattice([[4, 6, 0], [6, 9, 3], [2, 3, 3]], [[2, 3, 3], [0, 0, 6]]),
              f"hnf canonical form {h1}")

    # ---------------------------------------------------------------- (a) model table
    model = _cert("K3_ASTRO_ORBIT_LATTICE_MODEL.json")
    neg_a = not is_integral(form_action(((2, 1), (6, 5)), 6))
    neg["(a) det-4 matrix ((2,1),(6,5)) refused by is_integral at level 6"] = neg_a
    ck.expect(neg_a, "NEGATIVE (a): the determinant-4 matrix ((2,1),(6,5)) does not preserve T_6 (is_integral refuses it)")
    for Ns in ("6", "7", "10"):
        N = int(Ns)
        lev = model["levels"][Ns]
        gens0, ncos = gamma0_generators(N)
        ck.expect(F(ncos) == F(lev["index_of_Gamma0_in_SL2Z"]), f"N = {N}: index of Γ0(N) in SL2(Z) = {ncos} (certificate)")
        mine = al_subgroups(N)
        theirs = sorted((sorted(g["atkin_lehner_added"]) for g in lev["groups"]), key=lambda s: (len(s), s))
        ck.expect(mine == theirs, f"N = {N}: AL subgroups {mine} = certificate groups")
        for grp in lev["groups"]:
            al = sorted(grp["atkin_lehner_added"])
            r = model_orbit_lattice(N, al, gens0)
            dref = grp["U_splitting_of_primitive"]["d"] if grp["U_splitting_of_primitive"] else None
            dme = r["U_splitting_of_primitive"]["d"] if r["U_splitting_of_primitive"] else None
            ok = (F(r["index_in_T"]) == F(grp["index_in_T"]) and F(r["content"]) == F(grp["content"])
                  and (dref is None) == (dme is None) and (dref is None or F(dme) == F(dref))
                  and (r["U_splitting_of_primitive"] is None or r["U_splitting_of_primitive"]["verified"]))
            ck.expect(ok, f"(a) Γ0({N})+{al}: index {r['index_in_T']}, content {r['content']}, d {dme} = certificate "
                          f"({grp['index_in_T']}, {grp['content']}, {dref})")

    # ---------------------------------------------------------------- (b) Apéry link
    apm = _cert("K3_ASTRO_APERY_MONODROMY.json")
    apl = _cert("K3_ASTRO_APERY_LATTICE.json")
    R = {k: Fmat(v) for k, v in apm["R_orbit_basis"].items()}
    hits = search_link(R["0"], [R["zm"], R["zp"]], 6, [6, 6], 12)
    ck.expect(len(hits) >= 1, f"(b) Apéry: intertwiner to τ ↦ τ±1 and two W6-type involutions on T_6 ({len(hits)} admissible)")
    if hits:
        h = hits[0]
        P = h["P"]
        ok_int = all(mm(P, A) == mm(scal(F(sg), form_action(e, 6)), P) for A, e, sg in zip([R["zm"], R["zp"]], h["e"], h["sign"]))
        ok_int = ok_int and mm(P, R["0"]) == mm(form_action(((1, h["s"]), (0, 1)), 6), P)
        ck.expect(ok_int, "(b) the intertwining relations hold exactly (re-multiplied)")
        om = orbit_into_model(R["0"], [R["0"], R["zm"], R["zp"]], P, 6)
        ck.expect(F(om["index_in_T"]) == F(apl["index_in_T"]) and F(om["content"]) == F(apl["content"])
                  and om["splitting"] is not None and F(om["splitting"]["d"]) == F(apl["splitting"]["d"])
                  and om["splitting"]["verified"],
                  f"(b) Apéry orbit lattice: index {om['index_in_T']}, content {om['content']}, splitting d "
                  f"{om['splitting'] and om['splitting']['d']} = K3_ASTRO_APERY_LATTICE.json "
                  f"({apl['index_in_T']}, {apl['content']}, {apl['splitting']['d']})")
        ck.expect(om["primitive_splitting"] is not None and F(om["primitive_splitting"]["d"]) == F(apl["splitting"]["d"]),
                  "(b) the primitive orbit form itself splits as U ⊕ ⟨d⟩ with the same d (cusp vector first)")
        ck.expect(F(om["det_primitive"]) == F(apm["orbit_lattice_det"]),
                  f"(b) primitive det {om['det_primitive']} = K3_ASTRO_APERY_MONODROMY.json orbit_lattice_det")
        # Lean data smoke test on the Apéry orbit lattice
        lean = integral_matrices_for_lean(R, Fmat(apm["invariant_form_orbit_basis"]), apm["orbit_lattice_basis"],
                                          link=h, N=6)
        ck.expect(lean["tampered"]["breaks_invariance"] and abs(lean["formQ_det"]) == abs(F(apm["orbit_lattice_det"])),
                  "integral_matrices_for_lean: integral generators, invariant primitive form, tampered generator detected")
    nb = {e: len(search_link(R["0"], [R["zm"], R["zp"]], 6, [e, e], 12)) for e in (2, 3)}
    neg_b = nb[2] == 0 and nb[3] == 0
    neg["(b) no Apéry link with types (2,2) or (3,3)"] = neg_b
    ck.expect(neg_b, f"NEGATIVE (b): no Apéry link with types (2,2) or (3,3) (intertwiners found: {nb})")
    # exploratory scan smoke test (small): the level-6 (6,6) hit must appear
    sc = scan_models(R["0"], [R["zm"], R["zp"]], N_max=6, K=6)
    ck.expect(any(x["level"] == 6 and x["types"] == [6, 6] for x in sc["hits"]),
              f"scan_models (tier X, N <= 6): hits at (level, types) {[(x['level'], x['types']) for x in sc['hits']]}")

    # ---------------------------------------------------------------- (c) cosmo box
    cb = _cert("K3_ASTRO_COSMO_BOX.json")
    cbl = _cert("K3_ASTRO_COSMO_BOX_LATTICE.json")
    G = [[int(x) for x in r] for r in cb["orbit_lattice_primitive_gram"]]
    Bo = Fmat(cb["invariant_form_orbit_basis"])
    Lb = tp(Fmat(cb["orbit_lattice_basis"]))
    G0 = mm(mm(tp(Lb), Bo), Lb)
    ck.expect(to_int(scal(_primitive_scale(G0), G0)) == G, "(c) the primitive Gram is recomputed exactly from the certificate")
    ck.expect(smith_invariants(G) == [int(x) for x in cb["orbit_lattice_smith"]],
              f"(c) Smith {smith_invariants(G)} = orbit_lattice_smith {cb['orbit_lattice_smith']}")
    ck.expect(list(signature(G)[:2]) == [int(x) for x in cb["orbit_lattice_signature"]] and abs(det(G)) == F(cb["orbit_lattice_det"]),
              f"(c) signature {signature(G)} and |det| {abs(det(G))} = certificate")
    target = cbl["isometry"]["target"].split(" ")[0]
    t0 = time.time()
    iso = isometry_to(G, target)
    ck.expect(iso["found"] and iso["verified"], f"(c) explicit isometry to {target} found and verified exactly "
                                                f"(Mᵀ G M = target, det M = {iso.get('det_M')}; {time.time() - t0:.1f} s)")
    gensL = []
    for k_, A in sorted(cb["R_orbit_basis"].items()):
        AL = mm(mm(inv(Lb), Fmat(A)), Lb)
        ck.expect(is_integral(AL) and mm(mm(tp(to_int(AL)), G), to_int(AL)) == G if is_integral(AL) else False,
                  f"(c) generator {k_} acts integrally on L and preserves the form")
        gensL.append(to_int(AL))
    A = DiscriminantForm(G)
    ck.expect(len(A.elements) == abs(det(G)), f"(c) |A_L| = {len(A.elements)} = |det|, invariants {A.invariants}")
    t0 = time.time()
    subs = isotropic_subgroups(A, gensL)
    by = {str(k): v for k, v in sorted(Counter(len(H) for H, _ in subs).items())}
    byi = {str(k): v for k, v in sorted(Counter(len(H) for H, s in subs if s).items())}
    ck.expect(by == {str(k): int(v) for k, v in cbl["isotropic_subgroups_by_order"].items()},
              f"(c) isotropic subgroups by order {by} = certificate {cbl['isotropic_subgroups_by_order']} "
              f"(no order cap; {time.time() - t0:.1f} s)")
    ck.expect(byi == {str(k): int(v) for k, v in cbl["invariant_isotropic_subgroups_by_order"].items()},
              f"(c) invariant isotropic subgroups by order {byi} = certificate {cbl['invariant_isotropic_subgroups_by_order']}")
    over, _ = invariant_overlattices(G, gensL, with_genus=False)
    big = max(over, key=lambda d: d["order_H"])
    ck.expect(all(o["even"] for o in over) and F(big["det"]) == F(cbl["largest_invariant_even_overlattice"]["det"]),
              f"(c) invariant even overlattices: {len(over)}, largest det {big['det']} = certificate")

    # negative (c): no isometry to U ⊕ U(4) ⊕ ⟨8⟩ and the genus differs
    t0 = time.time()
    wrong = "U+U(4)+<8>"
    isow = isometry_to(G, wrong, box=4, complement_box=10)
    print(f"      bounded search for {wrong}: {isow['reason']}, {isow['search']} ({time.time() - t0:.1f} s)")
    # genus calls batched: (G vs target), (G vs wrong), overlattices vs named candidates
    gb = genus_batch([G, parse_normal_form(target), parse_normal_form(wrong)], [(0, 1), (0, 2)])
    if gb is None:
        ck.skip("(c) genus: Sage absent — genus comparisons SKIPPED (not passed)")
        neg_c = not isow["found"]
        neg["(c) no isometry to U+U(4)+<8> (bounded search; genus SKIP)"] = neg_c
    else:
        ck.expect(gb["same"][0] is True, f"(c) genus(L) = genus({target}) (Sage)")
        neg_c = (not isow["found"]) and gb["same"][1] is False
        neg["(c) no isometry to U+U(4)+<8>, genus differs"] = neg_c
    ck.expect(neg_c, f"NEGATIVE (c): no isometry to {wrong} (bounded search) and "
                     + ("the genus differs (Sage)" if gb is not None else "genus comparison SKIPPED (Sage absent)"))

    # negative (d): tampered generator breaks form invariance
    bad = [row[:] for row in gensL[0]]
    bad[0][1] += 1
    neg_d = mm(mm(tp(bad), G), bad) != G
    neg["(d) tampered generator breaks form invariance"] = neg_d
    ck.expect(neg_d, "NEGATIVE (d): one tampered generator entry breaks Aᵀ G A = G")

    # write a small deterministic report into the scratch dir only
    _dump({"negative_controls_failed_as_designed": neg, "fails": ck.fails, "skips": ck.skips},
          os.path.join(tmp, "TBX_LATTICE_SELFTEST.json"))
    shutil.rmtree(tmp, ignore_errors=True)
    all_neg = all(neg.values())
    print(f"negative controls failed as designed: {all_neg} {neg}")
    print(f"self-test time {time.time() - t_start:.1f} s; FAIL {len(ck.fails)}, SKIP {len(ck.skips)}")
    print("verdict:", ("ALL_EXPECTATIONS_MET" + (f" (with {len(ck.skips)} SKIP, not passed)" if ck.skips else ""))
          if not ck.fails and all_neg else "FAILED: " + "; ".join(ck.fails))
    return 0 if (not ck.fails and all_neg) else 1


def main(argv):
    import argparse
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[1])
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--monodromy")
    ap.add_argument("--spec")
    ap.add_argument("--out")
    a = ap.parse_args(argv)
    if a.self_test:
        return self_test()
    if not (a.monodromy and a.spec and a.out):
        ap.error("--monodromy, --spec and --out are required (or --self-test)")
    return run(a.monodromy, a.spec, a.out)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
