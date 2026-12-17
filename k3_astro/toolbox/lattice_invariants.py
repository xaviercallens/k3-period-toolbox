#!/usr/bin/env python3
"""Certified exact-arithmetic Gram-matrix lattice invariant & integer isometry verifier (`k3_astro/toolbox/`).

Respects all isolation and determinism rules of `k3_astro/toolbox/DESIGN.md` §0.1:
  - Pure Python exact arithmetic (`fractions.Fraction` and `int` only — ZERO floating-point math).
  - Never reads or writes outside `--out DIR` (enforced via `common.guard_out`).
  - Deterministic canonical JSON certificates (`common.dump_json`).

Provides:
  1. `is_symmetric_even_gram(gram)` — exact symmetry & even-lattice (`G[i][i] % 2 == 0`) check.
  2. `exact_det(mat)` — exact integer determinant via `Fraction` Gaussian elimination.
  3. `exact_signature(gram)` — exact Sylvester signature `(n_pos, n_neg, n_zero)` via rational congruence `P^T G P = D`
     (including off-diagonal hyperbolic pivoting for zero diagonal entries like `U = [[0, 1], [1, 0]]`).
  4. `smith_invariant_factors(mat)` — exact Smith Normal Form positive diagonal invariant factors `[d_1, ..., d_r]`
     of the discriminant group `A_L = L* / L` (`|A_L| = |det(G)| = prod d_i`).
  5. `verify_integer_isometry(g1, g2, p)` — certifies `|det(P)| == 1` and `P^T G_1 P == G_2` over `Z`.
  6. `detect_hyperbolic_u_split(gram)` — verifies an explicit `U = [[0,1],[1,0]]` direct summand in leading 2x2 block
     and extracts its exact orthogonal complement Gram matrix.

CLI:
  python3 k3_astro/toolbox/lattice_invariants.py --self-test
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import math
from pathlib import Path
import sys
import tempfile
from typing import Any, Sequence

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import common  # noqa: E402


def _validate_square_int_matrix(mat: Sequence[Sequence[int]], name: str = "matrix") -> list[list[int]]:
    if not mat:
        raise ValueError(f"{name} must be non-empty")
    n = len(mat)
    out: list[list[int]] = []
    for row in mat:
        if len(row) != n:
            raise ValueError(f"{name} must be square ({n}x{n})")
        out.append([int(x) for x in row])
    return out


def is_symmetric_even_gram(gram: Sequence[Sequence[int]]) -> tuple[bool, bool]:
    """Return `(is_symmetric, is_even)` for an integer square Gram matrix."""
    g = _validate_square_int_matrix(gram, "gram")
    n = len(g)
    is_sym = all(g[i][j] == g[j][i] for i in range(n) for j in range(i + 1, n))
    is_even = is_sym and all(g[i][i] % 2 == 0 for i in range(n))
    return is_sym, is_even


def exact_det(mat: Sequence[Sequence[int]]) -> int:
    """Exact integer determinant via rational Gaussian elimination (zero floating-point)."""
    g = _validate_square_int_matrix(mat, "mat")
    n = len(g)
    a = [[Fraction(x) for x in row] for row in g]
    sign = 1
    det_val = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if a[r][col] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            sign = -sign
        pv = a[col][col]
        det_val *= pv
        for r in range(col + 1, n):
            if a[r][col] != 0:
                fac = a[r][col] / pv
                for c in range(col, n):
                    a[r][c] -= fac * a[col][c]
    det_val *= sign
    assert det_val.denominator == 1
    return int(det_val.numerator)


def exact_signature(gram: Sequence[Sequence[int]]) -> tuple[int, int, int]:
    """Exact Sylvester signature `(n_pos, n_neg, n_zero)` via exact rational congruence `P^T G P = D`."""
    g = _validate_square_int_matrix(gram, "gram")
    is_sym, _ = is_symmetric_even_gram(g)
    if not is_sym:
        raise ValueError("Gram matrix must be symmetric for signature computation")
    n = len(g)
    a = [[Fraction(x) for x in row] for row in g]
    i = 0
    while i < n:
        # 1. If a[i][i] == 0, search for a nonzero diagonal entry k > i and swap
        if a[i][i] == 0:
            swap_k = None
            for k in range(i + 1, n):
                if a[k][k] != 0:
                    swap_k = k
                    break
            if swap_k is not None:
                a[i], a[swap_k] = a[swap_k], a[i]
                for r in range(n):
                    a[r][i], a[r][swap_k] = a[r][swap_k], a[r][i]
            else:
                # Search for nonzero off-diagonal entry a[i][k] (k > i) and perform congruence row_i += row_k, col_i += col_k
                off_k = None
                for k in range(i + 1, n):
                    if a[i][k] != 0:
                        off_k = k
                        break
                if off_k is None:
                    i += 1
                    continue
                for c in range(n):
                    a[i][c] += a[off_k][c]
                for r in range(n):
                    a[r][i] += a[r][off_k]
        # 2. Eliminate off-diagonal entries in row/col i symmetrically
        piv = a[i][i]
        for k in range(i + 1, n):
            if a[k][i] != 0:
                fac = a[k][i] / piv
                for c in range(i, n):
                    a[k][c] -= fac * a[i][c]
                for r in range(i, n):
                    a[r][k] -= fac * a[r][i]
        i += 1

    n_pos = sum(1 for k in range(n) if a[k][k] > 0)
    n_neg = sum(1 for k in range(n) if a[k][k] < 0)
    n_zero = sum(1 for k in range(n) if a[k][k] == 0)
    return (n_pos, n_neg, n_zero)


def smith_invariant_factors(mat: Sequence[Sequence[int]]) -> list[int]:
    """Exact positive Smith Normal Form diagonal invariant factors `[d_1, ..., d_r]` (`d_i | d_{i+1}`)."""
    g = _validate_square_int_matrix(mat, "mat")
    n = len(g)
    a = [row[:] for row in g]

    def _swap_rows(r1: int, r2: int) -> None:
        if r1 != r2:
            a[r1], a[r2] = a[r2], a[r1]

    def _swap_cols(c1: int, c2: int) -> None:
        if c1 != c2:
            for r in range(n):
                a[r][c1], a[r][c2] = a[r][c2], a[r][c1]

    for k in range(n):
        while True:
            # Find smallest nonzero |a[r][c]| in submatrix [k:, k:]
            best = None
            for r in range(k, n):
                for c in range(k, n):
                    val = abs(a[r][c])
                    if val > 0 and (best is None or val < best[0]):
                        best = (val, r, c)
            if best is None:
                break
            _, pr, pc = best
            _swap_rows(k, pr)
            _swap_cols(k, pc)
            if a[k][k] < 0:
                for c in range(k, n):
                    a[k][c] = -a[k][c]
            piv = a[k][k]

            # Reduce row k and column k using Euclidean division
            changed = False
            for r in range(k + 1, n):
                if a[r][k] != 0:
                    q = a[r][k] // piv
                    for c in range(k, n):
                        a[r][c] -= q * a[k][c]
                    if a[r][k] != 0:
                        changed = True
            if changed:
                continue

            for c in range(k + 1, n):
                if a[k][c] != 0:
                    q = a[k][c] // piv
                    for r in range(k, n):
                        a[r][c] -= q * a[r][k]
                    if a[k][c] != 0:
                        changed = True
            if changed:
                continue

            # Ensure piv divides every remaining entry in submatrix [k+1:, k+1:]
            bad_pos = None
            for r in range(k + 1, n):
                for c in range(k + 1, n):
                    if a[r][c] % piv != 0:
                        bad_pos = (r, c)
                        break
                if bad_pos is not None:
                    break
            if bad_pos is not None:
                br, _ = bad_pos
                for c in range(k, n):
                    a[k][c] += a[br][c]
                continue
            break

    return [abs(a[k][k]) for k in range(n) if a[k][k] != 0]


def verify_integer_isometry(
    g1: Sequence[Sequence[int]],
    g2: Sequence[Sequence[int]],
    p: Sequence[Sequence[int]],
) -> bool:
    """Certify `P in GL(n, Z)` (`|det(P)| == 1`) and `P^T G_1 P == G_2` exactly over integers."""
    m1 = _validate_square_int_matrix(g1, "g1")
    m2 = _validate_square_int_matrix(g2, "g2")
    mp = _validate_square_int_matrix(p, "p")
    n = len(m1)
    if len(m2) != n or len(mp) != n:
        return False
    if abs(exact_det(mp)) != 1:
        return False
    # Compute temp = G1 @ P, then res = P^T @ temp
    tmp = [[sum(m1[i][k] * mp[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    res = [[sum(mp[k][i] * tmp[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    return res == m2


def detect_hyperbolic_u_split(gram: Sequence[Sequence[int]]) -> dict[str, Any]:
    """Check if the leading 2x2 block is `U = [[0,1],[1,0]]` and compute exact orthogonal complement Gram."""
    g = _validate_square_int_matrix(gram, "gram")
    is_sym, is_even = is_symmetric_even_gram(g)
    n = len(g)
    if not is_sym or n < 2:
        return {"has_leading_u": False, "complement_gram": None}
    if g[0][0] != 0 or g[1][1] != 0 or g[0][1] != 1 or g[1][0] != 1:
        return {"has_leading_u": False, "complement_gram": None}
    # For v_k (k >= 2), orthogonal projection away from U = span(e0, e1) is:
    # v_k' = v_k - <v_k, e1> e0 - <v_k, e0> e1  (exact integer vector since U is unimodular!)
    # => <v_i', v_j'> = g[i][j] - g[i][1]*g[j][0] - g[i][0]*g[j][1]
    comp = [
        [g[i][j] - g[i][1] * g[j][0] - g[i][0] * g[j][1] for j in range(2, n)]
        for i in range(2, n)
    ]
    return {
        "has_leading_u": True,
        "is_even": is_even,
        "complement_rank": len(comp),
        "complement_gram": comp,
        "complement_det": exact_det(comp) if comp else 1,
        "complement_signature": list(exact_signature(comp)) if comp else [0, 0, 0],
    }


def certify_lattice_invariants(name: str, gram: Sequence[Sequence[int]], out_dir: Path) -> Path:
    """Compute exact invariants and write deterministic JSON certificate strictly inside guarded `out_dir`."""
    common.guard_out(str(out_dir))
    g = _validate_square_int_matrix(gram, "gram")
    is_sym, is_even = is_symmetric_even_gram(g)
    if not is_sym:
        raise ValueError("Cannot certify non-symmetric Gram matrix")
    det_v = exact_det(g)
    sig = exact_signature(g)
    snf = smith_invariant_factors(g)
    disc_order = 1
    for d in snf:
        disc_order *= d
    cert = {
        "schema": "k3_toolbox.lattice_invariants/1",
        "name": name,
        "rank": len(g),
        "is_symmetric": is_sym,
        "is_even": is_even,
        "determinant": det_v,
        "is_unimodular": abs(det_v) == 1,
        "signature": {"pos": sig[0], "neg": sig[1], "zero": sig[2]},
        "discriminant_group_invariants": snf,
        "discriminant_group_order": disc_order,
        "det_matches_snf_product": (abs(det_v) == disc_order) if sig[2] == 0 else (det_v == 0),
        "hyperbolic_u_split": detect_hyperbolic_u_split(g),
    }
    out_path = out_dir / f"TBX_{name.upper()}_INVARIANTS.json"
    common.dump_json(cert, str(out_path))
    return out_path


def _self_test() -> int:
    u_mat = [[0, 1], [1, 0]]
    a2_mat = [[2, -1], [-1, 2]]
    u_plus_m2 = [[0, 1, 0], [1, 0, 0], [0, 0, -2]]
    assert is_symmetric_even_gram(u_mat) == (True, True)
    assert exact_det(u_mat) == -1
    assert exact_det(a2_mat) == 3
    assert exact_signature(u_mat) == (1, 1, 0)
    assert exact_signature(a2_mat) == (2, 0, 0)
    assert exact_signature(u_plus_m2) == (1, 2, 0)
    assert smith_invariant_factors(a2_mat) == [1, 3]
    assert verify_integer_isometry(u_mat, u_mat, [[0, 1], [1, 0]]) is True
    assert verify_integer_isometry(u_mat, a2_mat, [[1, 0], [0, 1]]) is False

    # Verify deterministic certificate write inside fresh tempdir
    td = Path(tempfile.mkdtemp(prefix="tbx_lat_inv_"))
    try:
        out_p = certify_lattice_invariants("u_plus_m2", u_plus_m2, td)
        assert out_p.is_file()
        cert = common.json.loads(out_p.read_text(encoding="utf-8"))
        assert cert["det_matches_snf_product"] is True
        assert cert["hyperbolic_u_split"]["complement_gram"] == [[-2]]
    finally:
        import shutil
        shutil.rmtree(td, ignore_errors=True)
    print("LATTICE_INVARIANTS_SELF_TEST_PASS")
    return 0


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        raise SystemExit(_self_test())
