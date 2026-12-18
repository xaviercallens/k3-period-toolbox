"""Comprehensive pytest & negative-control suite for `k3_astro/toolbox/lattice_invariants.py`."""

from __future__ import annotations

import json
from pathlib import Path
import sys

import pytest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import common  # noqa: E402
from lattice_invariants import (  # noqa: E402
    certify_lattice_invariants,
    detect_hyperbolic_u_split,
    exact_det,
    exact_signature,
    is_symmetric_even_gram,
    smith_invariant_factors,
    verify_integer_isometry,
)

# Classical negative-definite E8(-1) Cartan lattice (even unimodular, sig (0, 8, 0), det = +1)
E8_NEG = [
    [-2, 1, 0, 0, 0, 0, 0, 0],
    [1, -2, 1, 0, 0, 0, 0, 0],
    [0, 1, -2, 1, 0, 0, 0, 1],
    [0, 0, 1, -2, 1, 0, 0, 0],
    [0, 0, 0, 1, -2, 1, 0, 0],
    [0, 0, 0, 0, 1, -2, 1, 0],
    [0, 0, 0, 0, 0, 1, -2, 0],
    [0, 0, 1, 0, 0, 0, 0, -2],
]


def test_even_unimodular_e8_neg_and_k3_building_blocks() -> None:
    assert is_symmetric_even_gram(E8_NEG) == (True, True)
    assert exact_det(E8_NEG) == 1
    assert exact_signature(E8_NEG) == (0, 8, 0)
    assert smith_invariant_factors(E8_NEG) == [1] * 8

    # K3 transcendental building block U (+) <2> (+) <2> (rank 4, sig (3,1,0) or U (+) <-2> (+) <-2>)
    u_a2 = [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 2, -1], [0, 0, -1, 2]]
    assert exact_det(u_a2) == -3
    assert exact_signature(u_a2) == (3, 1, 0)
    assert smith_invariant_factors(u_a2) == [1, 1, 1, 3]


def test_u_splitting_with_nontrivial_basis_mixing_and_isometry_certificate() -> None:
    # Start from U (+) <-4> and apply unimodular basis shear P that mixes e0, e1 into e2
    g_diag = [[0, 1, 0], [1, 0, 0], [0, 0, -4]]
    p_shear = [[1, 0, 2], [0, 1, -1], [0, 0, 1]]
    # g_mixed = P^T @ g_diag @ P
    tmp = [[sum(g_diag[i][k] * p_shear[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    g_mixed = [[sum(p_shear[k][i] * tmp[k][j] for k in range(3)) for j in range(3)] for i in range(3)]

    assert verify_integer_isometry(g_diag, g_mixed, p_shear) is True
    assert exact_signature(g_mixed) == (1, 2, 0)
    split = detect_hyperbolic_u_split(g_mixed)
    assert split["has_leading_u"] is True
    assert split["complement_gram"] == [[-4]]
    assert split["complement_det"] == -4

    # Negative control: non-unimodular scaling det=4 must NOT be accepted as integer isometry
    assert verify_integer_isometry([[0, 1], [1, 0]], [[0, 4], [4, 0]], [[2, 0], [0, 2]]) is False


def test_deterministic_certificate_and_guard_out_negative_controls(tmp_path: Path) -> None:
    cert_path = certify_lattice_invariants("e8_neg", E8_NEG, tmp_path)
    c1 = cert_path.read_text(encoding="utf-8")
    cert_path2 = certify_lattice_invariants("e8_neg", E8_NEG, tmp_path)
    c2 = cert_path2.read_text(encoding="utf-8")
    assert c1 == c2  # Byte-identical deterministic certificate
    parsed = json.loads(c1)
    assert parsed["is_unimodular"] is True
    assert parsed["det_matches_snf_product"] is True

    # Negative control (DESIGN.md §0.1): guard_out MUST refuse writing into k3_astro/certificates or repo root
    with pytest.raises(SystemExit) as exc1:
        certify_lattice_invariants("forbidden", [[0, 1], [1, 0]], Path(common.CERTIFICATES))
    assert exc1.value.code == 2
    with pytest.raises(SystemExit) as exc2:
        certify_lattice_invariants("forbidden", [[0, 1], [1, 0]], Path(common.REPO_ROOT))
    assert exc2.value.code == 2
