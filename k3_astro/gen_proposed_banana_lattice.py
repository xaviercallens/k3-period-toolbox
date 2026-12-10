#!/usr/bin/env python3
"""
gen_proposed_banana_lattice.py — piste B (2026-12-09): writes k3_astro/PROPOSED_BANANA_LATTICE.lean from the certificates.

Every matrix in the Lean file is read from K3_ASTRO_BANANA_SECOND_PATH.json (the independent path: certified balls on the
order-3 operator), K3_ASTRO_BANANA_AUDIT.json (the intertwiner to the model), and the model functions; each identity is
asserted here in exact arithmetic before the file is written. All Lean matrices are over ℤ (the rational intertwiner is
cleared of denominators, which preserves the intertwining relations).

The file contains `def … : Prop` PROPOSALS only (no theorem, no sorry, no axiom): the owner validates before anything
moves to Statements.lean.  Usage: python3 k3_astro/gen_proposed_banana_lattice.py [--check]

Generated-by: Claude Opus 5.5 | Verified-by: assertions in this file | Reviewed-by: T0 N
"""
import importlib.util
import json
import os
import sys
from fractions import Fraction as Fr
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "PROPOSED_BANANA_LATTICE.lean")


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, file))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


olm = load("olm", "check_k3_astro_orbit_lattice_model.py")
N6 = 6


def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def tp(A):
    return [[A[j][i] for j in range(3)] for i in range(3)]


def ints(M):
    assert all(Fr(x).denominator == 1 for r in M for x in r), M
    return [[int(Fr(x)) for x in r] for r in M]


def lean(M):
    return "!![" + "; ".join(", ".join(str(v) for v in row) for row in M) + "]"


def neg(M):
    return [[-x for x in r] for r in M]


def main():
    sp = json.load(open(os.path.join(HERE, "certificates", "K3_ASTRO_BANANA_SECOND_PATH.json")))
    au = json.load(open(os.path.join(HERE, "certificates", "K3_ASTRO_BANANA_AUDIT.json")))
    model = json.load(open(os.path.join(HERE, "certificates", "K3_ASTRO_ORBIT_LATTICE_MODEL.json")))
    assert sp["verdict"] == "ALL_EXPECTATIONS_MET" and au["verdict"] == "ALL_EXPECTATIONS_MET"
    assert sp["orbit_lattice_basis_orbit_coordinates"] == [["1", "0", "0"], ["0", "1", "0"], ["0", "0", "1"]]
    R0, R4, R16 = (ints(sp["R_orbit_basis"][k]) for k in ("0", "4", "16"))
    Q = ints(sp["invariant_form_orbit_basis"])
    S = ints([[sp["u_splitting"]["P_columns_f_e_w"][j][i] for j in range(3)] for i in range(3)])
    I3 = [[int(i == j) for j in range(3)] for i in range(3)]
    sub = lambda A, B: [[A[i][j] - B[i][j] for j in range(3)] for i in range(3)]
    # recognised monodromy: relations
    assert mm(R4, R4) == I3 and mm(R16, R16) == I3
    N0 = sub(R0, I3)
    assert mm(mm(N0, N0), N0) == [[0] * 3] * 3 and mm(N0, N0) != [[0] * 3] * 3
    order = sp["maximally_unipotent_products"][0]                       # e.g. ['0','4','16'] = loop 0, then 4, then 16
    Rk = {"0": R0, "4": R4, "16": R16}
    Pinf = I3
    for k in order:
        Pinf = mm(Rk[k], Pinf)                                          # composition: later loops act on the left
    Ninf = sub(Pinf, I3)
    assert mm(mm(Ninf, Ninf), Ninf) == [[0] * 3] * 3 and mm(Ninf, Ninf) != [[0] * 3] * 3
    for R in (R0, R4, R16):
        assert mm(mm(tp(R), Q), R) == Q
    target24 = [[0, 1, 0], [1, 0, 0], [0, 0, 24]]
    assert mm(mm(tp(S), Q), S) == target24 and abs(olm.det3(S)) == 1
    # intertwiner to the model (path 2), denominators cleared
    p2 = au["paths"]["path2_ore_algebra_order3"]
    P = [[Fr(x) for x in r] for r in p2["P"]]
    den = 1
    for r in P:
        for x in r:
            den = den * x.denominator // gcd(den, x.denominator)
    Pz = ints([[x * den for x in r] for r in P])
    e1 = tuple(map(tuple, p2["e1"]))
    e2 = tuple(map(tuple, p2["e2"]))
    s = 1 if "^-1" not in p2["cusp_generator"] else None
    M_e1, M_e2 = (ints(olm.form_action(e, N6)) for e in (e1, e2))
    # which model element corresponds to which loop: read from the audit's search (R16 ~ e1, R4 ~ e2 up to sign)
    assert mm(Pz, R16) == mm(neg(M_e1), Pz), "P R16 = -M(e1) P"
    assert mm(Pz, R4) == mm(neg(M_e2), Pz), "P R4 = -M(e2) P"
    Tp, Tm = ints(olm.form_action(((1, 1), (0, 1)), N6)), ints(olm.form_action(((1, -1), (0, 1)), N6))
    if mm(Pz, Pinf) == mm(Tp, Pz):
        Mcusp, cusp_name = Tp, "τ ↦ τ + 1"
    else:
        Pinf_inv = ints(olm.mat_inv3(Pinf))
        if mm(Pz, Pinf_inv) == mm(Tp, Pz):
            Pinf, Mcusp, cusp_name = Pinf_inv, Tp, "τ ↦ τ + 1"
        else:
            assert mm(Pz, Pinf) == mm(Tm, Pz)
            Mcusp, cusp_name = Tm, "τ ↦ τ − 1"
    assert mm(Pz, Pinf) == mm(Mcusp, Pz)
    gT = [[olm.bil(u, v, N6) for v in ((1, 0, 0), (0, 1, 0), (0, 0, 1))] for u in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    for M in (M_e1, M_e2, Mcusp):
        assert mm(mm(tp(M), gT), M) == gT
    # index-4 embedding: the image of the orbit lattice (the whole Z^3 here) under P, rescaled into T, is a lattice
    # whose basis matrix has |det| 4; it equals the z = 0 or z = oo sublattice of the audit
    Lzoo = [[Fr(x) for x in v] for v in p2["per_cusp"]["z=oo (t=0)"]["lattice_in_T_xyz"]]
    Bzoo = ints([[Lzoo[j][i] for j in range(3)] for i in range(3)])
    assert abs(olm.det3(Bzoo)) == 4
    # P maps Z^3 onto c * Lzoo for a rational c: find c from the columns of P (in units of Bzoo)
    X = mm(olm.mat_inv3(Bzoo), [[Fr(x) for x in r] for r in P])
    cden = 1
    for r in X:
        for x in r:
            cden = cden * Fr(x).denominator // gcd(cden, Fr(x).denominator)
    Xi = ints([[x * cden for x in r] for r in X])
    g = 0
    for r in Xi:
        for x in r:
            g = gcd(g, abs(x))
    U = [[x // g for x in r] for r in Xi]
    assert abs(olm.det3(U)) == 1, "P carries the orbit lattice onto a multiple of the z = oo sublattice"
    Gres = mm(mm(tp(Bzoo), gT), Bzoo)
    assert all(x % 2 == 0 for r in Gres for x in r)
    G24 = [[x // 2 for x in r] for r in Gres]
    assert abs(olm.det3(G24)) == 24
    Rbad = [row[:] for row in R4]
    Rbad[0][2] += 1
    assert mm(mm(tp(Rbad), Q), Rbad) != Q
    cscale = Fr(cden, g)

    txt = f'''/-
  k3_astro/PROPOSED_BANANA_LATTICE.lean — GENERATED by k3_astro/gen_proposed_banana_lattice.py; do not edit by hand.
  ════════════════════════════════════════════════════════════════════════════════

  PISTE B (2026-12-09). DRAFT — NOT VALIDATED, NOT FROZEN. `Statements.lean` is not touched.
  Integer-matrix statements behind k3_astro/BANANA_LATTICE_AUDIT.md: the recognised monodromy of the banana operator
  (Bloch–Kerr–Vanhove arXiv:1406.2664 eq. (2.2.2); second, independent path: certified balls with ore_algebra), its
  invariant form, the explicit change of basis to U ⊕ ⟨24⟩, the intertwining with Γ₀(6)+3 acting on T = U ⊕ ⟨12⟩
  (Duhr arXiv:2502.15325 eq. (5.7), Tier L), and the index-4 embedding with form divisible by 2.

  Every matrix is read from k3_astro/certificates/ (K3_ASTRO_BANANA_SECOND_PATH.json, K3_ASTRO_BANANA_AUDIT.json) and
  re-checked by the generator in exact arithmetic; none is typed. Basis on the operator side: the orbit basis
  (f, M₄ f, M₁₆ f), f fixed by the loop around t = 0; in this basis the monodromy is integral.

  What these would certify once validated and proved: the ARITHMETIC of these matrices. Not in Lean: that they ARE the
  monodromy of the operator (recognition inside certified balls, Python/Sage), that the three model elements generate
  Γ₀(6)+3 (explicit words, Python), that T is the transcendental lattice (Duhr, Tier L).

  `def … : Prop` only: no theorem, no `sorry`, no `axiom`.
  Generated-by: Claude Opus 5.5 | Verified-by: lake env lean (typing) | Reviewed-by: T0 N
  ════════════════════════════════════════════════════════════════════════════════
-/

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace K3Astro.Proposed.BananaLattice

open Matrix

/-- Recognised monodromy around t = 0 (MUM point), orbit basis. -/
def R0 : Matrix (Fin 3) (Fin 3) ℤ := {lean(R0)}
/-- Recognised monodromy around t = 4 (a reflection). -/
def R4 : Matrix (Fin 3) (Fin 3) ℤ := {lean(R4)}
/-- Recognised monodromy around t = 16 (a reflection). -/
def R16 : Matrix (Fin 3) (Fin 3) ℤ := {lean(R16)}
/-- Loop around t = ∞ (z = 0), the second MUM point: the product of the three loops in the order {order} (or its inverse,
    as the generator found), written out. -/
def Rinf : Matrix (Fin 3) (Fin 3) ℤ := {lean(ints(Pinf))}
/-- The invariant symmetric bilinear form, orbit basis (unique up to scale; signature (2,1), det −24). -/
def formQ : Matrix (Fin 3) (Fin 3) ℤ := {lean(Q)}
/-- Unimodular change of basis (columns f, e, w) splitting `formQ` as U ⊕ ⟨24⟩. -/
def splitQ : Matrix (Fin 3) (Fin 3) ℤ := {lean(S)}

/-- Model of T = U ⊕ ⟨12⟩ (binary forms 6x·X² + 12z·XY + y·Y², norm 12z² − 2xy). -/
def gramT : Matrix (Fin 3) (Fin 3) ℤ := {lean(gT)}
/-- Model action of {cusp_name} on T. -/
def actCusp : Matrix (Fin 3) (Fin 3) ℤ := {lean(Mcusp)}
/-- Model action of the W₃-type involution e₁ = {[list(r) for r in e1]} on T. -/
def actE1 : Matrix (Fin 3) (Fin 3) ℤ := {lean(M_e1)}
/-- Model action of the W₃-type involution e₂ = {[list(r) for r in e2]} on T. -/
def actE2 : Matrix (Fin 3) (Fin 3) ℤ := {lean(M_e2)}
/-- The intertwiner (operator side → T), denominators cleared (factor {den}). -/
def interP : Matrix (Fin 3) (Fin 3) ℤ := {lean(Pz)}
/-- The sublattice of T reached from the orbit lattice (columns; |det| = 4). -/
def subL : Matrix (Fin 3) (Fin 3) ℤ := {lean(Bzoo)}
/-- `interP` in the basis of `subL`, divided by {g} (a unimodular matrix: `interP` maps ℤ³ onto {g}·subL·ℤ³). -/
def interInSub : Matrix (Fin 3) (Fin 3) ℤ := {lean(U)}
/-- Half of the form of T restricted to `subL`. -/
def gramSub : Matrix (Fin 3) (Fin 3) ℤ := {lean(G24)}
/-- Negative control: R4 with one entry changed. -/
def R4bad : Matrix (Fin 3) (Fin 3) ℤ := {lean(Rbad)}

/-- PROPOSED PB-1: the recognised matrices satisfy the monodromy relations: R4, R16 involutions; R0 and Rinf maximally
    unipotent (cube of (R − 1) zero, square not zero). -/
def Statement_monodromy_relations : Prop :=
  R4 * R4 = 1 ∧ R16 * R16 = 1 ∧ (R0 - 1) ^ 3 = 0 ∧ (R0 - 1) ^ 2 ≠ 0 ∧ (Rinf - 1) ^ 3 = 0 ∧ (Rinf - 1) ^ 2 ≠ 0

/-- PROPOSED PB-2: the bilinear form `formQ` is invariant under the three generators. -/
def Statement_form_invariant : Prop :=
  R0ᵀ * formQ * R0 = formQ ∧ R4ᵀ * formQ * R4 = formQ ∧ R16ᵀ * formQ * R16 = formQ

/-- PROPOSED PB-3: integral change of basis to U ⊕ ⟨24⟩. -/
def Statement_split_U24 : Prop :=
  splitQᵀ * formQ * splitQ = {lean(target24)} ∧ splitQ.det = {olm.det3(S)}

/-- PROPOSED PB-4: the intertwiner conjugates the monodromy to Γ₀(6)+3 acting on T (reflections up to the central −1). -/
def Statement_intertwining : Prop :=
  interP * Rinf = actCusp * interP ∧ interP * R16 = -(actE1 * interP) ∧ interP * R4 = -(actE2 * interP) ∧
  actE1ᵀ * gramT * actE1 = gramT ∧ actE2ᵀ * gramT * actE2 = gramT ∧ actCuspᵀ * gramT * actCusp = gramT

/-- PROPOSED PB-5: the image of the orbit lattice is {g}·subL, subL has index 4 in T, and the form of T on subL is twice
    `gramSub`, of determinant −24 (i.e. 2·(U ⊕ ⟨24⟩) up to isometry). -/
def Statement_index_four : Prop :=
  interP = ({g} : ℤ) • (subL * interInSub) ∧ interInSub.det = {olm.det3(U)} ∧ subL.det = {olm.det3(Bzoo)} ∧
  subLᵀ * gramT * subL = (2 : ℤ) • gramSub ∧ gramSub.det = {olm.det3(G24)}

/-- PROPOSED PB-N (negative control): a matrix that does not preserve the form — R4 with one entry changed. -/
def Statement_negative_form : Prop := R4badᵀ * formQ * R4bad ≠ formQ

end K3Astro.Proposed.BananaLattice
'''
    if "--check" in sys.argv:
        ok = os.path.exists(OUT) and open(OUT).read() == txt
        print("up to date" if ok else "OUT OF DATE")
        return 0 if ok else 1
    open(OUT, "w").write(txt)
    print("written", OUT, "| P denominators cleared by", den, "| image = (", cscale, ")^-1-scaled sublattice")
    return 0


if __name__ == "__main__":
    sys.exit(main())
