#!/usr/bin/env python3
"""
gen_proposed_apery_lattice.py — target no. 2 (Apéry), Lean step: writes k3_astro/PROPOSED_APERY_LATTICE.lean from the certificates.

Inputs: K3_ASTRO_APERY_MONODROMY.json (certified-ball recognition, independent/apery_monodromy.sage) and K3_ASTRO_APERY_LATTICE.json
(intertwiner to Γ0(6)+6 acting on T = U ⊕ ⟨12⟩, check_k3_astro_apery_lattice.py). The recognised monodromy is rational in the orbit
basis; it is rewritten in a Z-basis of the orbit lattice (the HNF basis of the certificate), where it is integral. Every identity is
asserted here in exact arithmetic before the file is written; no matrix is typed by hand.

The file contains `def … : Prop` PROPOSALS only (no theorem, no sorry, no axiom): the owner validates before anything moves to
Statements.lean.  Usage: python3 k3_astro/gen_proposed_apery_lattice.py [--check]

Generated-by: Claude Opus 5.5 | Verified-by: assertions in this file | Reviewed-by: T0 N
"""
import importlib.util
import json
import os
import sys
from fractions import Fraction as Fr
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "PROPOSED_APERY_LATTICE.lean")
N6 = 6


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, file))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


olm = load("olm", "check_k3_astro_orbit_lattice_model.py")
au = load("au", "check_k3_astro_banana_audit.py")


def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def tp(A):
    return [[A[j][i] for j in range(3)] for i in range(3)]


def sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(3)] for i in range(3)]


def neg(M):
    return [[-x for x in r] for r in M]


def ints(M):
    assert all(Fr(x).denominator == 1 for r in M for x in r), M
    return [[int(Fr(x)) for x in r] for r in M]


def lean(M):
    return "!![" + "; ".join(", ".join(str(v) for v in row) for row in M) + "]"


def main():
    mo = json.load(open(os.path.join(HERE, "certificates", "K3_ASTRO_APERY_MONODROMY.json")))
    la = json.load(open(os.path.join(HERE, "certificates", "K3_ASTRO_APERY_LATTICE.json")))
    assert mo["verdict"] == "ALL_EXPECTATIONS_MET" and la["verdict"] == "ALL_EXPECTATIONS_MET"
    F = lambda M: [[Fr(x) for x in r] for r in M]
    R = {k: F(v) for k, v in mo["R_orbit_basis"].items()}
    Qo = F(mo["invariant_form_orbit_basis"])
    I3 = [[int(i == j) for j in range(3)] for i in range(3)]
    Z3 = [[0] * 3 for _ in range(3)]
    # Z-basis of the orbit lattice (rows -> columns of B); must be the certificate's
    f = au.kernel_vec([[R["0"][i][j] - I3[i][j] for j in range(3)] for i in range(3)])
    L = au.orbit_lattice([R["0"], R["zm"], R["zp"]], f)
    assert [[str(x) for x in v] for v in L] == mo["orbit_lattice_basis"]
    B = tp(L)
    Bi = olm.mat_inv3(B)
    A0, Am, Ap = (ints(mm(mm(Bi, R[k]), B)) for k in ("0", "zm", "zp"))
    # relations
    assert mm(Am, Am) == I3 and mm(Ap, Ap) == I3 and olm.det3(Am) == -1 and olm.det3(Ap) == -1
    N0 = sub(A0, I3)
    assert mm(mm(N0, N0), N0) == Z3 and mm(N0, N0) != Z3
    order = mo["maximally_unipotent_products"][0]            # ['0','zm','zp']: loop 0 first, later loops on the left
    Ak = {"0": A0, "zm": Am, "zp": Ap}
    Pinf = I3
    for k in order:
        Pinf = mm(Ak[k], Pinf)
    Ninf = sub(Pinf, I3)
    assert mm(mm(Ninf, Ninf), Ninf) == Z3 and mm(Ninf, Ninf) != Z3
    # invariant form in the lattice basis, primitive
    Qb = mm(mm(tp(B), Qo), B)
    c = 0
    for r in Qb:
        for x in r:
            assert Fr(x).denominator == 1
            c = gcd(c, abs(int(x)))
    Q = [[int(x) // c for x in r] for r in Qb]
    assert Q == ints(F(mo["orbit_lattice_primitive_gram"])) and olm.det3(Q) == -12
    for A in (A0, Am, Ap):
        assert mm(mm(tp(A), Q), A) == Q
    # intertwiner to the model, in the lattice basis, scaled to be integral and primitive
    P = F(la["link"]["P"])
    PB = mm(P, B)
    den = 1
    for r in PB:
        for x in r:
            den = den * Fr(x).denominator // gcd(den, Fr(x).denominator)
    Pz = ints([[x * den for x in r] for r in PB])
    g = 0
    for r in Pz:
        for x in r:
            g = gcd(g, abs(x))
    Pz = [[x // g for x in r] for r in Pz]
    assert abs(olm.det3(Pz)) == 1, "index 1: the orbit lattice is carried onto all of T"
    gT = [[olm.bil(u, v, N6) for v in ((1, 0, 0), (0, 1, 0), (0, 0, 1))] for u in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    # P is an isometry up to a rational scale: Pzᵀ gT Pz = k Q
    Gp = mm(mm(tp(Pz), gT), Pz)
    kf = Fr(Gp[0][0], Q[0][0]) if Q[0][0] else None
    assert kf is not None and all(Fr(Gp[i][j]) == kf * Q[i][j] for i in range(3) for j in range(3))
    assert kf.denominator == 1
    kq = int(kf)
    s = la["link"]["s"]
    e1 = tuple(map(tuple, la["link"]["e1"]))
    e2 = tuple(map(tuple, la["link"]["e2"]))
    for e in (e1, e2):
        assert olm.det2(e) == 6 and e[1][0] % 6 == 0 and e[0][0] % 6 == 0 and e[1][1] % 6 == 0, "W6-type"
    M1, M2 = (ints(olm.form_action(e, N6)) for e in (e1, e2))
    Tc = ints(olm.form_action(((1, s), (0, 1)), N6))
    assert mm(Pz, A0) == mm(Tc, Pz)
    sg1 = 1 if mm(Pz, Am) == mm(M1, Pz) else -1
    assert mm(Pz, Am) == mm(M1 if sg1 == 1 else neg(M1), Pz)
    sg2 = 1 if mm(Pz, Ap) == mm(M2, Pz) else -1
    assert mm(Pz, Ap) == mm(M2 if sg2 == 1 else neg(M2), Pz)
    for M in (M1, M2, Tc):
        assert mm(mm(tp(M), gT), M) == gT
    # explicit splitting U ⊕ ⟨12⟩ of T (certificate), Y² as isotropic vector
    perm = [[0, 1, 0], [1, 0, 0], [0, 0, 1]]
    Gperm = mm(mm(tp(perm), gT), perm)
    S = [[la["splitting"]["base_change_columns_f_e_w"][j][i] for j in range(3)] for i in range(3)]
    target12 = [[0, 1, 0], [1, 0, 0], [0, 0, 12]]
    if mm(mm(tp(S), Gperm), S) != target12:
        S = tp(S)
    assert mm(mm(tp(S), Gperm), S) == target12 and abs(olm.det3(S)) == 1
    PS = mm(perm, S)                                         # columns: the splitting basis, in T coordinates
    assert mm(mm(tp(PS), gT), PS) == target12
    # negative controls
    Abad = [row[:] for row in Am]
    Abad[0][2] += 1
    assert mm(mm(tp(Abad), Q), Abad) != Q
    sgn_txt = lambda sg: "" if sg == 1 else "-"
    pt = lambda sg, M: f"({sgn_txt(sg)}({M} * interP))" if sg == -1 else f"({M} * interP)"

    txt = f'''/-
  k3_astro/PROPOSED_APERY_LATTICE.lean — GENERATED by k3_astro/gen_proposed_apery_lattice.py; do not edit by hand.
  ════════════════════════════════════════════════════════════════════════════════

  TARGET No. 2, Lean step (2026-12-10). DRAFT — NOT VALIDATED, NOT FROZEN. `Statements.lean` is not touched.
  Integer-matrix statements behind k3_astro/APERY_FERMI_AUDIT.md: the recognised monodromy of the Apéry operator
  θ³ − z(2θ+1)(17θ²+17θ+5) + z²(θ+1)³ (KNSP eq. (14) = Vanhove eq. (68); certified balls with ore_algebra), written in a
  Z-basis of its orbit lattice where it is integral; its invariant form (primitive, det −12); the intertwining with
  Γ₀(6)+6 acting on T = U ⊕ ⟨12⟩; and the fact that the intertwiner is unimodular (index 1: the orbit lattice is all of T).

  Every matrix is read from k3_astro/certificates/ (K3_ASTRO_APERY_MONODROMY.json, K3_ASTRO_APERY_LATTICE.json) and
  re-checked by the generator in exact arithmetic; none is typed.

  What these would certify once validated and proved: the ARITHMETIC of these matrices. Not in Lean: that they ARE the
  monodromy of the operator (recognition inside certified balls, Sage), that the model elements generate Γ₀(6)+6 (explicit
  words, Python), that T is the transcendental lattice of the Apéry K3 (Peters; Peters–Stienstra, Tier L).

  `def … : Prop` only: no theorem, no `sorry`, no `axiom`.
  Generated-by: Claude Opus 5.5 | Verified-by: lake env lean (typing) | Reviewed-by: T0 N
  ════════════════════════════════════════════════════════════════════════════════
-/

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace K3Astro.Proposed.AperyLattice

open Matrix

/-- Recognised monodromy around z = 0 (MUM point), in a Z-basis of the orbit lattice. -/
def A0 : Matrix (Fin 3) (Fin 3) ℤ := {lean(A0)}
/-- Recognised monodromy around z = 17 − 12√2 (a reflection). -/
def Am : Matrix (Fin 3) (Fin 3) ℤ := {lean(Am)}
/-- Recognised monodromy around z = 17 + 12√2 (a reflection). -/
def Ap : Matrix (Fin 3) (Fin 3) ℤ := {lean(Ap)}
/-- Loop around z = ∞ (second MUM point): product of the three loops in the order {order}, later loops on the left. -/
def Ainf : Matrix (Fin 3) (Fin 3) ℤ := {lean(Pinf)}
/-- The invariant symmetric bilinear form on the orbit lattice, primitive (det −12). -/
def formQ : Matrix (Fin 3) (Fin 3) ℤ := {lean(Q)}

/-- Model of T = U ⊕ ⟨12⟩ (binary forms 6x·X² + 12z·XY + y·Y², norm 12z² − 2xy). -/
def gramT : Matrix (Fin 3) (Fin 3) ℤ := {lean(gT)}
/-- Model action of τ ↦ τ {"+" if s == 1 else "−"} 1 on T. -/
def actCusp : Matrix (Fin 3) (Fin 3) ℤ := {lean(Tc)}
/-- Model action of the W₆-type involution e₁ = {[list(r) for r in e1]} on T. -/
def actE1 : Matrix (Fin 3) (Fin 3) ℤ := {lean(M1)}
/-- Model action of the W₆-type involution e₂ = {[list(r) for r in e2]} on T. -/
def actE2 : Matrix (Fin 3) (Fin 3) ℤ := {lean(M2)}
/-- The intertwiner (orbit lattice → T), scaled to be integral and primitive. -/
def interP : Matrix (Fin 3) (Fin 3) ℤ := {lean(Pz)}
/-- Basis of T (columns) splitting its form as U ⊕ ⟨12⟩. -/
def splitT : Matrix (Fin 3) (Fin 3) ℤ := {lean(PS)}
/-- Negative control: Am with one entry changed. -/
def Ambad : Matrix (Fin 3) (Fin 3) ℤ := {lean(Abad)}

/-- PROPOSED PA-1: monodromy relations: Am, Ap involutions of determinant −1; A0 and Ainf maximally unipotent. -/
def Statement_monodromy_relations : Prop :=
  Am * Am = 1 ∧ Ap * Ap = 1 ∧ Am.det = -1 ∧ Ap.det = -1 ∧
  (A0 - 1) ^ 3 = 0 ∧ (A0 - 1) ^ 2 ≠ 0 ∧ (Ainf - 1) ^ 3 = 0 ∧ (Ainf - 1) ^ 2 ≠ 0

/-- PROPOSED PA-2: `formQ` is invariant under the three generators and has determinant −12. -/
def Statement_form_invariant : Prop :=
  A0ᵀ * formQ * A0 = formQ ∧ Amᵀ * formQ * Am = formQ ∧ Apᵀ * formQ * Ap = formQ ∧ formQ.det = -12

/-- PROPOSED PA-3: the intertwiner conjugates the monodromy to Γ₀(6)+6 acting on T (reflections up to the central −1),
    and the three model elements preserve the form of T. -/
def Statement_intertwining : Prop :=
  interP * A0 = actCusp * interP ∧ interP * Am = {pt(sg1, "actE1")} ∧ interP * Ap = {pt(sg2, "actE2")} ∧
  actE1ᵀ * gramT * actE1 = gramT ∧ actE2ᵀ * gramT * actE2 = gramT ∧ actCuspᵀ * gramT * actCusp = gramT

/-- PROPOSED PA-4 (index 1): the intertwiner is unimodular and carries `formQ` to {kq}·(form of T); hence the orbit lattice
    with its primitive form is isometric to T = U ⊕ ⟨12⟩ (up to the sign/scale {kq}). -/
def Statement_index_one : Prop :=
  interP.det = {olm.det3(Pz)} ∧ interPᵀ * gramT * interP = ({kq} : ℤ) • formQ

/-- PROPOSED PA-5: explicit splitting of T as U ⊕ ⟨12⟩. -/
def Statement_split_U12 : Prop :=
  splitTᵀ * gramT * splitT = {lean(target12)} ∧ splitT.det = {olm.det3(PS)}

/-- PROPOSED PA-N (negative control): Am with one entry changed does not preserve the form. -/
def Statement_negative_form : Prop := Ambadᵀ * formQ * Ambad ≠ formQ

end K3Astro.Proposed.AperyLattice
'''
    if "--check" in sys.argv:
        ok = os.path.exists(OUT) and open(OUT).read() == txt
        print("up to date" if ok else "OUT OF DATE")
        return 0 if ok else 1
    open(OUT, "w").write(txt)
    print("written", OUT, "| scale", den, "/", g, "| form scale", kq, "| signs", sg1, sg2)
    return 0


if __name__ == "__main__":
    sys.exit(main())
