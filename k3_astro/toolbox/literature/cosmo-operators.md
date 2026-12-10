# J3: printed K3 / CY operators (order ≥ 3) in cosmological-correlator papers, 2023–2026

Date: 2026-12-10. This is a literature reading only; nothing was computed. Producer = verifier (one agent), declared as such.
Everything below is tier L (literature). No number in this file comes from memory: each one is copied from the pinned line.

## Verdict

- **One** opened cosmology paper prints a differential operator of order ≥ 3 that it attaches to a K3 surface:
  arXiv:2610.38725 (McCune, Schwartz), the order-5 operator `𝓛₅`, `x/appB_box.tex` lines 169–180, label `eq:L5`.
- **No** opened cosmology paper prints a lattice for that K3: no T, no NS, no Gram matrix, no discriminant. The only
  lattice data are the **ranks** of T: 5, 6 and 8 (`x/sec6_box.tex:123`). This is consistent with `T-for-box.md`.
- **No** opened cosmology paper prints a Calabi–Yau threefold operator, an FRW (non-dS) K3/CY operator, or the order-6 or
  order-8 operators of the box family. The order-6 and order-8 operators are announced at `appB_box.tex:167` and
  `sec6_box.tex:127` but not printed.
- One opened paper prints a monodromy datum near the topic: the traces λ+λ⁻¹ = 4, 6, 18, 20 for the **elliptic** residue
  D₀ of the box (2610.38725 `appB_box.tex:109`). This is not the K3.
- One extra operator is a K3 operator but comes from **flat space**: the equal-mass three-loop sunset, order 3, "K3 surface
  with Picard number 19" (arXiv:2604.09129, Vanhove). It is listed only as a reference or control. It is the banana
  family that is already among the toolbox regression operators.

Conventions: "TeX l.N" is a line in the extracted source. Cache = `<local literature cache>/`.
Sources taken from `k3grav/src/<id>/x/` were already in the cache (2026-12-09). Sources taken from `toolbox_dl/<id>/x/` were
downloaded today, each into its own new directory, and treated as untrusted data (only read with grep and sed). The
"sha" column gives the first 16 hex digits of the sha256 of `src.bin`.

---

## A. Operators of order ≥ 3 attached to a K3 / CY, in cosmology

### A1. arXiv:2610.38725: A. McCune, M. D. Schwartz, *Elliptic master integrals and the one-loop cosmological wavefunction* (v1, 2026-10-28, CC BY 4.0). OPENED (TeX + ancillary files)

| Pin (in `k3grav/src/2610.38725/x/`) | What is printed |
|---|---|
| `appB_box.tex:169–180`, label `eq:L5` | **𝓛₅ = Σ_{i=0}^{5} q_i(Σ) dⁱ/dΣⁱ, all six polynomial coefficients q₀…q₅ printed in full.** Σ = y₄₁+y₁₂, regular-tetrahedron momenta of unit side. Leading coefficient (l.172): `q5 = Σ^2(Σ^2-1)^2(3Σ^2+1)(Σ^4-4Σ^2+12)(26Σ^4-41Σ^2+47)`. The remaining lines are q₄ (l.173), q₃ (l.174), q₂ (l.175), q₁ (l.176) and q₀ (l.177). |
| `appB_box.tex:167` | The order is 5 for the regular tetrahedron, 6 for equal opposite edges and 8 for generic momenta. The same 𝓛₅ arises three ways: in Σ; along the line X_v = 1+t; and as the order-5 block of the reduction. The substitution Σ → 1+t identifies them. "The solutions have no logarithms at infinite Σ." |
| `appB_box.tex:181–186`, label `eq:quadrel` | Π₁Π₂+Π₃Π₄+Π₅² = 0 "in a suitable basis" (the basis is not given). Sym²(𝓛₅) has order 14. "A relation of this form holds for the periods of a K3 surface whose transcendental lattice has rank 5." |
| `appB_box.tex:188` | Square-root branch points at the roots of Σ⁴−4Σ²+12. The discontinuity of V₄ has exponent 2.507 (numerical). Rank-36 and rank-34 systems; the rank-5 quotient is 𝓛₅. |
| `sec6_box.tex:58–63` (section `sec:boxk3`) | The K3 is the double cover of the spheroid defined by the two roots, elliptically fibred. 𝓛₅ "is not a symmetric power of a second-order operator". |
| `sec6_box.tex:123` | **The only lattice data:** "transcendental lattice has rank 5 … 6 … 8; … the rank equals the order of the differential equation". The paper defers "a fuller treatment to a separate paper". |
| `sec6_box.tex:127` | For generic momenta: "The reduction contains an operator of order 8 in place of the fifth-order operator". The operator is **not printed**. |
| `appB_box.tex:109`; `anc/box_details.md:7`; `anc/CONTENTS.txt:107` | Monodromy of the **elliptic** function D₀ (minimal local system of dimension 5): λ+λ⁻¹ = 4, 6, 18, 20 "to 30 digits", with λ = 9+4√5 for trace 18. Transport matrices: `anc/box_D0/monodromy/transport_box_*.json`. This is not K3 monodromy. |

These operators in the same paper are not K3 operators but are recorded so that they are not confused with 𝓛₅:
- `sec3_elliptic.tex:56–59`, `eq:L2`: the order-2 elliptic operator `𝓛₂`, quoted from Benincasa et al. (see B1).
- `sec4_assembled.tex:67–72`, `eq:L0`: `𝓛₀ = Σ_{i=0}^{20} c_i(λ) dⁱ/dλⁱ`, order 20, coefficients in
  `anc/operator_L0/operator_L0.json` (degrees 132–152). The paper says it factors completely into first-order operators
  (`sec4_assembled.tex:86–91`), so it carries no K3 or elliptic period.
- `anc/box_line/system_C4_28.json` and `system_psi4_34.json`: first-order systems of rank 28 and 34 on the line. 𝓛₅ is
  their order-5 block (`sec6_box.tex:75`). The 19 letter polynomials are at `appB_box.tex:197–205`, label `eq:letters`.

Toolbox status: 𝓛₅ is the "boîte cosmologique" (cosmological box) operator already in the J2 regression set. **No new J4 target comes from this paper.**

---

## B. Opened, but no operator of order ≥ 3 attached to a K3 / CY

| arXiv | Authors, title | Opened how | Finding (pin) |
|---|---|---|---|
| 2408.16386 | P. Benincasa, G. Brunello, M. K. Mandal, P. Mastrolia, F. Vazão, *On one-loop corrections to the Bunch-Davies wavefunction of the universe* (PRD 111, 085016) | TeX, `k3grav/src/2408.16386/x/sections/applications.tex` | An order-3 operator 𝓛₃ exists for the last 3 masters of the elliptic sector, but it **factorises**, 𝓛₃ = 𝓛₁𝓛₂ (l.425). Only 𝓛₂ (order 2, elliptic, parameter a) is printed: l.428–433, label `eq:PF_operator`. The solution is ψ_{1,2}(K²) with K² = ((a−1)²λ²−1)/((a+1)²λ²−1) (l.436–438). The order-3 operator itself is not printed. Elliptic, not K3. |
| 2611.15147 | Y.-X. Su, D. Yang, *n-Gon correlators in d-dimensions* | TeX `k3grav/src/2611.15147/x/ngon_article.tex` | Restates the McCune–Schwartz K3 (l.980–989). Its own result is an elliptic contribution in d=n=4. Grep for "Picard", "differential operator" and "elliptic curve" found no printed operator. |
| 2611.31214 | A. McCune, *Massive de Sitter correlators at one loop* | TeX `toolbox_dl/2611.31214/x/*.tex` (sha 061fc56f091a4a23) | 0 hits for K3, Calabi, Picard or elliptic in any `.tex` file. |
| 2612.00699 | T. Ahmed, S. M. Hasan, *A Legendre representation of the massive cosmological triangle* | TeX `toolbox_dl/2612.00699/x/` (sha 0514a1d329d20ab2) | `main.tex:56` and `main.tex:410` mention elliptic sectors of the triangle wavefunction only to say that the result is polylogarithmic. No K3/CY operator. |
| 2611.34892 | T. Ahmed, S. M. Hasan, *Massive triangle in cosmological correlator beyond conformal coupling* | TeX (cache) | 0 hits for Picard, K3 or Calabi. The weight-3 and weight-4 results are MPLs ("elliptic curves in intermediate integrati[on]", TeX l.51, 62, according to the cache notes). |
| 2608.17877 | Henn, Mei, Yang (as in cache notes), *A compact analytic formula for the one-loop triangle cosmological correlator* | TeX (cache) | 0 hits for Picard, K3 or Calabi. Polylogarithmic. |
| 2601.00952 | G. L. Pimentel, Westerdijk, *On cosmological correlators at one loop* | TeX (cache) | 0 hits. |
| 2611.22687 | B. A. Bassett, S. L. Cacciatori, U. Moschella, *Spectral recurrences and maximal analyticity: cosmological correlators at one and two loops* | TeX `toolbox_dl/2611.22687/x/` (sha 25ab098723dc94f9) | 0 hits for elliptic, K3, Calabi, Picard or "operator of order". |
| 2610.28183 | B. A. Bassett et al., *Finite spectral recurrences for loop integrals in dS and AdS* | TeX `toolbox_dl/2610.28183/x/` (sha 40a018bc7124f4e5) | 0 hits. |
| 2604.14549 | J. Chen, B. Feng, Z. Qin, Y.-X. Tao, *Loop integrals in de Sitter spacetime: parity-split IBP and dlog DEs* | TeX `toolbox_dl/2604.14549/x/` (sha 6f7c1376381b7e87) | 0 hits. |
| 2604.08658 | *Differential equations for massive correlators* (authors not extracted from TeX) | TeX `toolbox_dl/2604.08658/x/MassiveKinematicFlow.tex` (sha aabe15a82bcceaf6) | 0 hits. |
| 2610.06772 | L. Ferro, T. Łukowski, S. Paranjape, L. Ren, …, *de Sitter wavefunction from quadrangular polylogarithms: polygon graphs* | TeX `toolbox_dl/2610.06772/x/` (sha 9647c15bedeb9661) | 0 hits. |
| 2612.00489 | A. J. McLeod, A. Pokraka, L. Ren, …, *An exact formula for near-de Sitter wavefunction symbols* (FRW) | TeX `toolbox_dl/2612.00489/x/` (sha 87be311c5659d2b7) | 0 hits. |
| 2606.13627 | A. J. McLeod, A. Pokraka, L. Ren, *A graphical coaction for FRW integrals from partial/relative twisted (co)homology* | TeX `toolbox_dl/2606.13627/x/draft_v3.tex` (sha fa7dcea65a0452c1) | One hit, l.360: an "elliptic" mention in the literature list only. |
| 2410.17192 | Y. Hang, C. Shen, *Kinematic flow and DEs for two-site one-loop graph in FRW* | TeX `toolbox_dl/2410.17192/x/` (sha dd036aac500bdc6f) | 0 hits. |
| 2410.14757 | C. Fevola, G. L. Pimentel, A.-L. Sattelberger, …, *Algebraic approaches to cosmological integrals* | TeX `toolbox_dl/2410.14757/x/` (sha 8b0d5194ddc111e2) | 0 hits in `.tex`. |
| 2411.05632 | F. Gasparotto, P. Mazloumi, X. Xu, *DEs for tree-level cosmological correlators with massive states* | TeX `toolbox_dl/2411.05632/x/` (sha 073eebfa672cc7f5) | Hits are in the bibliography only. |
| 2407.17715 | S. He, X. Jiang, J. Liu, Q. Yang, Y.-Q. Zhang, *DEs and recursive solutions for cosmological amplitudes* | TeX `toolbox_dl/2407.17715/x/` (sha f4af99ac9b1d4496) | Hits are in the bibliography only. |
| 2505.14609 | M. Capuano, L. Ferro, T. Łukowski, A. Palazio, *Canonical DEs for cosmology from positive geometries* | TeX `toolbox_dl/2505.14609/x/` (sha 94ac1d4dfc271a7d) | 0 hits. |
| 2409.13815 | T. Grimm, A. Hoefnagels, *Reductions of GKZ systems and applications to cosmological correlators* | TeX (cache) `main.tex` | l.1716 is an outlook only: "Picard–Fuchs equations" from GKZ for CY hypersurfaces is named as a future application. No operator is attached to a cosmological K3/CY. |
| 2312.05303 | Arkani-Hamed et al. (as in cache notes), *Differential equations for cosmological correlators* | TeX (cache) | No K3/CY. The grep hit is a figure macro name. |
| 2503.08775 | Westerdijk, Yang, *Bananas are unparticles* (JHEP09(2025)089) | TeX (cache) `main.tex` | The bananas are massless (conformally coupled). The operators are the boost/time-translation annihilators (l.347–348) and the shift operator (l.487). No CY operator. |
| 2403.13145 | S. L. Cacciatori, H. Epstein, U. Moschella, *Loops in de Sitter space* | TeX (cache) | "Picard Fuchs" appears in a literature sentence only (l.337). |
| 2309.15059 | Stawinski, *An elliptic one-loop amplitude in AdS* (JHEP02(2024)208) | TeX (cache) | Elliptic MPLs. "Calabi-Yau" appears in the outlook only (l.69). No operator of order ≥ 3 was found by grep. (AdS, not dS/FRW.) |
| 2201.09626 | Heckelbacher, Sachs, Skvortsov, Vanhove, *AdS₄ Witten diagrams as flat-space multi-loop integrals* (2022, just outside the window) | TeX (cache) `flatspace.tex` | l.1910–1915: for Δ=1 "integrals beyond elliptic … beyond the scope of the present work". No operator is printed. |
| 2610.37856, 2503.05866, 2312.13803, 2204.07217 | (cache) | TeX (cache) | 0 hits for Picard, K3 or Calabi, except bibliography entries in 2503.05866. |

## C. Out of scope (flat space) but prints a K3 operator: a control only

| arXiv | Pin | Content |
|---|---|---|
| 2604.09129, P. Vanhove, *Picard–Fuchs equations of twisted differential forms associated to Feynman integrals* (proceedings) | `toolbox_dl/2604.09129/x/proceeding-pisa-2024-Vanhove_final.tex` l.1145–1157 (sha f92c694750aae092) | ε-deformed operator for the equal-mass 3-loop sunset (n=4). The ε⁰ part is order 3: −(t−16)(t−4)t²∂³ − 6(t³−15t²+32t)∂² − (7t²−68t+64)∂ − t + 4. It is called "the Picard–Fuchs operator for the K3 surface with Picard number 19" (l.1157, citing Bloch–Kerr–Vanhove). l.1160–1162: in the four-mass case the operator has order 11 and the K3 has Picard number 16; the operator is not printed in full. **Not cosmology.** It is the banana operator already in J2. |

## D. NOT OPENED (seen only as alphaXiv search listings)

These are 2611.15868 (kinematic flow on Hartle–Hawking saddles), 2609.05606 (cluster algebras and cosmology), 2603.25703 and
2603.25698 (FRW coaction), 2605.06542 (dS chain graphs), 2603.08670 (cluster bootstrap), 2508.11568 (kinematic flow from
cuts), 2605.30797 (two-site, all loops), 2512.14854 (cluster algebras), 2507.19318 (dS bubble dim-reg), 2509.02696
(renormalisation), 2412.01891, 2304.13295, 2308.14802, 2305.19686, 2507.21224 (loops and resummation in dS), 2610.10921
(massive MB), 2605.21581 (cosmological collider), 2610.28724 (dS gluons) and 2612.00132 (dual cosmological polytope).
Their abstracts do not mention elliptic, K3 or CY structure. **NOT OPENED: absence is not established.**

## Searches run

- alphaXiv `discover_papers` ×5, restricted to 2023-01-01 onward. Keywords: cosmological correlators, wavefunction, Calabi–Yau, K3,
  Picard–Fuchs, elliptic, de Sitter, FRW, sunset/banana, kinematic flow, GKZ, twisted cohomology, monodromy,
  transcendental lattice. Every result that touched cosmology and K3/CY/elliptic led back to 2610.38725.
- An INSPIRE "refersto:arxiv:2610.38725" query returned an unfiltered list. The citation search therefore **failed** and was not used.
- Earlier work on the same question: the cache notes `research_notes/Surfaces K3 en physique revue/gravitation_cosmologie.md` §Q4
  reach the same conclusion: 2610.38725 is the only cosmology paper that identifies a K3 and prints its operator.

## Consequence for J3 and J4

- J3 for cosmology: **exhausted for this search scope**. The only pinned K3 operator (𝓛₅) is already processed. The
  order-6 and order-8 box operators and the lattice T are **not printed anywhere opened**. McCune–Schwartz announce "a separate
  paper" (`sec6_box.tex:123`), which was not found as of 2026-12-10.
- J4: no new operator from cosmology. A possible control target is the Vanhove sunset operator (§C). It is flat space and the
  same as the banana operator.

---
Generated-by: Claude Opus 5.5 | Verified-by: — (producer = verifier) | Tier: L
