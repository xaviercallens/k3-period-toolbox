# J3 — Does any source print T (or NS) for the K3 of the McCune–Schwartz box?

Date: 2026-12-10. Literature only; no computation. Producer = verifier (single agent), declared as such.
Tier: sections 1–3 are L (what sources print). Remarks marked "our reading" or "X" are ours, not printed anywhere.

## Verdict

**No source found that prints the transcendental lattice T (nor the Néron–Severi lattice) of the box K3,
for the regular tetrahedron, for the equal-opposite-edges family, or for the generic six-modulus family.**
The only printed lattice-theoretic information is the **rank** of T (5 / 6 / 8), stated without proof
details, without a Gram matrix, without a discriminant, and without NS.
Our run's candidates — orbit lattice L ≅ U⊕⟨−4⟩²⊕⟨8⟩ (det 128) and its invariant overlattices (three of det 32,
one of det 8) — therefore have **no literature value to be compared against**. The only literature check is rank 5.

**Sign-convention flag (our arithmetic, tier X, for the orchestrator to check).** U⊕⟨−4⟩²⊕⟨8⟩ has signature
(2,3): U gives (1,1), ⟨−4⟩² gives (0,2), ⟨8⟩ gives (1,0) — the signature a rank-5 T of a K3 must have. The det-8
overlattice as written in the task text, U⊕⟨2⟩⊕⟨2⟩⊕⟨−2⟩, has signature (3,2), so it **cannot** be an overlattice of
L as written; most likely the label is the negated form (U⊕⟨−2⟩²⊕⟨2⟩, signature (2,3)). The label is left as
received here; the certificate that produced it should be re-read for its sign convention.

**Resolved by the coordinator, 2026-12-10.** The certificate `k3_astro/certificates/K3_ASTRO_COSMO_BOX_LATTICE.json`
states its convention in the `convention` field: "orbit-lattice signature (3,2); K3 convention is the negative".
Recomputing with SymPy gives signature (3,2) for the orbit lattice and for all five invariant overlattice Gram matrices
(det 128, 32, 32, 32, 8). The det-8 label U+⟨2⟩+⟨2⟩+⟨−2⟩ is therefore in the orbit convention, and in the K3
convention it reads U⊕⟨−2⟩²⊕⟨2⟩, of signature (2,3). There is no inconsistency in the certificate, only a label read
without its convention.

## 1. Primary source — arXiv:2610.38725 (OPENED, TeX source)

A. McCune, M. D. Schwartz, *Elliptic master integrals and the one-loop cosmological wavefunction* (v1, 2026-10-28).
Cached TeX: `<local literature cache>/k3grav/src/2610.38725/src.bin`
(sha256 `12c64bc0d6d5297c93288af47fb515a3cdc874b4df811c4789cacf8ab2e09a73`), extracted under `x/`.

What is printed (pins are file:line in `x/`):

| Pin | Content |
|---|---|
| `sec6_box.tex:61` | K3 = double cover of the spheroid defined by the two roots, elliptically fibred; period ODE in y41+y12 has order 5 (regular tetrahedron), 8 (generic). |
| `sec6_box.tex:123` | "The K3 surfaces … form a single family with six moduli, whose transcendental lattice has rank 5 for the regular tetrahedron, 6 for tetrahedra whose opposite edges have equal lengths, and 8 for generic momenta. In each case, the rank equals the order of the differential equation of the periods". Also: "leaving a fuller treatment to a separate paper". |
| `appB_box.tex:167` | same 5 / 6 / 8 orders; L5 arises three ways (Σ, line X_v=1+t, reduction block). |
| `appB_box.tex:170–179` | **operator L5 printed in full** (q0..q5, label `eq:L5`). |
| `appB_box.tex:180–184` | quadratic relation Π1Π2+Π3Π4+Π5² = 0 "in a suitable basis" (label `eq:quadrel`); basis not given. |
| `appB_box.tex:186` | Sym² of L5 has order 14; "A relation of this form holds for the periods of a K3 surface whose transcendental lattice has rank 5." |
| `appB_box.tex:188` | branch points at roots of Σ⁴−4Σ²+12 (square-root type). |

What is **not** printed (checked by grep over all `.tex`, `anc/**/*.md`, `anc/**/*.json`, `anc/**/*.tex`):
no Gram matrix, no discriminant group, no "U ⊕ …", no Néron–Severi lattice, no Picard number stated as such
(Picard number 22−rank T is implied only), no invariant bilinear form for the monodromy. The relation
`eq:quadrel` is stated in an unspecified "suitable basis" (our reading: it fixes the quadratic form only up to
change of basis over a field, hence nothing integral — this remark is ours, not the paper's).
The bibliography (`refs.bib`, 58 entries) contains no K3-lattice reference (no Nikulin, Dolgachev, Morrison,
Shioda, Clingher–Doran, Bloch–Kerr–Vanhove, …): the rank claims are not sourced to a lattice computation.
The "six-modulus family" and "equal-opposite-edges" family are mentioned only at `sec6_box.tex:123` and
`appB_box.tex:167`; no operator of order 6 or 8 is printed.

Related, not lattice: `appB_box.tex:109` (D0 monodromy, eigenvalues with λ+λ⁻¹ = 4, 6, 18, 20) concerns the
elliptic-curve residue of D0, minimal local system of dimension 5 — not the K3 T.

## 2. Follow-ups / citing papers checked

| arXiv | Authors | Opened? | What it says about the box K3 |
|---|---|---|---|
| 2611.15147 | Y.-X. Su, D. Yang, *n-Gon correlators in d-dimensions* (2026-11-11) | OPENED (alphaXiv PDF pp. 1–17 + full TeX grep) | d=n=4 box: elliptic discontinuity (E(m)), genus-two curve in a limit; §5 p.15–16 cites McCune–Schwartz for "periods of a K3 surface". **No lattice, no rank.** |
| 2611.31214 | A. McCune, *Massive de Sitter correlators at one loop* (2026-11-23) | OPENED (alphaXiv PDF §5.2 + App. B + full TeX grep) | box block as Mellin–Barnes integral; **no K3, no lattice.** Not the "separate paper" announced in 2610.38725. |
| 2611.41585 | C. F. Doran, J. M. Jones, E. Pichon-Pharabod, A. Thompson, *Computational tools for families of elliptic surfaces: Néron–Severi and mirror symmetry* (2026-11-30) | OPENED (pp. 1–3, 7–10, 15, 25–29) | **Method, not this family**: certified NS of generic member via monodromy irreducible subrepresentation (Prop. 2.6, 2.8); applied to the tardigrade two-loop K3 (NS rank 11, §2.4). Relevant as a tool for J4 (certifying NS/T of the box family), not as a pin for T. |

Citation search (systematic): INSPIRE `refersto:recid:3220247` (= arXiv:2610.38725; record shows citation_count 5)
returned exactly 5 citing papers on 2026-12-10: 2611.15147 (above, OPENED), 2612.00699 and 2611.34892 (Ahmed–Hasan,
massive cosmological triangle), 2611.23220 (Song–You–Cheng–He, right-handed-neutrino loops), 2611.39591
(Chen–Feng–Su, two-site bubble). The last four: NOT OPENED, titles only — triangle / bubble topics, not the box.
Author search: INSPIRE `a McCune, Amara` (positive control passed: it returns 2610.38725, 2611.31214, 2610.10921)
lists **no** separate paper on the six-modulus family as of 2026-12-10.
(An earlier arXiv-API author query `au:McCune_A` failed its positive control — it missed 2610.38725 — and is not
counted as evidence. An arXiv-API abstract query for "transcendental lattice" AND cosmological/tetrahedron/Feynman
returned 0 hits; no positive control was run, so it is unverified and not counted either.)

Full-source greps (TeX downloaded into `<local literature cache>/toolbox_dl/<id>/`,
treated as untrusted data; `grep -rn -i -E 'K3|transcendental|picard|lattice|N.eron'` over all `.tex`):
- 2611.15147 (src.bin sha256 `929c4884…5fcf9`): single hit `ngon_article.tex:987`, "periods of a K3 surface", in a
  sentence citing McCune–Schwartz. No lattice, no rank, no Picard.
- 2611.31214 (src.bin sha256 `061fc56f…b0362`): zero hits for "K3"; the "lattice" hits (`sec2.tex:28`, `sec3.tex:91`,
  `sec4.tex:162`, `secR.tex:73`) are lattices of Mellin–Barnes poles, not K3 lattices.

## 3. Nearby but different families (NOT OPENED beyond abstract/listing)

- arXiv:2112.09592, *Transcendental lattices of certain singular K3 surfaces* — abstract mentions Apéry–Fermi pencil
  T = U⊕⟨12⟩ (rank 3, Picard 19). Different family. NOT OPENED.
- arXiv:1805.09326 (Bourjaily et al., traintrack / "four-mass box" K3 in flat space) — different integral. NOT OPENED.
- arXiv:2507.23594, 2502.15325 (three-loop banana K3 families) — different family. NOT OPENED.
- arXiv:2408.16386 (Benincasa et al., one-loop Bunch–Davies wavefunction) — triangle/elliptic; NOT OPENED.
- arXiv:2610.36128 (K3 maximal cut at 5PM) — unrelated family. NOT OPENED.

## 4. Consequence for the toolbox (J3/J4) — our reading, tier X

- For the box, the toolbox lattice (L ≅ U⊕⟨−4⟩²⊕⟨8⟩ and overlattices) can only be reported as a **recognition**
  of the monodromy-invariant lattice of L5's solution space (tier X), consistent with the printed rank 5.
  It must **not** be called "the transcendental lattice of the box K3": no source relates the orbit lattice of
  the local system to T(X) (sublattice, index, scaling — none of it is printed), and no source fixes which
  candidate, if any, is T.
- Deciding among the det-128 / det-32 / det-8 candidates would need geometry (an explicit elliptic fibration of
  the double cover, its singular fibres and Mordell–Weil, in the manner of 2611.41585), not more literature.
- Ranks 6 and 8 (equal-opposite-edges, generic) have no printed operator: nothing to run through the toolbox.

Sources: https://arxiv.org/abs/2610.38725 · https://arxiv.org/abs/2611.15147 · https://arxiv.org/abs/2611.31214 ·
https://arxiv.org/abs/2611.41585 · https://arxiv.org/abs/2112.09592 · https://arxiv.org/abs/1805.09326
