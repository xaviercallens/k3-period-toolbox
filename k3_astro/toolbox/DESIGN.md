# K3-Astro cosmology toolbox: design (J1/J2)

Status: DESIGN, 2026-12-10. Nothing in this file is a result. Every number quoted below as "expected" is a **pointer** to an
existing certificate (file + JSON key). The regression comparator reads the value from that certificate at run time; no value
is retyped here or in any spec.

Goal: [`GOAL.md`](GOAL.md). Rules: work only on branch `k3-astro/cosmo-toolbox-2026-12-10`; no commit, push, merge or tag by
the module authors; `Statements.lean` and every existing file in `k3_astro/` are read-only for the toolbox; exact arithmetic
(sympy / `fractions.Fraction` / Sage `QQ`, `ZZ`), except certified ball arithmetic (Sage `CBF`/`RBF` through `ore_algebra`).
No physics. Producer = verifier, declared in each certificate.

---

## 0. Layout

```
k3_astro/toolbox/
  GOAL.md                 (owner request, unchanged)
  DESIGN.md               (this file)
  common.py               small shared helpers: expect(), FAILS, deterministic JSON dump, --out guard, Fraction matrices
  pfop.py             module 1 (Python + sympy, exact)
  monodromy.sage          module 2 (Sage + ore_algebra, certified balls, then exact QQ)
  lattice.py              module 3 (pure Python exact; Sage only through genus_helper.sage)
  genus_helper.sage       tiny JSON-in/JSON-out wrapper around sage Genus(), called by lattice.py as a subprocess
  leangen.py              module 4 (Lean `def … : Prop` generator + scratch `decide` runner)
  run_target.py           module 5 (CLI driver, regression comparator, French audit skeleton)
  targets/                target specs (JSON), one per operator; the 5 regression specs + 1 s-model spec
    banana_bkv.json  apery.json  quartic_mirror.json  f32_half.json  cosmo_box_sigma.json  cosmo_box_s.json
```

### 0.1 Isolation rules (enforced in `common.py`, tested in every self-test)

* Every module that writes takes `--out DIR` (required, no default). `common.guard_out(DIR)` refuses (exit 2) any path that
  resolves inside `k3_astro/certificates/`, inside `k3_astro/` outside `k3_astro/toolbox/`, or to the repository root. The
  existing Sage scripts write to `../certificates` by default: the toolbox never imports or runs them; it re-implements.
* Self-tests write only into a fresh `tempfile.mkdtemp()` directory (under `$TMPDIR` / the session scratchpad) and delete
  nothing outside it.
* Certificates are deterministic: `json.dump(..., indent=1, sort_keys=True, ensure_ascii=False)` + trailing newline; no
  timestamps, no hostnames, no absolute paths inside certificates (paths are repo-relative). Run metadata (wall time, Sage
  version) goes to a separate `RUNINFO.json` that the regression ignores.
* Each certificate records `spec_sha256` (of the canonical JSON of the spec) and `inputs_sha256` (of the upstream toolbox
  certificates it read), so a stale chain is detectable.

### 0.2 Naming of output certificates (in `--out`)

`TBX_<NAME>_OPERATOR.json`, `TBX_<NAME>_MONODROMY.json`, `TBX_<NAME>_LATTICE.json`, `TBX_<NAME>_LEAN.json` (generator log +
scratch-proof results), `PROPOSED_<NAME>_LATTICE.lean`, `AUDIT_<NAME>.md`, and, in regression mode,
`TBX_REGRESSION.json`. `<NAME>` is `spec.name` upper-cased.

---

## 1. Target spec JSON format (`spec_version` 1)

A spec is the only input of `run_target.py`. All rationals are strings (`"1/100"`); all polynomials are **integer
coefficient lists, lowest degree first**, so no string is ever `eval`-ed (Sage reads integer lists only). A human-readable
`display` string is allowed and ignored by the code.

```jsonc
{
  "spec_version": 1,
  "name": "apery",                       // [a-z0-9_]+ ; file names and Lean namespace derive from it
  "lean": {"prefix": "PA", "namespace": "K3Astro.Proposed.AperyLattice"},
  "tier": "confirmation",                // "confirmation" iff prediction_fixed_before_run is non-null, else "X" (exploratory)

  "operator": {
    "variable": "z",
    "form": "theta",                     // "theta": sum_j c_j(z) θ^j, θ = z d/dz ; "d": sum_j c_j(z) (d/dz)^j
    "coefficients": [[...], [...], ...], // coefficients[j] = integer coeff list of c_j(z), lowest degree first; j = 0..order
    "display": "θ³ − z(2θ+1)(17θ²+17θ+5) + z²(θ+1)³",
    "source_pin": {
      "paper": "KNSP arXiv:2401.07899 eq. (14) = Vanhove arXiv:2612.06116 eq. (68)",
      "paper_location": "<file:line or page/eq of the source as read>",
      "repo_transcription": "k3_astro/independent/apery_monodromy.sage:31"   // checked by EQUALITY, see 1.1
    },
    "transforms": []                     // optional chain applied before analysis, see 1.2
  },

  "analysis": {                          // module 1 options
    "series_point": "0",                 // MUM point used for series / integrality (after transforms)
    "integrality_N": 60,
    "integrality_variants": [            // each variant = a transform chain + normalisation, reported separately
      {"label": "template", "transforms": [], "normalise": "u0=1"}
    ],
    "sym2_root": true,                   // order 3 only: compute monic L2 with Sym²(L2) = L3 (Almkvist–van Straten W = 0)
    "quadratic_relation": {"point": "1/2", "order": 40},   // order ≥ 4: products of a Taylor basis, kernel + rank
    "pushdown": null                     // or {"k": 2} : emit the pushed-down operator in s = z^k (see cosmo_box_s)
  },

  "monodromy": {                         // module 2 options
    "base_point": "1/100",
    "eps_exp10": -70,                    // ore_algebra eps = 10^eps_exp10
    "working_prec_bits": 400,
    "recognition": {"max_radius_exp10": -40, "max_denominator": 100000000},
    "mum_point": "0",                    // a singular point label (see 2.1) or "inf"
    "orbit_basis_words": "auto",         // or an explicit list of loop words, e.g. ["f", "zm", "zp"]
    "infinity_loop": true,               // compute the loop around ∞ independently and match it to a product (2.3)
    "negative_control": {"coefficient": 2, "add": [0, 0, 1], "expect": "recognition_fails"}
                                         // c_j += polynomial; expect ∈ {"recognition_fails", "no_quadratic_relation"}
  },

  "lattice": {                           // module 3 options
    "sign_convention": "(2,1)",          // signature the invariant form is normalised to; cosmo box: "(3,2)"
    "model": {                           // rank 3 only; null for rank ≠ 3 or when no model is predicted
      "kind": "gamma0_plus",
      "level": 6,
      "atkin_lehner": [6],               // the AL subgroup predicted (Γ0(N)+e…)
      "reflection_types": [6, 6],        // e of the W_e-type involution each reflection generator maps to (order = spec order)
      "cusp_word": "0",                  // loop word that maps to τ ↦ τ±1 (e.g. "0" or "(16*4*0)^-1")
      "search_box": 12,
      "negative_models": [{"level": 6, "reflection_types": [2, 2]}, {"level": 6, "reflection_types": [3, 3]}],
      "cross_models": []                 // optional extra (level, types) whose index/content are REPORTED (f32: level 2, e = 1)
    },
    "normal_form": {"target": [["U"], ["<12>"]], "negative_targets": []},   // blocks: "U", "U(k)", "<d>", "A2", "A2(k)", "E8(-1)"…
    "overlattices": true,
    "subgroup_index": null               // or {"kind": "pushdown_even_winding", "k": 2, "center": "0"} (cosmo_box_s)
  },

  "prediction_fixed_before_run": {      // null ⇒ tier X. Copied verbatim from the audit that fixed it, with its commit.
    "text": "T = U+<12> (Peters; Peters–Stienstra), group Γ0(6)+6 (Chan–Verrill) => orbit lattice index 1",
    "commit": "<sha>", "source": "k3_astro/APERY_FERMI_AUDIT.md"
  },

  "regression": {                        // only in the 5 regression specs; see §7
    "expected": [ {"toolbox": "<cert>.<dotted.key>", "certificate": "k3_astro/certificates/<FILE>.json",
                   "key": "<dotted.key>", "compare": "eq|genus|set|nonzero|sympy_eq|subset", "note": "..."} ]
  }
}
```

### 1.1 Provenance checks (no number from memory)

* `source_pin.repo_transcription` names the existing in-repo line(s) where the operator was already transcribed from the
  paper. `pfop.py --spec` parses that file *read-only*, extracts the expression on the pinned line(s) with a regex for the
  known shapes (`return …`, `qK = …`), evaluates it **in sympy** with only the variable/θ/D symbols bound, and asserts
  equality with the spec's integer coefficient lists. Mismatch ⇒ exit 1 before any computation. New J3 targets pin a paper
  file:line instead and set `repo_transcription: null`; then the spec's coefficients are the transcription and the audit says so.
* `repo_transcription` may carry `args` binding the parameter of a pinned `op(...)` function: Apéry `{"a17": 17}`,
  quartic `{"c3": 4}`, ₃F₂ `{"c3": 2}`, banana `{"const": "t-4"}`; the check evaluates the pinned expression with those bindings.
* `display` strings are never parsed.
* The module is named `pfop.py`, not `operator.py`: a file named `operator.py` would shadow the stdlib `operator` module
  (imported by `fractions` and sympy) when run from `toolbox/`.

### 1.2 Transforms (needed for the integrality and Γ-model regressions)

Applied in order, exactly (sympy), each recorded in the certificate:

| kind | effect | used by |
|---|---|---|
| `{"kind": "invert"}` | z ↦ 1/z (operator rewritten in the new variable, cleared of denominators) | banana: BKV t ↦ z = 1/t |
| `{"kind": "gauge", "exponent": "a"}` | y = z^a F (conjugation z^{−a} L z^{a}) | banana `y = z F`; K3 no. 1 `y = z^(1/2) F` |
| `{"kind": "scale", "mu": "m"}` | z ↦ μ z | `K3_ASTRO_LATTICE.json` `families.*.mu` |
| `{"kind": "pushdown", "k": k}` | operator in s = z^k for an operator invariant under z ↦ ζ_k z (chain rule, then common factor removed) | cosmo box Σ ↦ s = Σ² |
| `{"kind": "pullback", "k": k}` | z = s^k | inverse check of pushdown |

`pushdown` generalises `check_k3_astro_cosmo_box_s_model.pushdown` (hard-coded order 5, k = 2) to any order and k, and keeps
its independent monomial check (L[z^{kn}] = L_s[s^n] for symbolic n).

---

## 2. Module 1 — `pfop.py`

Pure Python, sympy + `Fraction`. CLI: `python3 pfop.py --spec S.json --out DIR` → `TBX_<NAME>_OPERATOR.json`.
`python3 pfop.py --self-test`.

### Functions

* `load_spec(path) -> Spec` — schema check, canonical JSON, `spec_sha256`.
* `check_transcription(spec)` — §1.1.
* `to_d_form(coeffs, form) / to_theta_form(...)` — exact conversion (θ^j = Σ S(j,i) z^i D^i, Stirling numbers of the 2nd kind;
  inverse by triangular solve). Internal canonical form: d-form, primitive integer coefficients, positive leading content.
* `apply_transforms(op, chain)` — §1.2.
* `singular_factors(op)` — square-free factorisation over ℚ of the leading coefficient c_n(z), plus ∞. One entry per
  **irreducible factor** f (not per root): label = `"f:<coeff list>"`, display, degree, numeric roots (for loop labels).
* `local_exponents(op, f)` — indicial polynomial at a root of an irreducible f, computed **in ℚ[y]/(f)**: substitute
  z = α + t with α the class of y, take the lowest-order t-terms of each c_j, reduce mod f; exponents = roots of the indicial
  polynomial (over ℚ(α); report as exact strings, rational when they are). Replaces `exponents_simple_root`, which assumed the
  pattern {0, 1, …, n−2, x}. Point ∞ via the substitution z = 1/w. Fuchsian test at each factor and at ∞.
* `riemann_scheme(op)` — {label: exponents (with multiplicity), fuchsian: bool, count: deg f}.
* `apparent_points(scheme)` — exponents are distinct non-negative integers and differ from {0..n−1} (candidate apparent),
  **then** the series test: n independent holomorphic solutions exist (recurrence has no obstruction) ⇒ `apparent: true`;
  else `false`. Monodromy confirms (identity loop) in module 2.
* `fuchs_relation(scheme)` — Σ exponents over all singular points (with deg f multiplicity) vs C(n,2)(m − 2), m = number of
  singular points counted with ∞. Returns both sides.
* `frobenius_series(op, point, N)` — holomorphic solution at a MUM point (exponent 0 of multiplicity n or the K3 type
  {0,0,0,…}), recurrence solved exactly to order N, u0 = 1.
* `integrality(series, N) -> {"verdict": "PASS(N)" | "NOT_INTEGRAL", "first_nonintegral_index", "value_there", "first_terms"}`
  — same output shape as `K3_ASTRO_INTEGRALITY.json` `instances.*.order3` so the comparator can use the same keys.
* `sym2_root(op3)` — order 3 only. For monic L3 = D³ + p2 D² + p1 D + p0 solve monic L2 = D² + a1 D + a0 with
  Sym²(L2) = L3: a1 = p2/3, a0 = (p1 − 2a1² − a1′)/4, residual W = p0 − (4 a0 a1 + 2 a0′). Returns W (exact rational
  function), L2, and the partner series (holomorphic solution of L2, a0 = 1). W = 0 is the Almkvist–van Straten condition used
  by `check_k3_astro_symsquare.py`.
* `quadratic_relations(op, point, order)` — generalises `series_relations` (hard-coded order 5) to order n: Taylor basis at a
  regular point, the C(n+1, 2) products, kernel over ℚ; returns kernel dimension and the rank of each kernel form
  (rank of Sym² deficiency; orthogonal type ⇔ kernel 1, full rank n). Exact `Fraction` linear algebra.
* `pushdown(op, k)` / `pullback(op, k)` — §1.2.
* `negative_control(op, spec.monodromy.negative_control)` — the perturbed operator (exponents at the perturbed points
  reported) for modules 1 and 2.

### Certificate keys (`TBX_<NAME>_OPERATOR.json`)

`operator_d_form`, `operator_theta_form` (when the θ-form is polynomial), `transforms_applied`, `riemann_scheme`,
`fuchs_relation {lhs, rhs, holds}`, `apparent_points`, `mum_points` (labels whose exponents are one Jordan type), `series
{point, first_terms, N}`, `integrality {<variant label>: {order_n, partner}}`, `sym2 {W, L2, partner_first_terms}`,
`quadratic_relation {point, order, kernel_dim, rank}`, `pushdown {k, P_coefficients, common_factor, monomial_check}`,
`negative_control {…}`, `verdict`.

### Self-test (`python3 pfop.py --self-test`, target < 60 s)

* Positive: Apéry operator built from the spec `targets/apery.json` (transcription equality with
  `independent/apery_monodromy.sage:31`); Riemann scheme computed, Fuchs relation holds; order-3 series first terms equal
  `K3_ASTRO_INTEGRALITY.json` `instances.K3_no2_Apery.order3.first_terms` and PASS(60); sym2 W = 0 and partner first
  non-integral index equal to `instances.K3_no2_Apery.partner.first_nonintegral_index` with `value_there`; cosmo box Σ-model
  pushdown k = 2 equals `K3_ASTRO_COSMO_BOX_S_MODEL.json` `P_coefficients_s` (sympy equality) and `common_factor`.
* Negative (must fail as designed, self-test exits 0 only if it does): Apéry with 17θ² → 18θ² has W ≠ 0
  (`K3_ASTRO_SYMSQUARE.json` `controls` lists such a W ≠ 0 control); cosmo box q0 → q0 + Σ⁵ has quadratic kernel 0
  (`K3_ASTRO_COSMO_BOX_RIEMANN.json` `negative_control_kernel_dim_order40`); a deliberately non-Fuchsian operator
  (z³ D³ + 1) is reported non-Fuchsian at 0; a wrong transcription (one coefficient changed) is refused by
  `check_transcription`.

---

## 3. Module 2 — `monodromy.sage`

Sage + `ore_algebra`. CLI: `sage monodromy.sage --operator DIR/TBX_<NAME>_OPERATOR.json --spec S.json --out DIR`
→ `TBX_<NAME>_MONODROMY.json`. `sage monodromy.sage --self-test`.

### 3.1 Singular points and loops

* Finite singular points = all complex roots of c_n, as `QQbar` elements, from the integer coefficient list (no strings).
  Label = `"<factor label>#k"` with roots of each factor sorted by (Re, Im) as in the existing scripts (`roots_of`).
  Algebraic and irrational points (17 ∓ 12√2, roots of s² − 4s + 12, …) are handled by
  `ore_algebra.analytic.monodromy.monodromy_matrices(dop, base, eps, sing=[p])` (one star loop per point, as in
  `cosmo_box_s_monodromy.sage`); the base point is rational and must not be singular (checked).
* Loop at ∞: computed **independently** as `numerical_transition_matrix` along an explicit polygon: radial segment from the
  base to radius R > max|p| (path avoiding singular points, checked by distance ≥ margin), full counterclockwise circle of
  radius R (rational/Gaussian-rational vertices), and back. Then the toolbox searches the orderings of the finite loops
  whose product contains (ball containment) the ∞ loop (or its inverse) and records the matched order. Replaces the
  permutation-of-MUM hack of `apery_monodromy.sage`. Failure to match is reported (`infinity_order: null`), not fatal.
* Apparent points: loops whose matrix contains the identity (ball containment) are recorded as `apparent_confirmed` and
  dropped from the generator set.

### 3.2 Orbit basis from a MUM vector (certified)

* At the MUM loop M (spec `mum_point`), let m = size of the largest Jordan block of eigenvalue 1, **read from ranks**:
  m = smallest k with (M − 1)^k ⊇ 0 in balls (all entries contain 0) and (M − 1)^{k−1} with some entry not containing 0.
  For K3 type m = 3 (cosmo box: exponents {0,0,0,1,2}, so m = 3 although n = 5). MUM vector f = column of largest
  magnitude of (M − 1)^{m−1}.
* Orbit basis: BFS over loop words of length ≤ 2 (or the spec's explicit words) applied to f, accepting a vector iff the
  ball determinant of the Gram-free basis matrix (`det` of the n×k minor chosen by pivoting on midpoints) **does not contain
  0**. Recorded as `orbit_basis_words`.
* Change of basis X_g = B⁻¹ M_g B is computed **entirely in `ComplexBallField(working_prec_bits)`**.

### 3.3 Rational recognition inside balls (the only accepted pattern)

`recognise(ball)`: imaginary part must contain 0; candidate q from the continued fraction of the real midpoint with
denominator ≤ `max_denominator`; accept iff `real.contains_exact(q)` **and** radius < 10^`max_radius_exp10`. This is the
Apéry / banana-second-path pattern. The cosmo-box pattern (P built from `.mid()` in `ComplexField(300)`, test
|mid − q| < 1e-40) is **not** reproduced: the regression of the cosmo box under the stricter test is itself a check (it must
recover the same rationals as `K3_ASTRO_COSMO_BOX.json` `R_orbit_basis` up to the change of orbit basis, i.e. the same
invariants).

### 3.4 Exact layer (after recognition, QQ only)

* Relations: reflections (A² = 1, det −1, trace n − 2), unipotency index (A − 1)^m = 0 ≠ (A − 1)^{m−1}, identity at
  apparent points, the ∞ product.
* Invariant form: kernel over QQ of {Aᵀ B A = B, B symmetric} for all generators (the `cosmo_box_s_monodromy.sage` method,
  not the series-transport method); required dimension 1; signature by exact LDL over QQ; normalised to
  `lattice.sign_convention` by an overall sign.
* Orbit lattice of f: Z-span closure under generators and inverses (exact HNF over ZZ after clearing denominators),
  primitive Gram, det, Smith (Sage `elementary_divisors`), evenness. Same for every other MUM point.
* Optional (`lattice.subgroup_index`): Reidemeister–Schreier generators of the even-winding subgroup for a pushdown
  (generators {M_p, R0 M_p R0} as in `cosmo_box_s_monodromy.sage`), its orbit lattice, the image of both groups in O(A_L)
  (permutations of the discriminant group), and the index decision: 2 iff R0's image is outside the subgroup's image;
  word search fallback; else "undecided". Zassenhaus spinor-norm classes are recorded.
* Negative control: the perturbed operator (spec) must fail as `expect` says (count of failing entries reported).

### Certificate keys (`TBX_<NAME>_MONODROMY.json`)

`base_point`, `singular_points {label: str(CC)}`, `apparent_confirmed`, `max_ball_radius`, `worst_denominator`,
`infinity_order`, `orbit_basis_words`, `R_orbit_basis {label: rational matrix}`, `relations {label: type}`,
`invariant_form_orbit_basis`, `signature`, `mum_vectors {label: vector}`, `orbit_lattice {label: {basis, primitive_gram,
det, smith, even}}`, `subgroup_index {…}`, `negative_control {failing_entries}`, `verdict`.

### Self-test (`sage monodromy.sage --self-test`)

Positive: the quartic mirror spec (2 finite generators, fast): reflection + MUM relations, primitive det equal to
`K3_ASTRO_QUARTIC_MONODROMY.json` `orbit_lattice_det`, ∞ loop matched to a product of the finite loops. Negative: the spec's
control (4θ+3) → (5θ+3) must fail recognition (count > 0; the reference count is
`K3_ASTRO_QUARTIC_MONODROMY.json` `negative_control_failing_entries`, compared as "> 0", the exact count depending on the
basis). A third check: a fake "recognition" of a ball whose midpoint is shifted by 10^-35 must be refused (containment, not
closeness).

---

## 4. Module 3 — `lattice.py`

Pure Python, `Fraction` / `int`; rank n arbitrary. Sage is used only through `genus_helper.sage` (subprocess, JSON in/out)
for `Genus(G)`, `Genus(G1) == Genus(G2)` and the 2-adic symbol. CLI: `python3 lattice.py --monodromy DIR/TBX_<NAME>_MONODROMY.json
--spec S.json --out DIR` → `TBX_<NAME>_LATTICE.json`. `python3 lattice.py --self-test`.

### Functions (generalisations noted)

* `hnf(vectors)` — rank-n row HNF (generalises `olm.hnf_rows`, which is rank ≤ 3), canonical reduced form.
* `zspan`, `orbit_lattice(gens, start)` — rank n (generalises `au.zspan`, `au.orbit_lattice`).
* `det`, `inv`, `solve` — Bareiss / Fraction Gauss, rank n (replaces `olm.det3`, `olm.mat_inv3`).
* `smith(G)` — Smith normal form with transforms U G V = D (own implementation; cross-checked against
  `sympy.matrices.normalforms.smith_normal_form` in the self-test).
* `signature(G)` — exact LDL (Sylvester), rank n.
* `genus(G)`, `same_genus(G1, G2)` — via `genus_helper.sage`; if Sage is absent the field is `"unavailable"` and any
  comparison using it is reported as SKIP, never as pass.
* `parse_normal_form(blocks)` — "U", "U(k)", "<d>", "A2", "A2(k)", "E8(-1)", "H" (= U) → block-diagonal Gram.
* `split_U(G, f=None)` — rank n: primitive isotropic v of divisibility 1 (prefer the MUM vector f, else bounded search),
  partner w with v·w = 1 and w·w = 0, saturated complement C; recurse on C (another U) or finish with a bounded search for a
  basis of C with the target Gram (generalises `olm.split_U` (rank 3) and `split_and_search` of `cosmo_box_lattice.sage`
  (rank 5, complement rank 3)). Returns the unimodular M with Mᵀ G M = target, verified exactly; or `None` with the search box.
* `isometry_to(G, target, box)` — split_U then complement search; negative targets must return `None` AND, when the genus
  differs, the genus test is quoted as the reason (a bounded search alone is not a proof of non-existence; the certificate
  says which).
* `discriminant_form(G)` — A_L = L*/L via Smith, element list, q mod 2Z (even lattices), b mod Z.
* `isotropic_subgroups(A)` — **all** isotropic subgroups (closure-based enumeration, no order cap; generalises the
  order ≤ 8 enumeration of `cosmo_box_lattice.sage`), each with its stability under the given integral generators.
* `invariant_overlattices(G, gens)` — for each stable isotropic H: overlattice basis (HNF), Gram, det, Smith, evenness,
  genus, matching names from the spec's candidate list.
* Rank-3 binary-form model Γ0(N)+e (generalises `check_k3_astro_orbit_lattice_model.py`, `check_k3_astro_banana_link.py`,
  `check_k3_astro_f32_half_lattice.py`):
  * `form_action(g, N)`, `is_integral`, `bil(u, v, N)` — as `olm`, level is an argument everywhere.
  * `gamma0_generators(N)`, `atkin_lehner(N, e)`, `al_subgroups(N)` — as `olm`.
  * `involutions(N, e, K)` — the [[e a, b], [N c, −e a]] family of `check_k3_astro_f32_half_lattice.involutions`
    (e = 1: elliptic involutions; e ∥ N: W_e-type). Replaces the level-6-only `w3_involutions`.
  * `search_link(cusp_gen, reflections: list, N, types: list, K)` — k reflection generators (k = 1 for quartic/₃F₂, 2 for
    banana/Apéry); candidate tuples filtered by the trace invariants tr(M0 Mi), tr(Mi), tr(Mi Mj), tr(M0 Mi Mj); central sign
    of each reflection read from determinants (`sgn = det(R_i)·det(M(e_i))`); accept iff the intertwiner space is
    1-dimensional and invertible. Replaces `lk.search_link` (hard-coded `N_LEVEL = 6`, exactly 2 reflections).
  * `words_for(targets, letters, bounds)` — as `lk.words_for`, with the escalating bound loop and re-multiplication check.
  * `orbit_into_model(R, gens, P, N)` — as `check_k3_astro_f32_half_lattice.orbit_into_T`: index in T_N, content,
    primitive Gram, det, explicit U ⊕ ⟨2N⟩ splitting of T_N with Y² isotropic.
  * Exploratory mode (no prediction): scan N ≤ N_max and every AL subgroup; every hit is reported, the tier is X.

### Certificate keys (`TBX_<NAME>_LATTICE.json`)

`sign_convention`, `orbit_lattice {basis, primitive_gram, det, smith, signature, even, genus_2adic}` (per MUM point),
`normal_form {target, M, verified, negative_targets: {name: {found, genus_differs}}}`, `discriminant_group {invariants,
isotropic_subgroups_by_order, invariant_isotropic_subgroups_by_order}`, `invariant_even_overlattices [...]`,
`largest_invariant_even_overlattice`, and for rank 3 with a model: `model {level, atkin_lehner, link {s, e_i, P, sign_i,
admissible}, group_words, group_complete, index_in_T, content, det_primitive, splitting {d, M}, negative_models
{name: intertwiners}, cross_models {...}}`, `integral_matrices_for_lean {...}` (generators and form in the orbit-lattice
Z-basis, intertwiner scaled to integral primitive, model actions, split matrix, sub-lattice basis when index > 1, tampered
generator for the negative control), `verdict`.

### Self-test (`python3 lattice.py --self-test`, no Sage needed except for genus lines, which SKIP if absent)

Positive: (a) the orbit-lattice model table: for N ∈ {6, 7, 10} and every AL subgroup, index / content / d reproduce
`K3_ASTRO_ORBIT_LATTICE_MODEL.json` `levels.<N>.groups[atkin_lehner_added = …]` `index_in_T`, `content`,
`U_splitting_of_primitive.d`; (b) Apéry link from `K3_ASTRO_APERY_MONODROMY.json` `R_orbit_basis`: level 6, types (6, 6),
index 1, content 1, d = `K3_ASTRO_APERY_LATTICE.json` `splitting.d`; (c) cosmo box from `K3_ASTRO_COSMO_BOX.json`
`orbit_lattice_primitive_gram`: Smith = `orbit_lattice_smith`, isometry to the target named in
`K3_ASTRO_COSMO_BOX_LATTICE.json` `isometry.target`, isotropic-subgroup counts = `isotropic_subgroups_by_order` and
`invariant_isotropic_subgroups_by_order`. Negative (must fail as designed): (a) the determinant-4 matrix of
`check_k3_astro_orbit_lattice_model.py` is refused by `is_integral`; (b) no Apéry link with types (2, 2) or (3, 3);
(c) no isometry to U ⊕ U(4) ⊕ ⟨8⟩ and genus differs; (d) one tampered generator entry breaks form invariance.

---

## 5. Module 4 — `leangen.py`

CLI: `python3 leangen.py --lattice DIR/TBX_<NAME>_LATTICE.json --spec S.json --out DIR [--check] [--prove-scratch]`.
Writes `DIR/PROPOSED_<NAME>_LATTICE.lean` only (never into the repo; the coordinator copies after review).

### Functions

* `lean_matrix(M)` → `!![a, b; c, d]`; `lean_def(name, M, doc)`.
* `build_statements(lat, prefix)` — the statement families, each emitted only when its data exist, each **asserted in exact
  arithmetic in Python before writing** (the generator refuses to write a false statement):
  * `<P>-1 Statement_<P>_monodromy_relations`: reflections `R*R = 1 ∧ R.det = -1`; MUM `(A - 1)^m = 0 ∧ (A - 1)^(m-1) ≠ 0`;
    the ∞ product when matched.
  * `<P>-2 Statement_<P>_form_invariant`: `Aᵀ * formQ * A = formQ` for all generators, `formQ.det = d`.
  * `<P>-3 Statement_<P>_intertwining` (rank 3 + model): `interP * A = actX * interP` (with the central sign), model actions
    preserve `gramT`.
  * `<P>-4 Statement_<P>_index_one` (`interP.det = ±1 ∧ interPᵀ * gramT * interP = k • formQ`) or `Statement_<P>_index_<i>`
    (sub-lattice basis `subL`, `subL.det = ±i`, image of the orbit lattice equal to `subL` times the intertwiner, form on
    `subL` = content · primitive) — the banana PB-5 pattern.
  * `<P>-5 Statement_<P>_split_<name>`: `Mᵀ * G * M = target ∧ M.det = ±1` (U ⊕ ⟨2N⟩ for rank 3, the normal form for rank n).
  * `<P>-6 Statement_<P>_overlattice_<k>` (rank n with overlattices): the overlattice Gram is integral and even, its det.
  * `<P>-N Statement_<P>_negative_form`: tampered generator does not preserve `formQ`.
* Header: the same header contract as `gen_proposed_apery_lattice.py` (DRAFT, not validated, `def … : Prop` only, no
  theorem / `sorry` / `axiom`, provenance lines naming the toolbox certificates, "what these would certify" and "Not in
  Lean" paragraphs, Generated-by / Verified-by / Reviewed-by line).
* `--check`: regenerate in memory and compare byte-for-byte with the file in `--out`; exit 1 if different.
* `prove_scratch(lean_text, prefix, lean_project_root, scratch_dir)`: copies the generated text into
  `scratch_dir/Scratch_<NAME>.lean`, appends one `theorem scratch_<stmt> : <stmt> := by unfold <stmt> <defs…>; decide` per
  statement, runs `lake env lean -DmaxHeartbeats=… -DmaxRecDepth=… Scratch_<NAME>.lean` with `cwd = $LEAN_PROJECT_ROOT`
  (required env var: this worktree has no `.lake`; if unset the run is SKIP, never pass). Refuses any text containing
  `native_decide`, `sorry`, `axiom` or `admit`. Fallback for 5×5 goals that time out under `decide`: retry with
  `simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.det_succ_row_zero]` then `decide`; each statement's tactic and outcome
  is logged in `TBX_<NAME>_LEAN.json`. Nothing is written into the repository; results are a scratch check, not a proof of
  record (records go through `Statements.lean` + `K3AstroProofs.lean` after owner validation).

### Self-test (`python3 leangen.py --self-test`)

Positive: from the existing certificates `K3_ASTRO_QUARTIC_MONODROMY.json` + `K3_ASTRO_QUARTIC_LATTICE.json` (adapted into
the toolbox lattice shape by a loader), every integer matrix emitted equals the corresponding `!![…]` in
`k3_astro/PROPOSED_QUARTIC_LATTICE.lean` (parsed read-only, compared as integer matrices, names mapped). If
`LEAN_PROJECT_ROOT` is set, the scratch run proves all positive statements and the negative-control statement by `decide`.
Negative (must fail as designed): (a) a tampered generator makes `build_statements` raise before writing; (b) a scratch
theorem for a deliberately false statement (`formQ.det = d + 1`) fails to elaborate; (c) text with `native_decide` is refused.

---

## 6. Module 5 — `run_target.py`

CLI:
* `python3 run_target.py --spec targets/apery.json --out DIR [--skip-sage] [--lean-scratch]` — runs 1 → 2 (subprocess
  `sage toolbox/monodromy.sage …`) → 3 → 4, each step reading only the previous steps' certificates in `DIR`, stops at the first
  failing verdict; writes `AUDIT_<NAME>.md`.
* `python3 run_target.py --regression --out DIR` — runs the 5 regression specs (6 spec files: the cosmo box has a Σ- and an
  s-spec) and writes `TBX_REGRESSION.json`; exit 0 iff every expected comparison holds.
* `python3 run_target.py --self-test` — the quartic spec end to end into a temp dir (fast), plus negative controls.

### Regression comparator

* `--regression` **refuses `--skip-sage`** (exit 2): loading an existing `K3_ASTRO_*_MONODROMY.json` instead of recomputing
  would compare a certificate with itself. If Sage is unavailable, every monodromy- and lattice-derived entry is SKIP, never
  pass, and `TBX_REGRESSION.json` records the mode (`full` / `no_sage`).

* Expected values are **read from the cited certificate at run time** (`regression.expected[].certificate`, dotted `key`,
  list indices and selectors allowed, e.g. `levels.6.groups[atkin_lehner_added=[3]].index_in_T`). They are never copied
  into the spec.
* Normalisation before comparison: every scalar → `Fraction(str(v))` (certificates mix `"-24"`, `128`, `"1"`); lists
  element-wise; `"PASS(N)"` strings compared as strings; matrices compared as invariants (det, Smith, genus) unless
  `compare: "eq"` is explicitly set with the same basis convention; polynomial strings compared with `sympy_eq`.
* Model level and sign convention are part of each expected entry (`note`): an index is meaningless without its level
  (the ₃F₂ certificate has index 1 at level 4 and `conjugate_model_level2.index_in_T2` = 4 at level 2), and a genus without
  its sign convention ((2,1) for rank 3; (3,2) orbit convention for the cosmo box, K3 convention = the negative).
* A key the toolbox does not reproduce is listed explicitly with `compare: "not_reproduced"` and a reason; it is never
  silently dropped.

### French audit skeleton (`AUDIT_<NAME>.md`)

```
# Audit <NAME> (boîte à outils K3-Astro) — <tier>
## Objet
## Entrées épinglées            (opérateur, source article fichier:ligne, transcription du dépôt, transformations)
## Prédiction fixée avant le calcul   (texte + commit, ou « aucune : exploratoire (tier X) »)
## Ce qui a été calculé          (table : invariant | valeur | certificat : clé)  — chaque nombre vient d'un certificat
## Contrôles négatifs            (table : contrôle | attendu | obtenu)
## Comparaison avec la prédiction / avec les certificats existants
## Lean (brouillon)              (énoncés PROPOSED, résultat du runner scratch ou SKIP)
## Ce que ce module ne prouve pas
- La reconnaissance des rationnels se fait à l'intérieur de boules certifiées (rayon < 10^-40, dénominateur ≤ 10^8) :
  que ces matrices SOIENT la monodromie de l'opérateur est l'étape de reconnaissance, pas un théorème.
- Le réseau d'orbite d'un vecteur MUM n'est pas le réseau transcendant T, sauf si le groupe est le groupe complet (indice 1
  dans le modèle) ; T cité reste de tier L.
- L'intégralité est PASS(N), une évidence finie, dépendante de la normalisation.
- Les énoncés Lean sont des `def … : Prop` non validés ; une preuve scratch par `decide` n'est pas une preuve de record.
- Aucune affirmation physique sur le corrélateur ; aucun lien avec le programme K3-DarkMatter.
- Producteur = vérificateur.
## Provenance                    (spec_sha256, certificats, commandes, Generated-by / Verified-by / Reviewed-by)
```

Every value in the tables is filled by the code from the certificates; the prose sections are left as `<!-- à rédiger -->`.

### Self-test

Positive: the quartic spec end to end (`--skip-sage` uses the existing `K3_ASTRO_QUARTIC_MONODROMY.json` through the loader
when Sage is absent, reported as such) and its regression entries pass. Negative (must fail as designed): (a) the same spec
with the model level changed to 3 makes the comparator report a mismatch (exit ≠ 0 captured); (b) `--out
k3_astro/certificates` is refused; (c) an `expected` key missing from the certificate is reported as a comparator error, not
a pass.

---

## 7. The five regression targets

Conventions: "cert X: key" = file `k3_astro/certificates/X`, dotted key. Rank 3 targets use sign convention (2,1) (dets are
negative); the cosmo box uses the orbit convention (3,2). The level of every index is stated.

### R1 — banana equal mass, BKV operator / Domb template (10,4,64,0)

* Operator: d-form in t, BKV arXiv:1406.2664 eq. (2.2.2) p. 9; repo transcription `k3_astro/independent/banana_second_path.sage:35`.
  Base t = 1 (as the second path). Transforms for integrality: `invert` (z = 1/t), `gauge` a = 1 (y = z F); the transformed
  θ-form must equal the Cooper template with `K3_ASTRO_LATTICE.json: families.k3astro_banana_domb.template_params`.
* Model: level 6, AL {3}, reflection types (3, 3), cusp word = loop at t = ∞ (z = 0), i.e. the inverse product of the finite
  loops (`K3_ASTRO_BANANA_AUDIT.json: paths.path2_ore_algebra_order3.cusp_generator`). Negative models: types (2, 2) and a
  tampered generator (as `check_k3_astro_banana_link.py`).
* Expected:
  * `K3_ASTRO_BANANA_SECOND_PATH.json`: `orbit_lattice_det`, `orbit_lattice_smith_nontrivial`, `u_splitting.gram_after`
    (genus compare), `maximally_unipotent_products` (non-empty), `negative_control.failing_entries` (> 0).
  * `K3_ASTRO_BANANA_AUDIT.json`: `paths.path2_ore_algebra_order3.per_cusp.<cusp>.{index_in_T, content, det_primitive}` for
    both cusps, and `…equals_model_Gamma0_6_plus_3_orbit_of_Y2` (true at one cusp only); `groups.computed` (AL set {3}).
  * `K3_ASTRO_BANANA_LINK.json`: `lattice.index_in_U_plus_12`, `lattice.content`, `lattice.primitive_form`, `group.equal_to_Gamma0_6_plus_3`.
  * `K3_ASTRO_INTEGRALITY.json`: `instances.K3_banana_U+<12>.order3.{verdict, first_terms}`, `…partner.{verdict, first_terms}`.
  * `K3_ASTRO_ORBIT_LATTICE_MODEL.json`: `levels.6.groups[atkin_lehner_added=[3]].{index_in_T, content, U_splitting_of_primitive.d}`.
  * Not reproduced: `K3_ASTRO_LATTICE.json` path 1 (K3-DarkMatter U1 pipeline on the order-2 partner) — out of scope.

### R2 — Apéry

* Operator: θ-form in z, KNSP arXiv:2401.07899 eq. (14) = Vanhove arXiv:2612.06116 eq. (68); repo transcription
  `k3_astro/independent/apery_monodromy.sage:31`. Base z = 1/100. Negative control 17θ² → 18θ².
* Model: level 6, AL {6}, types (6, 6), cusp word "0"; negative models types (2, 2), (3, 3).
* Prediction: `K3_ASTRO_APERY_MONODROMY.json: prediction_fixed_before_run` (tier: confirmation).
* Expected: `K3_ASTRO_APERY_MONODROMY.json`: `orbit_lattice_det`, `orbit_lattice_primitive_gram` (genus),
  `maximally_unipotent_products` (non-empty ⇒ ∞ is MUM), `negative_control_failing_entries` (> 0);
  `K3_ASTRO_APERY_LATTICE.json`: `index_in_T` (level 6), `content`, `splitting.d`, `group_words` (all targets found);
  `K3_ASTRO_INTEGRALITY.json`: `instances.K3_no2_Apery.order3.verdict`, `…partner.{first_nonintegral_index, value_there}`;
  `K3_ASTRO_ORBIT_LATTICE_MODEL.json`: `levels.6.groups[atkin_lehner_added=[6]].index_in_T`.

### R3 — quartic mirror (K_A = X4)

* Operator: θ-form in x, Klemm–Lerche–Mayr hep-th/9506112 operator table; repo transcription
  `k3_astro/independent/quartic_monodromy.sage:31`. Base x = 1/512. Negative control (4θ+3) → (5θ+3).
* Model: level 2, AL {2}, types (2), cusp word "0"; negative models: level 2 type (1) (det-1 elliptic), level 1 type (1).
* Prediction: `K3_ASTRO_QUARTIC_MONODROMY.json: prediction_fixed_before_run`.
* Expected: `K3_ASTRO_QUARTIC_MONODROMY.json`: `orbit_lattice_det`, `negative_control_failing_entries` (> 0);
  `K3_ASTRO_QUARTIC_LATTICE.json`: `index_in_T` (level 2), `content`, `splitting.d`, `link.sign`, `group_words` (keys
  complete), `negative_controls.*.intertwiners` (= 0).

### R4 — ₃F₂(½,½,½) (K_C = X_{2,2,2})

* Operator: θ-form in x, θ³ − 8x(2θ+1)³, Klemm–Lerche–Mayr hep-th/9506112; repo transcription
  `k3_astro/independent/f32_half_monodromy.sage:31` (the line is `op(c3)` with c3 = 2 the operator; the spec stores the
  expanded integer coefficients and the transcription check evaluates `op(2)`). Base x = 1/128.
* Model: level 4, AL {4}, types (4), cusp word "0"; negative models level 2 type (2), level 8 type (8); cross model level 2
  type (1) (reported: index and det).
* Prediction: `K3_ASTRO_F32_HALF_MONODROMY.json: prediction_fixed_before_run`.
* Expected: `K3_ASTRO_F32_HALF_MONODROMY.json`: `orbit_lattice_det`; `K3_ASTRO_F32_HALF_LATTICE.json`: `index_in_T`
  (level 4), `content`, `splitting.d`, `link.sign`, `conjugate_model_level2.{index_in_T2, det_primitive}` (level 2),
  `negative_controls.{W2_level2, W8_level8}.intertwiners` (= 0), `wrong_type_level4_candidates`.

### R5 — cosmological box 𝓛₅ (McCune–Schwartz), Σ-model and s-model

* Operator (Σ): d-form, arXiv:2610.38725 appendix B eq. (eq:L5), appB_box.tex l. 172–183; repo transcription
  `k3_astro/check_k3_astro_cosmo_box.py:33-38` (q5 … q0). Base Σ = 1/2; MUM point Σ = 1; sign convention (3,2).
  Negative control q0 → q0 + Σ⁵ (`expect: no_quadratic_relation`, and recognition failure reported).
* Operator (s): **not retyped** — `transforms: [{"kind": "pushdown", "k": 2}]` applied to the Σ-spec; base s = 1/4; MUM s = 1;
  `subgroup_index {pushdown_even_winding, k = 2, center 0}`. Negative control P0 → P0 + s⁴.
* Tier: X (no lattice printed in the source).
* Expected (Σ):
  * `K3_ASTRO_COSMO_BOX_RIEMANN.json`: `riemann_scheme` (by factor; the toolbox's per-factor labels are mapped through the
    factor polynomial), `fuchs_sum`, `quadratic_relation.{kernel_dim, rank}`, `negative_control_kernel_dim_order40`.
  * `K3_ASTRO_COSMO_BOX.json`: `orbit_lattice_det`, `orbit_lattice_smith`, `orbit_lattice_signature`, `orbit_lattice_even`,
    `candidate_genus` (genus compare with the named form), `unipotent_0_norms_N_N2_N3` (loop at 0 = identity),
    `apparent_points` (count; loops = identity), `worst_denominator` (informational).
  * `K3_ASTRO_COSMO_BOX_LATTICE.json`: `isometry.target` (an explicit isometry is found), `isotropic_subgroups_by_order`,
    `invariant_isotropic_subgroups_by_order`, `largest_invariant_even_overlattice.{det, genus_of}`,
    `orbit_spans.orbit(f(Σ=-1)).index_in_L` (other MUM point).
* Expected (s):
  * `K3_ASTRO_COSMO_BOX_S_MODEL.json`: `P_coefficients_s` (sympy_eq), `common_factor`, `riemann_scheme_s`, `fuchs_sum`,
    `quadratic_relation_s.{kernel_dim, rank}`.
  * `K3_ASTRO_COSMO_BOX_S_MONODROMY.json`: `orbit_lattice_Gs.{det_primitive, smith}`, `orbit_lattice_GSigma_det_primitive`,
    `index_Gs_over_GSigma`, `discriminant_group.invariants`, `spinor_norm_classes_zassenhaus`.

---

## 8. Reuse map (read, never modified; generalisation stated)

| existing | toolbox | generalisation |
|---|---|---|
| `check_k3_astro_orbit_lattice_model.py` (`form_action`, `gamma0_generators`, `atkin_lehner`, `al_subgroups`, `split_U`, `hnf_rows`) | `lattice.py` | level argument everywhere; HNF/det/inv rank n; `split_U` recursive rank n |
| `check_k3_astro_banana_link.py` (`intertwiners`, `search_link`, `words_for`, `normalise`, `nullspace`) | `lattice.py` | `search_link` loses `N_LEVEL = 6` and the fixed 2 reflections: k reflections, level and types from the spec |
| `check_k3_astro_banana_audit.py` (`zspan`, `orbit_lattice`, `analyse_in_T`, `kernel_vec`) | `lattice.py` | rank n; level argument |
| `check_k3_astro_f32_half_lattice.py` (`involutions(n, e)`, `search`, `orbit_into_T`) | `lattice.py` | the template for the general link search (1 reflection) |
| `check_k3_astro_apery_lattice.py`, `check_k3_astro_quartic_lattice.py` | `lattice.py` + `run_target.py` | prediction / negative-model blocks become spec fields |
| `check_k3_astro_cosmo_box.py` (`indicial_at`, `exponents_simple_root`, `series_relations`) | `pfop.py` | exponents over ℚ[y]/(f) per irreducible factor; quadratic relations for any order |
| `check_k3_astro_cosmo_box_s_model.py` (`pushdown`) | `pfop.py` | any order, any k, plus pullback |
| `check_k3_astro_integrality.py`, `check_k3_astro_symsquare.py` | `pfop.py` | Frobenius series from the operator (not from a template recurrence); sym² root for any order-3 operator |
| `independent/apery_monodromy.sage`, `quartic_…`, `f32_half_…`, `banana_second_path.sage` (`recognise`, explicit loops, orbit basis) | `monodromy.sage` | star loops for any singular set; recognition kept (ball containment); ∞ loop independent |
| `independent/cosmo_box_monodromy.sage`, `cosmo_box_s_monodromy.sage` (`monodromy_matrices`, exact invariant form, R–S subgroup, O(A_L) image) | `monodromy.sage` | MUM vector from the Jordan block size; recognition **replaced** by ball containment |
| `independent/cosmo_box_lattice.sage` (`split_and_search`, overlattices) | `lattice.py` | rank n, no order cap on isotropic subgroups |
| `gen_proposed_{banana,apery,quartic}_lattice.py` | `leangen.py` | name prefix and statement families from the certificate; same header contract; `--check` |

---

## 9. Order of work (J1 → J2) and the loop

1. `common.py`, `lattice.py` (pure Python, fastest feedback; its self-test uses only existing certificates).
2. `pfop.py`.
3. `monodromy.sage` (quartic first, then the others).
4. `leangen.py`.
5. `run_target.py` + the 6 spec files; `--regression`.

J1 is green when the 5 self-tests exit 0 (each including its negative control failing as designed). J2 is green when
`run_target.py --regression` exits 0 with every expected entry either matched or explicitly `not_reproduced` with a reason.

---
Generated-by: Claude Opus 5.5 (architect step) | Verified-by: — (design, nothing computed) | Reviewed-by: T0 N
