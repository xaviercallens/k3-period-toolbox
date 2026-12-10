# k3-period-toolbox

Certified monodromy and lattice tools for **K3 Picard–Fuchs operators** from Feynman integrals and cosmological
correlators.

You give it a linear differential operator, for example one printed in a paper. It returns:
- the Riemann scheme and series integrality checks (exact arithmetic, sympy);
- the monodromy, computed with certified ball arithmetic (SageMath + `ore_algebra`), each entry recognised as an exact
  rational strictly inside its ball;
- the orbit lattice of the point of maximal unipotent monodromy, its genus and its monodromy-invariant even
  overlattices;
- optionally, Lean 4 statements for the integer arithmetic.

**Status: exploratory.** The outputs are reproducible computations and recognitions, not theorems about the geometry.
In particular, the toolbox does not identify a transcendental lattice by itself. Read
[What this toolbox does not prove](k3_astro/toolbox/README_EN.md#9-what-this-toolbox-does-not-prove) before quoting any
output.

## Start here

- **Guide:** [`k3_astro/toolbox/README_EN.md`](k3_astro/toolbox/README_EN.md) — install, a five-minute quickstart, and a
  worked example on the order-5 operator 𝓛₅ of the one-loop cosmological box (McCune–Schwartz, arXiv:2610.38725).
- **Specification:** [`k3_astro/toolbox/DESIGN.md`](k3_astro/toolbox/DESIGN.md). The French maintainers' notes are in
  [`k3_astro/toolbox/README.md`](k3_astro/toolbox/README.md).
- **Template for a new operator:** [`k3_astro/toolbox/examples/minimal_new_operator.json`](k3_astro/toolbox/examples/minimal_new_operator.json).

## Regression targets

Before release, `run_target.py --regression` reproduces, with no mismatch, the reference certificates in
`k3_astro/certificates/` for six specs:
- the equal-mass banana (Bloch–Kerr–Vanhove);
- the Apéry–Fermi family;
- the quartic mirror;
- ₃F₂(½,½,½);
- the McCune–Schwartz box, in the variables Σ and s = Σ².

The runs are byte-identical across repetitions. These certificates were produced by separate scripts in the source
repository; see [`PROVENANCE.md`](PROVENANCE.md).

## Requirements

- Python ≥ 3.10, with sympy and mpmath (`k3_astro/toolbox/requirements.txt`).
- SageMath with `ore_algebra`, for the monodromy. Tested with SageMath 9.5.
- Optional: a Lean 4 Lake project with Mathlib, for the Lean scratch proofs.

## Licence and citation

MIT (see [`LICENSE`](LICENSE)). SageMath and `ore_algebra` are separate projects under their own licences and are not
distributed here. To cite, see [`CITATION.cff`](CITATION.cff).

Contributions are welcome, especially operators from your own work. Please open an issue with the operator and the
paper it comes from.
