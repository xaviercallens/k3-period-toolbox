# Provenance

This repository is a standalone extract of `k3_astro/toolbox/` from
[SocrateAI-DualScaleTopologicalUniverseModel-LeanProposal](https://github.com/xaviercallens/SocrateAI-DualScaleTopologicalUniverseModel-LeanProposal),
branch `k3-astro/toolbox-open-source-2026-12-10`, commit `9050d82`. That branch builds on `main` at `61aed5f`.

The directory layout `k3_astro/…` is kept so that the code's relative paths are unchanged. Besides the toolbox itself,
the extract contains only the files that the toolbox reads:

| Path | Why it is here |
|---|---|
| `k3_astro/certificates/K3_ASTRO_*.json` (18 files) | reference values for the regression and the self-tests |
| `k3_astro/independent/*.sage` (4 files) | operator transcriptions checked by `pfop.py` |
| `k3_astro/check_k3_astro_{cosmo_box,symsquare,orbit_lattice_model}.py` | operator transcription, Sym² normalisation, model functions used by `leangen.py` |
| `k3_astro/gen_proposed_*.py`, `k3_astro/PROPOSED_{BANANA,QUARTIC}_LATTICE.lean` | reference generators and outputs used by the `leangen.py` self-test |

These reference files are copied unchanged and are not developed here.

**Verification of this extract (2026-12-10).** The extract was tested as a fresh repository:

| Check | Exit code |
|---|---|
| `common.py`, `pfop.py`, `lattice.py`, `run_target.py`, `genus_helper.sage` and `monodromy.sage` self-tests | 0 each |
| `leangen.py` self-test with no Lean project | 3 (SKIP) |
| `leangen.py` self-test with a Lean project | 0 |
| `run_target.py --regression --no-lean-scratch` | 0 |
| `run_target.py --regression` with a Lean project | 0 |

The regression run with a Lean project was byte-identical to the same run in the source repository, excluding RUNINFO and
logs.

Producer = verifier: no independent party has checked the toolbox.
