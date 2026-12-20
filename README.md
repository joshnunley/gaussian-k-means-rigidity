# Pairwise local optimality and rigidity in Gaussian k-means

The Lean entry point is [GaussianQuantization.lean](lean/GaussianQuantization.lean). The namespace is `Lloyd.Geometry`, with analytic helpers in `Lloyd.Gauss`, `Lloyd.Soft` and `Lloyd.Face`. The code is separate from the TeX source. The manuscript and the code use the same labeled model, including coincident sites in the optimization theorems. No upstream quantization formalization or separate numerical certificate is a premise of the proof.

## Reproducing the build

Use elan with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. To obtain dependencies on a fresh machine and check the code, run these commands from a fresh clone.

```sh
cd lean
lake update
lake exe cache get
sh check.sh
```

The recorded run used an existing Mathlib checkout and its compiled dependencies at that revision. To use an equivalent checkout, set `MATHLIB_PACKAGES` to the absolute path of the directory containing mathlib and its sibling packages, then run `sh check.sh`. Leave `LEAN_BUILD_DIR` unset for a fresh temporary build. The script checks 88 project files in the order in `modules.txt`, with warnings treated as errors. It needs no project objects from an earlier build. Supplying file names to the script is for development with a populated build directory.

See [the build log](logs/lean.log) for 146 axiom reports. Every listed dependency belongs to the set `propext`, `Classical.choice`, `Quot.sound`. The source was also checked for proof placeholders, new axioms and native decision shortcuts. The recorded platform is macOS on Apple silicon. This repository does not bundle the Lean toolchain or Mathlib. The printed dependencies address proof assumptions, not the adequacy of the chosen definitions.

## What to inspect

| Paper | Formal entry or files | Check |
|---|---|---|
| Eq. (1) and the model | GaussianExpectation, GaussianObjective, GaussianDistortion, IndependentMaximum, OptimalScale | Gaussian normalization, coordinate independence, minimum squared distance, factor of two, expected maximum and scale |
| Theorem 1 | `classification`, `min_exists`, `optimal_orbit` | `PairLocal` in PairwiseOptima tests each pair with all other sites frozen. There is no generic-position or starting-tuple hypothesis. |
| Theorem 2 | `sharp_bound`, `strict_below`, `pair_dimension`, `strict_growth`, `stable_gram` | Full affine dimension includes the zero space. The growth theorem compares explained variance in a product with a fresh real coordinate. The stability modulus is existential, uniform in dimension for fixed labels. |
| Theorem 3 | `centroidal_tests`, `gaussian_rigidity`, `two_site_escape` | Distinct sites and the cell first moments are explicit here. The escape theorem assumes a specified spare unit vector and failure of the optimal Gram condition. It gives one velocity vector for both signs of the step. |
| Offsets and the lower expansion | OffsetDerivative, FaceAction, OffsetGrid, GridLimit, IntegratedChange, IntegralTruncation, TwoSiteEscape | Mixed signs in the thresholds, lower bounds from the support grid, independent normal exchange and truncation of the nonnegative excess |
| Gaussian midpoint and strictness | GaussianTransport through GaussianEquality | Transport on the line, tensorization, approximation by distance penalties, cuts and equality of closed sets |
| Face comparison | SoftSections, SmoothedMass, CorrectedMoments, SmoothSegment, FaceDeficit | `axis_limit` proves the corrected limits using the one-rival strip support. The two axes are compared at equal singular tails. |
| Limit and rigidity | LiftLimit, TrueLimits, GaussianLayers, GaussianRigidity | The abstract sequence of approximations is instantiated by smoothing the other competitors in the original space. `Stream.data` supplies every field to `rigidity`. The first pass makes every facet positive. The second pass enforces equality on sections. |
| Existence and stability | GaussianExistence, NearCompactness, GramTransfer, CompactCoordinates, UniformStability | Compactification of each site and compression to the number of labels |

The accompanying work is checked through the main theorems. The square example and the discussion of a classical Hessian formula are for exposition. The paper includes a self-contained bibliography. No numerical calculation or example is used as a premise of the formal proofs.

## Provenance

Joshua Nunley directed the research and selected the questions. OpenAI Codex (GPT-6) contributed extensively to the mathematics, formalization and automated checks. The face comparison builds on the [preprint sponsored by Toru Tanaka](https://hexagonmath.org/2612.03848v1). The main results here concern ordinary Gaussian quantization and pairwise local optimality. Some parts of this contribution have been checked and understood by a human. No independent human review of the full proof is claimed.
