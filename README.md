# Pairwise local optimality and rigidity in Gaussian k-means

Lean 4 companion to [Pairwise local optimality and rigidity in Gaussian k-means](https://hexagonmath.org/abs/2612.04928) by Joshua Nunley. This is version [v3.0.0](https://github.com/joshnunley/gaussian-k-means-rigidity/tree/v3.0.0), the companion to version 3 of the paper. Version [v2.0.0](https://github.com/joshnunley/gaussian-k-means-rigidity/tree/v2.0.0) contains the 88 population modules from [v1.0.0](https://github.com/joshnunley/gaussian-k-means-rigidity/tree/v1.0.0) and 195 modules on joint training scores for Gaussian two-means. Version `v3.0.0` adds 104 modules. They prove the joint sample theorems without the hypotheses that `v2.0.0` leaves open, and the sharp estimate for three fits. The last module collects the numbered population results in the form of the paper.

**Coverage.** Every numbered theorem and lemma of the paper is proved in Lean. The population results, Theorems 1 to 3 and Lemmas 4 to 9, are stated one by one in [PopulationStatements.lean](lean/PopulationStatements.lean). Theorems 10 to 13 concern joint training scores and include the algorithm with a limited number of matrix products. Their final statements are in [JointSampleTheorems.lean](lean/JointSampleTheorems.lean) and [JointThreeFits.lean](lean/JointThreeFits.lean), and the [joint-fit guide](JOINT.md) explains them. The results concern feasible training scores. They give no guarantee for the terminal score of ordinary sample Lloyd iteration.

The population entry point is [GaussianQuantization.lean](lean/GaussianQuantization.lean). The namespace is `Lloyd.Geometry`, with analytic helpers in `Lloyd.Gauss`, `Lloyd.Soft` and `Lloyd.Face`. The code is separate from the TeX source. The manuscript and the code use the same labeled model, including coincident sites in the optimization theorems. No upstream quantization formalization or separate numerical certificate is a premise of the proof.

## Reproducing the build

Run `shasum -a 256 -c SHA256SUMS` in the project root to check the recorded files. Expect one OK per listed file.

Use elan with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. To obtain dependencies on a fresh machine and check the code, run these commands from a fresh clone.

```sh
cd lean
lake update
lake exe cache get
sh check.sh
```

The recorded run used an existing Mathlib checkout and its compiled dependencies at that revision. To use an equivalent checkout, set `MATHLIB_PACKAGES` to the absolute path of the directory containing mathlib and its sibling packages, then run `sh check.sh`. Leave `LEAN_BUILD_DIR` unset for a fresh temporary build. The script checks 387 project files in the order in `modules.txt`, with warnings treated as errors. It needs no project objects from an earlier build. Supplying file names to the script is for development with a populated build directory.

See [the build log](logs/lean.log) for 577 axiom reports. Every listed dependency belongs to the set `propext`, `Classical.choice`, `Quot.sound`. The source was also checked for proof placeholders, new axioms and native decision shortcuts. The recorded platform is a Big Red 200 Linux compute node. The recorded run compiled independent files in parallel, with the same options and in a new directory. This repository does not bundle the Lean toolchain or Mathlib. The printed dependencies identify proof assumptions. Correspondence between the formal definitions and the paper requires a separate check.

## Population results

[PopulationStatements](lean/PopulationStatements.lean) has one declaration for each numbered result: `pairwise_optimality` (Theorem 1), `dimension_stability` (Theorem 2, with `stable_gram` for the last assertion), `face_rigidity` (Theorem 3), `offset_lemma` (Lemma 4), `gain_lemma` (Lemma 5), `midpoint_integration` and `midpoint_integration_line` (Lemma 6), `section_strictness` (Lemma 7), `smoothing_lemma` (Lemma 8) and `deficit_lemma` (Lemma 9). They follow from the modules in the table.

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

The population results are checked through their main theorems. The square example and the discussion of a classical Hessian formula are for exposition. The paper includes a self-contained bibliography. No numerical calculation or example is used as a premise of the formal proofs.


## Audit of individual statements

In addition to the selected reports printed during the main build, [AllStatements.lean](checks/AllStatements.lean) requests the axiom dependencies of 2,341 named proofs. See [the supplemental log](logs/statements.log). The audit used the objects of the same clean build. Its source commands are only imports and axiom requests. The inventory covers 531 named population proofs, 841 named joint proofs of `v2.0.0`, 408 named proofs in the 47 new joint modules and 550 in the 56 modules on matrix products and 11 in the summary of the population results. It excludes generated declarations and definitions.

For an independent rerun, after preparing the dependencies in `lean`, use a temporary copy of the reporting file and run the following commands from the repository root.

```sh
(
  set -eu
  cd lean
  test ! -e AllStatements.lean
  cp ../checks/AllStatements.lean AllStatements.lean
  trap 'rm -f AllStatements.lean' EXIT
  sh check.sh $(cat modules.txt) AllStatements.lean
)
```

Expect a zero exit status and 2,341 reports after `Checking AllStatements.lean`, each using only the three standard axioms above. No command produces numerical evidence for a theorem.

## Provenance

Joshua Nunley directed the research and selected the questions. OpenAI Codex (GPT-6) contributed extensively to the mathematics, proofs, Lean formalization, writing and automated checks. Claude (Anthropic) formalized Theorem 12 and the remaining parts of Theorems 10, 11 and 13 in Lean after `v2.0.0` (48 of 387 modules, including the summary of the population results), working from the written proofs by OpenAI Codex. The lower bound in Theorem 12 is proved in Lean by a different argument, described in the [joint-fit guide](JOINT.md#three-fits). The 56 modules `Access*.lean` are copied from the [companion](https://github.com/joshnunley/projection-access) of another paper by the same author and are credited there. Separate model reviews informed the exposition and bibliography. The population face comparison builds on the [preprint sponsored by Toru Tanaka](https://hexagonmath.org/2612.03848v1). The population results appeared in [version 1](https://hexagonmath.org/abs/2612.04928v1). The contributor reports the extent of human checking separately in the revision declarations. Automated checks and model reviews supply no human attestation.
