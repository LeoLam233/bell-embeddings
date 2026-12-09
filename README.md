# Classical simulation and Bell embeddings by independent source copies

**Dehao Lin**  
School of Physics, Sun Yat-sen University, Guangzhou, China  
[lindh9@mail2.sysu.edu.cn](mailto:lindh9@mail2.sysu.edu.cn)

[Preprint PDF](paper/bell-embeddings.pdf) · [LaTeX source](paper/bell-embeddings.tex) · [v1.0.0 preprint](https://github.com/LeoLam233/bell-embeddings/releases/tag/v1.0.0) · [v1.1.0 Lean release](https://github.com/LeoLam233/bell-embeddings/releases/tag/v1.1.0)

## Results

In a finite network of independent sources, reduce the supports to the distinct maximal nonempty supports and give each isolated party a private source. The resulting incidence rows are laminar when any two are disjoint or nested. The paper shows that laminarity is equivalent to classical simulation for every finite choice of output alphabets, closedness of the finite-dimensional quantum set for every such choice, and decidability of exact closure membership for real algebraic tables at each fixed choice of alphabets.

At a crossing, two independent sources supply the settings of a bipartite Bell behavior and a common source supplies the shared state. The proof uses independent copies of other sources to recover each setting from a single share. The inverse estimate in total variation has constant $k+\ell+1$ for setting sources with $k$ and $\ell$ recipients. Four outputs per party suffice to exhibit nonclassicality, and a three-setting Bell result gives nine outputs per party for nonclosedness.

## Lean formalization

The [Lean project](formalization/) covers the paper's original proofs at the B-level literature boundary described below. The table gives entry points into the `BellEmbeddings` namespace. The [release-root list](formalization/release-roots.txt) identifies all 69 reviewed declarations, and the [source-level scope notes](formalization/SEMANTIC-AUDIT.md) describe their relation to the manuscript.

| Manuscript result | Representative Lean declarations |
| --- | --- |
| Theorem 1.1, four-way classification | [`PaperMain.classification`](formalization/BellEmbeddings/PaperMain.lean), [`ClassificationStatement.classification_proved_implications`](formalization/BellEmbeddings/ClassificationStatement.lean) |
| §§1–2, source reduction, forest simulation and common-seed bound | [`CH_reduced_eq`, `QH_reduced_eq`](formalization/BellEmbeddings/Reduction.lean), [`Forest.raw_forest_simulation`](formalization/BellEmbeddings/Forest.lean), [`Forest.conditional_common_seed_card_bound`](formalization/BellEmbeddings/ForestSharedSeed.lean) |
| §3, classical and quantum readout from one share | [`Readout.classical_paper_readout`, `Readout.quantum_paper_readout`](formalization/BellEmbeddings/ReadoutPaper.lean) |
| §4, robust Bell embedding and its image, closure and distance corollary | [`Crossing.iota_isometry`](formalization/BellEmbeddings/Crossing.lean), [`Crossing.robust_bell_embedding`, `Crossing.iota_mem_closure_QH_iff`, `Crossing.quantum_distance_bounds`](formalization/BellEmbeddings/QuantumInverse.lean), [`Crossing.iota_mem_CH_iff`, `Crossing.classical_distance_bounds`](formalization/BellEmbeddings/ClassicalInverse.lean) |
| §§5.1–5.2, finite-output separation, nonclosedness and dimension divergence | [`Classification.CHSH.raw_network_witness`](formalization/BellEmbeddings/Classification.lean), [`Classification.CHSH.four_triples_example`](formalization/BellEmbeddings/FourTriplesExample.lean), [`NonclosureApplications.Frame.five_witness`, `NonclosureApplications.Frame.nine_witness`](formalization/BellEmbeddings/NonclosureApplications.lean), [`QuantumCompactness.largestShare_tendsto_atTop`](formalization/BellEmbeddings/Compactness.lean) |
| §5.3, exact algebraic decision problem | [`Algebraic.Raw.laminar_closure_membership_decidesOn`](formalization/BellEmbeddings/Algebraic.lean), [`FixedEncoding.fixed_crossing_reduction`](formalization/BellEmbeddings/FixedEncoding.lean), [`PaperMain.fixed_membership_iff_laminar`](formalization/BellEmbeddings/PaperMain.lean) |
| Appendix A, five-setting algebraic endpoint and its approximants | [`FiveLimit.table_coordinate_tendsto`, `FiveLimit.endpoint_not_in_Cq`, `FiveLimit.coordinates_mem_quadratic`](formalization/BellEmbeddings/Limit.lean) |

### B-level literature boundary

[`BellEmbeddings.PaperMain.FMS1_1_Cqa`](formalization/BellEmbeddings/PaperMain.lean) expresses the finite-dimensional closure case of Fu, Miller and Slofstra, *The membership problem for constant-sized quantum correlations is undecidable*, [Theorem 1.1](https://doi.org/10.1007/s00220-024-05229-7). It is an explicit external theorem premise for `classification` and the three other `PaperMain` conclusions that use nonlaminar undecidability. The project proves the correspondence between the two finite-dimensional measurement models and the reduction on exact real algebraic tables, with validity as a conditional probability table as the input promise. Recursive formalization of FMS Theorem 1.1 and the separate `FROZEN_OPTIONAL` FMS/KMS/Artin development are outside this release.

### Build and verify

Run these commands from the repository root in a shell with Elan, Bash, Python 3 and `sha256sum`. Elan uses the pinned Lean 4.34.1 toolchain, and Lake uses the revisions in [`lake-manifest.json`](formalization/lake-manifest.json).

```sh
sha256sum -c SHA256SUMS
cd formalization
lean --version
lake exe cache get  # Optional Mathlib build cache
lake build
bash scripts/verify-release.sh release-roots.txt .lake/validation-reproduced
```

The verifier checks the types and transitive axiom dependencies of all 69 roots and runs `leanchecker --fresh` in a separate process over their 23 entry modules and imports. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. See the [reproduction guide](formalization/REPRODUCE.md) and the [frozen validation logs](formalization/validation/VALIDATION.md).

### Frozen source identity

The `formalization/` Git tree is `1e43f0bc63114c27e91217b140bc83e230ac14c3`, imported from frozen commit `0618315f09e738fbcdf1688ad02834565dc38df2`. You can compare it with `git rev-parse v1.1.0:formalization`. The original `Bell_Embeddings_Lean_Original_Paper.zip` was 1,474,438 bytes with SHA-256 `f00a9be140658057a9bcd3a9a1c40c44873906a7a05a052fae925ce7c1199555`.

## Citation and build

Lin, D. (2026). *Classical simulation and Bell embeddings by independent source copies* (Version 1.0.0) [Preprint]. [GitHub release](https://github.com/LeoLam233/bell-embeddings/releases/tag/v1.0.0).

See [CITATION.cff](CITATION.cff) for citation metadata, [BUILD.md](BUILD.md) for compilation, and [SHA256SUMS](SHA256SUMS) for file integrity.

## License

Copyright © 2026 Dehao Lin. The manuscript, its figures, and the original repository documentation are licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). See [LICENSE](LICENSE).

The Lean project uses [Mathlib](https://github.com/leanprover-community/mathlib4) and includes the frozen I3322 sources by Jef Pauwels and QuantumInfo sources from Physlib. See the [I3322 MIT license](formalization/vendor/licenses/I3322-MIT.txt) and [Physlib Apache 2.0 license](formalization/vendor/licenses/Physlib-Apache-2.0.txt). The manuscript's declaration of generative AI use is in the [LaTeX source](paper/bell-embeddings.tex).
