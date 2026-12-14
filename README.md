# Classical simulation and Bell embeddings by independent source copies

**Dehao Lin**  
School of Physics, Sun Yat-sen University, Guangzhou, China  
[lindh9@mail2.sysu.edu.cn](mailto:lindh9@mail2.sysu.edu.cn)

[Preprint PDF](paper/bell-embeddings.pdf) · [LaTeX source](paper/bell-embeddings.tex) · [v1.0.0 preprint](https://github.com/LeoLam233/bell-embeddings/releases/tag/v1.0.0) · [v1.1.0 Lean release](https://github.com/LeoLam233/bell-embeddings/releases/tag/v1.1.0)

## Results

In a finite network of independent sources, reduce the supports to the distinct maximal nonempty supports and give each isolated party a private source. The resulting incidence rows are laminar when any two are disjoint or nested. The paper shows that laminarity is equivalent to classical simulation for every finite choice of output alphabets, closedness of the finite-dimensional quantum set for every such choice, and decidability of exact closure membership for real algebraic tables at each fixed choice of alphabets.

At a crossing, two independent sources supply the settings of a bipartite Bell behavior and a common source supplies the shared state. The proof uses independent copies of other sources to recover each setting from a single share. The inverse estimate in total variation has constant $k+\ell+1$ for setting sources with $k$ and $\ell$ recipients. Four outputs per party suffice to exhibit nonclassicality, and a three-setting Bell result gives nine outputs per party for nonclosedness.

## Lean formalization

[`PaperMain.classification`](formalization/BellEmbeddings/PaperMain.lean) states the four-way classification. The nonlaminar undecidability argument in §5.3 uses the $C_{qa}$ case of [Fu, Miller and Slofstra, Theorem 1.1](https://doi.org/10.1007/s00220-024-05229-7) as an explicit hypothesis, `FMS1_1_Cqa`.

[`classification_proved_implications`](formalization/BellEmbeddings/ClassificationStatement.lean) gives the two equivalences involving classical simulation and closedness, together with decidability in the laminar case, without this hypothesis.

- [Paper-to-Lean map](formalization/SEMANTIC-AUDIT.md) · [69 declarations](formalization/release-roots.txt)
- [Build and replay the Lean proofs](formalization/REPRODUCE.md) · [Verification record](formalization/validation/VALIDATION.md)

[Citation metadata](CITATION.cff) · [File checksums](SHA256SUMS)

## License

Copyright © 2026 Dehao Lin. The manuscript, its figures, and the original repository documentation are licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). See [LICENSE](LICENSE).

The Lean project uses [Mathlib](https://github.com/leanprover-community/mathlib4) and includes the I3322 sources by Jef Pauwels and QuantumInfo sources from Physlib. See the [I3322 MIT license](formalization/vendor/licenses/I3322-MIT.txt) and [Physlib Apache 2.0 license](formalization/vendor/licenses/Physlib-Apache-2.0.txt).

## Generative AI use

Under Dehao Lin’s direction, generative AI, primarily OpenAI’s ChatGPT, discovered the results, developed the proofs and helped prepare the [manuscript](paper/bell-embeddings.tex).
