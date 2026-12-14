# Correspondence between the paper and the Lean proofs

The table links the results in the [paper](../paper/bell-embeddings.pdf) to declarations in the `BellEmbeddings` namespace. The [full list](release-roots.txt) gives the module and qualified name of each of the 69 declarations checked in the [verification run](validation/VALIDATION.md).

| Manuscript result | Representative Lean declarations |
| --- | --- |
| Theorem 1.1, four-way classification | [`PaperMain.classification`](BellEmbeddings/PaperMain.lean), [`ClassificationStatement.classification_proved_implications`](BellEmbeddings/ClassificationStatement.lean) |
| §§1–2, source reduction, forest simulation and common-seed bound | [`CH_reduced_eq`, `QH_reduced_eq`](BellEmbeddings/Reduction.lean), [`Forest.raw_forest_simulation`](BellEmbeddings/Forest.lean), [`Forest.conditional_common_seed_card_bound`](BellEmbeddings/ForestSharedSeed.lean) |
| §3, classical and quantum readout from one share | [`Readout.classical_paper_readout`, `Readout.quantum_paper_readout`](BellEmbeddings/ReadoutPaper.lean) |
| §4, robust Bell embedding and its image, closure and distance corollary | [`Crossing.iota_isometry`](BellEmbeddings/Crossing.lean), [`Crossing.robust_bell_embedding`, `Crossing.iota_mem_closure_QH_iff`, `Crossing.quantum_distance_bounds`](BellEmbeddings/QuantumInverse.lean), [`Crossing.iota_mem_CH_iff`, `Crossing.classical_distance_bounds`](BellEmbeddings/ClassicalInverse.lean) |
| §§5.1–5.2, finite-output separation, nonclosedness and dimension divergence | [`Classification.CHSH.raw_network_witness`](BellEmbeddings/Classification.lean), [`Classification.CHSH.four_triples_example`](BellEmbeddings/FourTriplesExample.lean), [`NonclosureApplications.Frame.five_witness`, `NonclosureApplications.Frame.nine_witness`](BellEmbeddings/NonclosureApplications.lean), [`QuantumCompactness.largestShare_tendsto_atTop`](BellEmbeddings/Compactness.lean) |
| §5.3, exact algebraic decision problem | [`Algebraic.Raw.laminar_closure_membership_decidesOn`](BellEmbeddings/Algebraic.lean), [`FixedEncoding.fixed_crossing_reduction`](BellEmbeddings/FixedEncoding.lean), [`PaperMain.fixed_membership_iff_laminar`](BellEmbeddings/PaperMain.lean) |
| Appendix A, five-setting algebraic endpoint and its approximants | [`FiveLimit.table_coordinate_tendsto`, `FiveLimit.endpoint_not_in_Cq`, `FiveLimit.coordinates_mem_quadratic`](BellEmbeddings/Limit.lean) |

## Source reduction and forest simulation

Laminarity is tested on reduced source supports. The equalities, witnesses and decision problems refer to the original network. Reduction preserves both the classical set, with arbitrary measurable source spaces, and the finite-dimensional quantum set. The formal statements allow an empty party set, empty, repeated or contained source supports, and isolated parties.

In the laminar case, both sets are characterized by the forest equations, or equivalently by all source-separated independences. For $n$ conditional rows and $b$ possible block outputs, one local common seed needs at most $1+n(b-1)$ support points, including when some rows have zero mass. A source may carry the product of several such seeds.

## Readout and robust embedding

For each strategy the readout is fixed on the prescribed paths. Setting sources can overlap, and the same party can report both settings. A valid completion supplies the conditionals at zero-probability events.

Write $k=|S|$ and $\ell=|T|$ for the numbers of recipients of the setting sources. A single comparison behavior gives both bounds, with $\kappa=k+\ell+1$ and $K=4(k+\ell)-2$. The isometry, membership tests for the classical set, the quantum set and its closure, and the distance bounds apply to arbitrary Bell behaviors, including signaling ones.

## Finite-output witnesses and dimension growth

The four-output example separates the classical and quantum sets. The development also treats the example with an additional spanning source. The 25-output and nine-output witnesses both lie in the closure of the finite-dimensional quantum set but outside the set itself. Along every approximating sequence of realizations, the largest source-share dimension tends to infinity.

Appendix A gives the five-setting table with quadratic coordinates used in the 25-output construction. The nine-output case uses the [I3322 proof](vendor/I3322/MainTheorems.lean) and its extension to finite-dimensional mixed states and POVMs.

## Exact membership and the external theorem

For each fixed family of nonempty finite output alphabets and each enumeration of the coordinates, the network problem asks whether a probability table belongs to `closure (QH H O)`. Entries are real algebraic numbers specified by defining polynomials and rational isolating intervals. In the laminar case the decision procedure is a partial recursive function that halts on all valid codes.

Section 5.3 uses the $C_{qa}$ case of Fu, Miller and Slofstra, [Theorem 1.1](https://doi.org/10.1007/s00220-024-05229-7). The hypothesis [`PaperMain.FMS1_1_Cqa`](BellEmbeddings/PaperMain.lean) specifies a single threshold. For every independent choice of the two input and two output cardinalities strictly above it, membership in the closure of the finite-dimensional Bell set is undecidable. The input promise requires only a nonnegative, normalized conditional probability table with exact real algebraic entries. It imposes no quantum, synchrony or nonsignaling condition.

Lean connects the [pure-state projective and mixed-state POVM descriptions](BellEmbeddings/DilationMulti.lean) and proves that the [exact reduction](BellEmbeddings/FixedEncoding.lean) preserves validity and closure membership. The same threshold works for every nonlaminar network, with $m^2$ outputs at every party for each $m$ above the threshold.

Four declarations in `PaperMain` take the external hypothesis. The theorems `original_networks_uniform` and `fixed_crossing_undecidable` give the undecidability results. The theorems `fixed_membership_iff_laminar` and `classification` use them to complete the equivalences.
