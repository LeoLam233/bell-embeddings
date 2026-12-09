# Independent source-level semantic audit

## Audited sources

The mathematical reference is the published v1.0.0 manuscript (tag at
`93de64500772bf5409a29a0cd3fd904827f9d7bc`). The development branch starts
at `d3b54776ef3a1ce6013cd0037660f438398ecaa3`, whose TeX differs from the
published tag only by the seven-line disclosure before the bibliography.
The original paper files are retained exactly as in that development base.
The independently compared PSER reconstruction and three adversarial audit
rounds use a distinct frozen pair. No PSER or review claim substitutes for
Lean proof checking.

| Reference pair | TeX SHA-256 | PDF SHA-256 |
| --- | --- | --- |
| v1.0.0 | `df9f336b37c621a3e920b2c14295d8fc2110ac15dc654841814dd9131346d659` | `fe1ac2d8b45edd3ff02d6fb95617886a8fd3d76e216f5c039a1739c2dce13923` |
| Development base | `1eb5466912b76c70a6540486ae32b29cee17ef734de5ac7776f61a65870ff4e5` | `e22a3581e9e6ea8290ab67083cdc1bb97c32867bbe5398993a39ac41f1dd784d` |
| Frozen PSER and adversarial audit pair | `eab6273c1fac188fde83ee4201969ee213c1eb656068cb4b994c4c18a12b3724` | `ce2bf06a81a9851254afcabe6c15c320c8f7e71ee8313f1c66ae8941a3686138` |

The independent final scope audit checked `BellEmbeddings/PaperMain.lean`
at SHA-256 `a6dd0072b9bb171a94ab39d29748ca6f6f98c0cb5ae0b447a560286e5e837ff6`.
It checked all 69 distinct root names in `release-roots.txt` (23 entry
modules, with all 70 included local Lean source files in their transitive
source closure: 27 Bell, 19 I3322, 24 QuantumInfo). None of these imports
recursive FMS, KMS, Artin or machine-compilation extensions.

## Statement-by-statement checks

- **Original hypergraph and scope.** Laminarity is tested on reduced source
  supports, while every set equality, separating example, and decision problem
  is on the original parties, sources, and copies. Source reduction preserves
  both sets. Equality covers arbitrary measurable classical source spaces and
  all finite-dimensional quantum realizations. Empty party sets and replicated,
  contained, or isolated sources are not ruled out.
- **Forest and exact algorithms.** Both models equal the loci given by forest
  equations and by all source-separated independences. The local common seed
  lemma explicitly gives one seed with at most \(1+n(b-1)\) support points for
  (n) conditional rows and (b) block outputs, including zero-mass rows.
  It is a local cardinality bound, not a bound on the product of all seeds
  carried by one source. The laminar exact membership algorithm is an
  ordinary partial-recursive machine total on valid codes, not a claim of
  primitive recursive bounded-time decision.
- **Readouts and embedding.** The paper's two readouts hold with a fixed
  choice of readout for a strategy, on prescribed paths. Setting sources
  may overlap and reporters may coincide. Zero-probability conditionals
  are covered by a valid completion. Both robustness estimates use one
  comparison behavior and retain (kappa=|S|+|T|+1) and
  (K=4(|S|+|T|)-2). Neither is asserted optimal. The weighted embedding,
  exact isometry, classical/quantum/closure tests and distance bounds are
  checked; the input need not be nonsignaling.
- **Consequences and Appendix A.** The classical separation and four-output
  example, and the extension with an additional spanning source, retain
  their explicit witnesses. The 25-output quadratic-field witness and the
  nine-output witness preserve nonattainment and divergence of the maximum
  source share dimension along **every** realizing sequence. The 25-output
  case retains the exact five-setting table and its quadratic coordinates.
  The nine-output case uses the actual supplied I3322 proof and its
  bridge to all finite-dimensional mixed-state POVM strategies.
- **Exact input and external boundary.** Valid codes are exact real
  algebraic conditional probability tables, not floating-point samples
  and not promised quantum, synchronous, or nonsignaling. The original
  network query is membership in `closure (QH H O)` for each fixed nonempty
  finite alphabet family and every coordinate enumeration. The fixed
  reduction preserves validity and exact membership, with a common
  square alphabet of (m^2) at all parties on the hard side.
  `PaperMain.FMS1_1_Cqa` is precisely the Cqa portion of the paper's
  FMS Theorem 1.1 citation, stated with one threshold followed by four
  independent fixed sizes. The pure-state/PVM representation is proved
  equivalent to the Bell representation used here. Only nonlaminar
  undecidability, including its use to close the four-way equivalence,
  invokes the explicit parameter. The uniform threshold is chosen before
  even the network types and the network itself.

These findings are about the exact scope of the declared theorems.
Compilation, transitive axioms, and the separate fresh replay must be
read from their corresponding receipts; the literature parameter is
not proved by those receipts.
