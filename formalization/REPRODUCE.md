# Bell embeddings: original-paper Lean verification

This project formalizes the original Bell embeddings paper in this repository.
Use Lean 4.34.1 (pinned in `lean-toolchain`) and the revisions in
`lake-manifest.json`. The paper and upstream history are unchanged.

## Explicit literature boundary

`BellEmbeddings.PaperMain.FMS1_1_Cqa` is a proposition used as an explicit
argument, not an axiom or a theorem established by this package. It is the
finite-dimensional closure (Cqa) case of Fu, Miller and Slofstra, *Communications
in Mathematical Physics* 406 (2025), 96, Theorem 1.1,
[DOI 10.1007/s00220-024-05229-7](https://doi.org/10.1007/s00220-024-05229-7),
cited in Section 5.3. It concerns one universal threshold, independently
fixed numbers of inputs and outputs for the two parties above it, and exact
real algebraic conditional probability tables. The promise is validity as a
conditional probability distribution; it is not a promise of being quantum,
synchronous, or nonsignaling. The query is membership in the closure of Cq.
The project checks the equivalence with the finite-dimensional pure/PVM
presentation, the exact algebraic coordinate reduction and its preservation
of the correct promise, and the original-network undecidability consequences.
The parameter is used only for the nonlaminar undecidability direction and
its corollaries. Thus the full classification is formalized as a theorem
*with the stated literature argument*. Nothing here claims to certify FMS
itself or the unconditional mathematical classification.

`release-roots.txt` lists principal and independently audited supporting
results. In particular the source reduction, forest equivalence and seed
bound, readouts, robust crossing, separations, finite-output nonclosure and
all-sequence dimension divergence, and Appendix A proofs have no FMS
argument. The I3322 formal proof is distributed as versioned Lean sources
with notices and provenance, not as a proof argument. The recursive
FMS/KMS/Artin extension is preserved separately, not a package dependency or
validation prerequisite.

## Build and check

From this directory with Elan and network access to the locked dependencies:

```sh
lean --version
lake exe cache get
lake build
bash scripts/verify-release.sh release-roots.txt validation-reproduced
```

The Mathlib cache is optional; without it Lake compiles missing dependencies.
The validation script snapshots the source and lock hashes, performs a full
default build, prints the exact types and transitive axiom dependencies of
every reviewed root, then starts a separate `leanchecker --fresh` process on
one aggregate module that imports all the reviewed modules. The permitted
axioms are `propext`, `Classical.choice`, and `Quot.sound`. Tactic or compiler
logs alone are not a substitute for the fresh replay receipt. The standard
axiom audit verifies the type of, and proof of the implication from, the
explicit FMS parameter; it does not prove the parameter itself.
