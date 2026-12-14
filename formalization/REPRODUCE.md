# Verifying the Lean proofs

The project uses [Lean 4.34.1](lean-toolchain) and the dependency revisions in [lake-manifest.json](lake-manifest.json). The commands below require Elan, Bash, Python 3, `sha256sum` and access to the pinned dependencies.

## Build and check

Run the following commands from the repository root.

```sh
sha256sum -c SHA256SUMS
cd formalization
lean --version
lake exe cache get
bash scripts/verify-release.sh release-roots.txt .lake/validation-reproduced
```

The cache download is optional. The [verification script](scripts/verify-release.sh) runs `lake build`, prints the types and transitive axiom dependencies of the [69 declarations](release-roots.txt), and checks that every reported axiom is one of `propext`, `Classical.choice` and `Quot.sound`.

A separate `leanchecker --fresh` process replays an aggregate module importing all 23 entry modules and their dependencies. The script then rechecks the source and dependency hashes. The new logs are in `formalization/.lake/validation-reproduced/`. The [release record](validation/VALIDATION.md) links the original logs.

## Reading the theorem statements

The output for `BellEmbeddings.PaperMain.classification` includes the argument `fms : FMS1_1_Cqa`. This is the published undecidability result used in §5.3. The [paper-to-Lean map](SEMANTIC-AUDIT.md#exact-membership-and-the-external-theorem) gives its quantifiers, the input conditions and the four declarations that use it.
