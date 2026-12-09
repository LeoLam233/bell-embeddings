# Bell original-paper validation receipt

Completed on 2026-12-05 at 17:50 UTC, using Lean 4.34.1
(commit `5045d0056413266e57c625dcd7c365b10e377c52`).
The verification command `bash scripts/verify-release.sh release-roots.txt validation`
exited 0.

- Plain `lake build`: passed (3,823 jobs).
- All 69 listed theorem declarations: `#check` and `#print axioms` passed.
  The union is exactly `propext`, `Classical.choice`, `Quot.sound`.
- Separate `leanchecker --fresh BellReviewedReleaseRoots`: passed,
  covering the 23 root modules and their imported proof objects.
- All 70 Lean source file digests and the three pin/config digests
  rechecked successfully after the replay.
- The lexical proof-token preflight found no live placeholders or
  bypass constructs in the shipped proof tree. This is supplementary to
  the transitive axiom check and actual kernel replay.
- The independent statement audit is in `../SEMANTIC-AUDIT.md`.

The type of the classification theorem expressly takes the published FMS Cqa
proposition as an argument. Neither this axiom audit nor the fresh replay
proves that argument. No recursive FMS, KMS, or Artin package is a dependency.
