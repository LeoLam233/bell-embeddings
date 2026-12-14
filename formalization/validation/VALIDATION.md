# Lean verification record for v1.1.0

The [v1.1.0 release](https://github.com/LeoLam233/bell-embeddings/releases/tag/v1.1.0) used Lean 4.34.1 ([toolchain record](lean-version.log)). On 5 December 2026 at 17:50 UTC, `bash scripts/verify-release.sh release-roots.txt validation` finished with [exit code 0](verification.exit).

| Check | Recorded result |
| --- | --- |
| [Lake build](lake-build.log) | 3,823 jobs completed. |
| [Types and axioms](axioms.log) | All [69 declarations](reviewed-roots.txt) were checked. Their combined axiom dependencies were `propext`, `Classical.choice` and `Quot.sound`. |
| [Fresh kernel replay](kernel-replay.log) | `leanchecker --fresh BellReviewedReleaseRoots` passed for the [aggregate module](kernel-replay-input.lean) importing 23 entry modules. |
| [Source hashes](proof-sources.sha256) | All 70 Lean sources [matched](source-recheck.log) after replay. |
| [Dependency and configuration hashes](dependency-locks.sha256) | All three files [matched](dependency-recheck.log) after replay. |

The [statement map](../SEMANTIC-AUDIT.md#exact-membership-and-the-external-theorem) identifies the results that take the Fu–Miller–Slofstra theorem as a hypothesis. The [replay guide](../REPRODUCE.md) gives the commands for a new run.
