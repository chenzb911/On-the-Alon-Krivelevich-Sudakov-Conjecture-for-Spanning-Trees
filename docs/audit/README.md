# Verification records

## Integral proof of Theorem 1

The [clean build log](short-verification.log) records a build in an empty
project directory with a local cache of Lean 4.19 Mathlib dependencies.
All 239 project modules passed the axiom audit. The two operator norm
formulations passed the statement check, and the proof dependency check
found all 30 required declarations and none of the 8 excluded declarations.
The [source checksums](short-sources.sha256) cover the Lean proof and check
files, the checker script, toolchain, Lake configuration and manifest.
Run `shasum -a 256 -c docs/audit/short-sources.sha256` from the repository
root to compare these inputs. The source hashes identify this run independently
of any Git commit.

The [proof guide](../ProofGuide.md) follows the current three-section
manuscript. The clean build predates that reorganization. Its accompanying
draft of `AKS-short.tex` had SHA-256
`f244a87e3ac4dddc33f56975607b290f69736da71c8c424a841f56b50b8c1cff`.
The manuscript is not an input to the Lean check.

## Earlier proof

The [original verification log](verification.log) records a clean build of
211 Lean modules and the axiom dependencies of 1,284 named proofs. The
SHA-256 values on its `PASS` lines refer to the files of the earlier
proof at revision `c444544`. Several have since changed.

The log predates the Lake layout. Its manuscript and verification-script
hashes identify the earlier manuscript and checker used for that run.
The [original incremental test](incremental-test.log) concerns that
checker's cache. The public project uses Lake's own incremental builds.

The [expanded statement log](statement-check.log) gives the entire type
accepted by Lean. [Statement.lean](../../Checks/Statement.lean) repeats
that check using the proof imported from `SpanningTrees`.

To check the current checkout, run `./check --audit` from the repository
root. The audit reads the declarations from the compiled modules and
collects their transitive axiom dependencies, sharing the traversal of
common dependencies. It also prints the dependencies of the main theorem
and the fixed-degree corollary. The archived logs are never used as input
to these checks.
