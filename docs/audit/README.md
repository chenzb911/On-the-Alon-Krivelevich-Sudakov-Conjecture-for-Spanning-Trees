# Verification records

The [original verification log](verification.log) records a clean build of
211 Lean modules and the axiom dependencies of 1,284 named proofs. The
SHA-256 values on its `PASS` lines refer to the individual files now in
[Proofs](../../Proofs). The file names and contents were preserved when
the project was packaged for Lake.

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
