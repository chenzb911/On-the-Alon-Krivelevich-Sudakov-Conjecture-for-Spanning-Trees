# On the Alon–Krivelevich–Sudakov Conjecture for Spanning Trees

A Lean 4 formalization of Theorem 1 of the paper by Zhengbo Chen and Xiao-Dong Zhang.

**Theorem.** There is an absolute constant $C>0$ such that, for every integer
$\Delta\ge 2$, a simple $d$-regular graph $G$ on $n$ vertices with $d>0$ and

$$
\lambda(G)\le \frac{d}{C\Delta^4}
$$

contains every tree on $n$ vertices of maximum degree at most $\Delta$.
Here $\lambda(G)$ is the operator norm of the adjacency matrix on the
orthogonal complement of the all-ones vector.

## Read the proof

| Entry point | What it contains |
| --- | --- |
| [Trees.lean](Proofs/Trees.lean) | The definitions of the spectral hypothesis, an embedding and `MainStatement` |
| [SpanningTrees.lean](Proofs/SpanningTrees.lean) | The theorem `AKSChecks.Trees.alon_krivelevich_sudakov` and its fixed-degree corollary `fixed_degree_conjecture` |
| [Statement.lean](Checks/Statement.lean) | A separate check of the full statement, with the norm inequality and the edge-preserving permutation written out |
| [Guide to the proof](docs/ProofGuide.md) | A section-by-section guide, including the steps where the formal proof uses a different argument |

## Build and check

Install [Elan](https://github.com/leanprover/elan) and Git. From the repository
root, run the following commands in a POSIX shell.

```sh
lake exe cache get
./check
```

The first command downloads precompiled dependencies. The project pins
Lean 4.19.0 in [lean-toolchain](lean-toolchain) and Mathlib v4.19.0 in
[lakefile.toml](lakefile.toml). The [Lake manifest](lake-manifest.json)
locks the exact revisions of Mathlib and its dependencies.

The check builds the proofs with warnings treated as errors and then
checks the expanded statement. A successful run reports both lines below.

```text
PROOFS PASS
MAIN PASS: AKSChecks.Trees.alon_krivelevich_sudakov
```

To run the same two steps without the shell script, use

```sh
lake build
lake env lean -DwarningAsError=true Checks/Statement.lean
```

## Verification and development

- `./check` reuses Lake's build artifacts. After editing a proof, run it again.
- `./check --audit` also [checks the axiom dependencies](Checks/Audit.lean)
  of every theorem in the proof modules, including generated auxiliary
  theorems. The permitted axioms are `propext`, `Classical.choice` and
  `Quot.sound`.
- `./check --clean` rebuilds the project and performs the audit. It preserves
  the dependency builds. This mode is intended for release checks.

The [GitHub workflow](.github/workflows/lean.yml) builds the proofs and
checks the expanded statement on pushes and pull requests. The manual
workflow has an option to run the axiom audit.

The [audit records](docs/audit/README.md) include the original verification
log and source hashes for the 211 proof modules. If you add a proof module,
list it in the library roots in `lakefile.toml` and import it, directly or
indirectly, from `SpanningTrees`.
