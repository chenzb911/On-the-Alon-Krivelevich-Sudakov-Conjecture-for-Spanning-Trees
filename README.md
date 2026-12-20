# On the Alon–Krivelevich–Sudakov Conjecture for Spanning Trees

[Read the paper (PDF)](paper/aks-spanning-trees.pdf) · [LaTeX source](paper/aks-spanning-trees.tex)

This repository contains a Lean 4 formalization of Theorem 1 in the paper
by Zhengbo Chen and Xiao-Dong Zhang. The proof uses a factorial integral,
paired exposure on the universal cover, an adaptive coefficient estimate
and weighted sampling of a regular spanning subgraph.

**Theorem.** There is an absolute constant $C>0$ such that, for every integer
$\Delta\ge 2$, a simple $d$-regular graph $G$ on $n$ vertices with $d>0$ and

$$
\lambda(G)\le \frac{d}{C\Delta^4}
$$

contains every tree on $n$ vertices of maximum degree at most $\Delta$.
Write $d=\lambda_1\ge\cdots\ge\lambda_n$ for the adjacency eigenvalues,
counted with multiplicity, and put $\lambda(G)=\max_{2\le i\le n}|\lambda_i|$.
Section 2.1 identifies this quantity with the operator norm of $A_G$ on
zero-sum vectors, or equivalently the norm of $A_G-d\Pi$ on the full space,
where $\Pi$ is the orthogonal projection onto the constants. Lean checks
the theorem in both operator norm formulations.

## Read the proof

| Entry point | What it contains |
| --- | --- |
| [Trees.lean](Proofs/Trees.lean) | The definitions of the spectral hypothesis, an embedding and `MainStatement` |
| [SpanningTrees.lean](Proofs/SpanningTrees.lean) | `AKSChecks.Trees.manuscript_statement` for the centered matrix and `AKSChecks.Trees.alon_krivelevich_sudakov` for the zero-sum formulation |
| [Statement.lean](Checks/Statement.lean) | Expanded types for both formulations and a dependency check on the main proof |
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
checks the expanded statements and proof dependencies. A successful run includes the following lines.

```text
PROOFS PASS
ROUTE PASS: 30 required and 8 excluded declarations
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

The [audit records](docs/audit/README.md) distinguish the clean build of
the short proof from the archived verification of the earlier version.
If you add a proof module, list it in the library roots in
`lakefile.toml` and import it, directly or indirectly, from
`SpanningTrees`.
