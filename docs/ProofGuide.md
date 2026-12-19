# Guide to the formal proof

## Theorem 1 and the conjecture (§1)

Start with [SpanningTrees.lean](../Proofs/SpanningTrees.lean).
The declaration `AKSChecks.Trees.alon_krivelevich_sudakov` has type
`AKSChecks.Trees.MainStatement`. The corollary `fixed_degree_conjecture`
takes $C_\Delta=C\Delta^4$ and allows any nonnegative upper bound for the
restricted operator norm.

[Trees.lean](../Proofs/Trees.lean) gives the precise quantifiers. One
constant $C>0$ works for every integer $\Delta\ge2$, every order $n$ and
every positive regular degree $d$. Both graphs have vertex set `Fin n`.
An embedding is a permutation that sends each tree edge to an edge of the
host. Extra edges in the host are allowed.

The predicate `spectral G L` requires
$\|A_G f\|_2^2\le L^2\|f\|_2^2$ for every real vector $f$ with zero sum.
For a regular graph the constant vector is a $d$-eigenvector. By the
spectral theorem, the norm on its orthogonal complement is the largest
absolute eigenvalue after removing one copy of $d$. This identifies the
Lean hypothesis with the paper's eigenvalue condition. The formal proof
starts from the norm formulation.

[MainReduction.lean](../Proofs/MainReduction.lean) reduces the theorem
to a regular spanning subgraph construction and a witness expansion.
The reduction takes $D=\lceil A\Delta^4\rceil$ for a sufficiently large absolute constant $A$.
The two inputs are supplied by `Arcs.precise_host` and
`Reduction.witness_expansion` in the namespace `AKSChecks`.

## Preliminaries (§2)

| Paper | Where to look |
| --- | --- |
| §2.1, regular spanning subgraph | [PreciseHost.lean](../Proofs/PreciseHost.lean) states the degree error, normalized spectral bound, girth and rooted cycle estimates in `PreciseHostLemma`. The construction appears in §3.4. |
| §2.2, embedding polynomial | [Trees.lean](../Proofs/Trees.lean) relates $Z(1)$ to the embedding count. [Sampling.lean](../Proofs/Sampling.lean) proves the coefficient identity `F1` by restricting a uniform permutation to the vertices of a forest. |
| §2.3, cumulants and layered trees | [ActualCumulant.lean](../Proofs/ActualCumulant.lean) identifies the signed layer sum by the cumulant recurrence. [LayerQuotient.lean](../Proofs/LayerQuotient.lean) converts the layers into legal labelings. [ManyWitnesses.lean](../Proofs/ManyWitnesses.lean) proves `multiple_blocks` and combines it with the connected case. |
| §2.4, complementary estimates | In [Products.lean](../Proofs/Products.lean), `both_products` bounds the same sum twice. Taking the geometric mean in `layered_bound` gives a square-root gain per edge. |

## Proof of the main theorem (§3)

### §3.1. Paired exposure

[PairedTheorem.lean](../Proofs/PairedTheorem.lean) proves `paired_exposure`
for a fixed root label and choice of edge types, then sums over the types
in `first_product_bound`. For a walk of length $t$, a ball of radius at
least $t$ in the universal cover suffices. [CoverBall.lean](../Proofs/CoverBall.lean)
constructs this ball from reduced words. [Radial.lean](../Proofs/Radial.lean)
proves the return estimate `distinct_return`.

### §3.2. Adaptive coefficients

[Coefficient.lean](../Proofs/Coefficient.lean) extracts $p(0)+p'(0)$
by averaging over equally spaced points on a circle. This gives the
factor $1/R+R/4$ obtained in the paper by Schwarz–Pick.
[Legality.lean](../Proofs/Legality.lean) identifies legal labelings
with squarefree terms. [Evaluation.lean](../Proofs/Evaluation.lean)
bounds the recursive messages, and [Layered.lean](../Proofs/Layered.lean)
applies the estimate to a regular graph.

### §3.3. Nonvanishing

[Polar.lean](../Proofs/Polar.lean) proves `coefficient_lift` by a polar
derivative argument. [Polymer.lean](../Proofs/Polymer.lean) proves the
subset criterion by deletion. In [Transfer.lean](../Proofs/Transfer.lean),
`zero_free` gives $Z(z)\ne0$ for $|z|\le2$. Evaluating at $z=1$ yields
the desired embedding.

### §3.4. Constructing the regular subgraph

[VerifiedHalving.lean](../Proofs/VerifiedHalving.lean) and
[PreRegular.lean](../Proofs/PreRegular.lean) implement successive random
halving. The resulting bound is $q\le2D^{12}$. The paper obtains
$q\le2D^4$ from a sparsification theorem. Both
[Conditioning.lean](../Proofs/Conditioning.lean) and
[AllCuts.lean](../Proofs/AllCuts.lean) accommodate the larger range.
[GridBounds.lean](../Proofs/GridBounds.lean) uses integer rounding
in place of a sphere net. [ConditionedGrid.lean](../Proofs/ConditionedGrid.lean)
combines the norm and cycle estimates. [DegreeCorrection.lean](../Proofs/DegreeCorrection.lean)
uses both colours to correct the degrees. [RegularFactor.lean](../Proofs/RegularFactor.lean)
then selects a regular factor.

## Scope and numbering

Lean checks a complete proof of Theorem 1. Some intermediate statements
and cited results in the paper are bypassed by the arguments described
above. Section numbers in this guide follow the current manuscript.
Older comments in the source use the following numbering.

| Source comments | §0 | §1 | §2 | §3 | §4 | §5 | Appendix A |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Current paper | §2.2 | §2.3 | §3.2.1 | §3.1 | §3.2 | §3.3 | §§2.1, 3.4 |
