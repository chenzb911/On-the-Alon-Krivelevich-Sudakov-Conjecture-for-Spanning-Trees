# Guide to the Lean proof

The numbering below follows the three sections of the paper. Some comments
in the Lean sources retain the section numbers of earlier drafts.

## Section 1. Introduction

[SpanningTrees.lean](../Proofs/SpanningTrees.lean) contains two statements of
Theorem 1. The names below are in the namespace `AKSChecks.Trees`.

* `manuscript_statement` uses the centered matrix $A_G-d_G\Pi$ on the full
  real vector space. Lean writes its entries as `G.adjMatrix ℝ i j - (d:ℝ)/n`.
* `alon_krivelevich_sudakov` uses the restriction of $A_G$ to zero-sum
  vectors. [Trees.lean](../Proofs/Trees.lean) defines `MainStatement`.
* `centered_iff` proves equivalence of the two bounds by subtracting the
  mean of a vector. Nonemptiness of the tree supplies $n>0$.

In both formulations, a single $C>0$ works for all $\Delta\ge2$, all orders
$n$ and all positive regular degrees $d_G$. The conclusion gives a permutation
of `Fin n` that sends every edge of the tree to an edge of the host.

The paper identifies $\lambda(G)$ with these two operator norms in
Section 2.1. The Lean statements start from the operator norm inequalities.
[Checks/Statement.lean](../Checks/Statement.lean) checks both fully expanded
types and traverses the proof of `manuscript_statement`. It checks for
30 required declarations and excludes 8 from earlier arguments, including
the zero-free region, the halving construction and the two-colour correction.

## Section 2. Preliminaries

| Step | Declaration or module |
| --- | --- |
| 2.1. Regular spanning subgraph (Lemma 2) | [PreciseHost](../Proofs/PreciseHost.lean) states `PreciseHostLemma` and derives it from the sampling lemma proved in Section 3.4. |
| 2.2. Embedding integral (Lemma 2.1, equation (1)) | [ForestIntegral](../Proofs/ForestIntegral.lean), `integral_identity` and `integral_count`. Each injection on the $v$ incident vertices of a forest extends to $(n-v)!$ bijections. |
| Factorial integral and tail | [SingletonIntegral](../Proofs/SingletonIntegral.lean) and [IntegralPositive](../Proofs/IntegralPositive.lean). The split is at $t=n/8$. |
| Inclusion and exclusion | [LayerIdentity](../Proofs/LayerIdentity.lean), `alternating` and `cancellation`, apply to a fixed set of injections. [ActualCumulant](../Proofs/ActualCumulant.lean) identifies the resulting signed coefficient. |
| Deletion at a vertex (Lemma 3) | [LayerDeletion](../Proofs/LayerDeletion.lean) factors out the common positive weight. [LayerPolynomial](../Proofs/LayerPolynomial.lean) clears the inverse and extends the identity to $s=0$ by continuity. |
| Bounds with $a=1/16$ | [DeletionBounds](../Proofs/DeletionBounds.lean), `small_bound` and `ratio_bound`. [IntegralTransfer](../Proofs/IntegralTransfer.lean) proves the coefficient budget and obtains an embedding from positivity. |
| 2.3. Tree of identifications (Lemma 2.2) | [LayerQuotient](../Proofs/LayerQuotient.lean) and [ManyWitnesses](../Proofs/ManyWitnesses.lean) convert the signed layer expansion to legal labelings. |
| 2.4. Two complementary estimates (Lemma 4) | [Products](../Proofs/Products.lean) proves `both_products` and combines the estimates by taking their geometric mean in `layered_bound`. |

The walk is the ordinary walk with transition matrix $A_H/d$. The
normalization in `integral_count` is $|\mathrm{Emb}(T,H)|/(nd^{n-1})$.

## Section 3. The proof of the main theorem

### 3.1. A Steiner multicut expansion on the universal cover

[Cancellation](../Proofs/Cancellation.lean) gives the signed cancellation
for the multicut expansion in Lemma 5. [CoverBall](../Proofs/CoverBall.lean)
uses reduced words in a finite ball large enough for the walk.
[Radial](../Proofs/Radial.lean) proves `distinct_return` and `fork_bound`
(Lemmas 3.1 and 3.2). For the return estimate Lean uses a radial majorant
in place of the paper's stack count.

For Lemma 6, [PairedTheorem](../Proofs/PairedTheorem.lean) proves `paired_exposure`
for fixed step types. [PairEstimate](../Proofs/PairEstimate.lean) sums
over types. In [Paired](../Proofs/Paired.lean), `historySum` adds the
masses of the different partner choices separately. The cylinder mass and
the remaining edge costs are kept on the right of the inequality in
`normalized_histories`. This avoids dividing by the mass of a null
cylinder. The theorem `restore_histories` applies the total charge bound
to successful histories. [Exposure](../Proofs/Exposure.lean) supplies this bound.

### 3.2. An adaptive coefficient estimate

[Coefficient](../Proofs/Coefficient.lean) obtains the factor $1/R+R/4$
by finite averaging on a circle. The paper uses Schwarz–Pick for this
step in Lemma 3.3. [Evaluation](../Proofs/Evaluation.lean) bounds the
recursive messages in Lemma 7.

### 3.3. The deletion criterion and the proof of Theorem 1

[Ordered](../Proofs/Ordered.lean) proves the rooted subtree estimate of
Lemma 3.4. [IntegralTransfer](../Proofs/IntegralTransfer.lean) bounds
the sum of the deletion coefficients in `Components.layer_budget` and
deduces an embedding in `embedding_by_integral`.
[IntegralReduction](../Proofs/IntegralReduction.lean) chooses
$D=\lceil A\Delta^4\rceil$ and combines Lemma 2 with the witness expansion
in `from_host_by_integral`.

### 3.4. Proof of the regular spanning subgraph lemma

In [TiltLaw](../Proofs/TiltLaw.lean) and [TiltWeights](../Proofs/TiltWeights.lean)
the two retained directions have symbols 1 and 2 with probability $p=D/q$
each. The other three symbols all map to deletion under `trim`. Their
total mass is $1-2p$. Only the selected orientation enters the regular factor.

* **Lemma 8.** [TiltEdges](../Proofs/TiltEdges.lean) charges both endpoints
  of a prescribed edge. [TiltDifference](../Proofs/TiltDifference.lean),
  [TiltPairs](../Proofs/TiltPairs.lean) and
  [TiltVariance](../Proofs/TiltVariance.lean) prove the second-moment bound
  $3DZ$ before normalization. [TiltInduction](../Proofs/TiltInduction.lean)
  restores the omitted cycles. [TiltMass](../Proofs/TiltMass.lean)
  proves $Z\ge e^{-2n}$ and the normalized inclusion bound $(8p)^s$.
  The application uses its undivided form.
* **Lemma 9, long cycles.** [TiltCycles](../Proofs/TiltCycles.lean) and
  [TiltRoot](../Proofs/TiltRoot.lean) control ordered tuples by charging the
  union of their edges and apply Markov's inequality over all roots and lengths.
* **Cuts.** [TiltTree](../Proofs/TiltTree.lean) extracts a spanning tree
  of a support connected in the sampled graph. For a fixed root, the events
  that different trees are its exact component in an auxiliary sample are
  disjoint. [TiltComponent](../Proofs/TiltComponent.lean) and
  [TiltCount](../Proofs/TiltCount.lean) use this observation to cancel the
  dependence on $q$. [TiltTail](../Proofs/TiltTail.lean) charges only the
  edges outside the specified tree in the exponential moment.
  [TiltAllCuts](../Proofs/TiltAllCuts.lean) sums over the support sizes.
* **Norm and simultaneous selection.** [GridBounds](../Proofs/GridBounds.lean)
  uses an integer grid for the operator norm. [GridTail](../Proofs/GridTail.lean)
  gives an unconditional light-pair bound of $e^{-2n}/8$.
  [TiltSelect](../Proofs/TiltSelect.lean) chooses a single outcome for the
  light-pair, cut and long-cycle estimates. [TiltSample](../Proofs/TiltSample.lean)
  proves `SamplingLemma` on the original regular graph.
* **Lemma 2.** [ArcHall](../Proofs/ArcHall.lean) proves the finite
  unit-capacity selection criterion using Hall's theorem.
  [RegularFactor](../Proofs/RegularFactor.lean) and
  [PreciseHost](../Proofs/PreciseHost.lean) delete arcs from that one matrix,
  control the resulting spectrum, and pass the cycle estimates to the subgraph.

The checked object is the mathematical theorem and its Lean proof. The
LaTeX source, expository choices, citations and historical claims lie
outside the kernel check.
