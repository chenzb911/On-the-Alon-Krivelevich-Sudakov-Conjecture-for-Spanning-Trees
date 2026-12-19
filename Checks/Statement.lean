import SpanningTrees

-- No project definitions appear in the expected type.
#check (show
    ∃ C : ℝ, 0 < C ∧ ∀ Δ : ℕ, 2 ≤ Δ → ∀ n d : ℕ, 0 < d →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsRegularOfDegree d →
        (∀ f : Fin n → ℝ, (∑ i, f i) = 0 →
          (∑ i, (∑ j, G.adjMatrix ℝ i j * f j)^2) ≤
            ((d:ℝ)/(C*(Δ:ℝ)^4))^2 * ∑ i, (f i)^2) →
      ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
        T.IsTree → (∀ i, T.degree i ≤ Δ) →
        ∃ σ : Equiv.Perm (Fin n), ∀ ⦃i j⦄, T.Adj i j → G.Adj (σ i) (σ j)
    from AKSChecks.Trees.alon_krivelevich_sudakov)
