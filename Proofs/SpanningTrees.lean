import AllCuts
import VerifiedHalving
import PreciseHost
import SampleAssembly

/- Endpoints of the construction and the spanning-tree theorem.
All intermediate hypotheses have been discharged. -/
namespace AKSChecks.Arcs

theorem sampling : SamplingLemma :=
  sampling_of_halving_and_cuts Thin.halving_exists Draw.all_cuts

theorem precise_host : PreciseHostLemma := precise_host_from_sample sampling

end AKSChecks.Arcs

namespace AKSChecks.Trees

theorem alon_krivelevich_sudakov : MainStatement :=
  Reduction.from_host_and_witnesses Arcs.precise_host.host Reduction.witness_expansion

/-- The fixed-degree formulation in the introduction. The spectral
parameter may be any nonnegative upper bound for the restricted norm. -/
theorem fixed_degree_conjecture (Δ : ℕ) (hΔ : 2 ≤ Δ) :
    ∃ CΔ : ℝ, 0 < CΔ ∧ ∀ n d : ℕ, 0 < d →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsRegularOfDegree d → ∀ L : ℝ, 0 ≤ L → spectral G L → L ≤ (d:ℝ)/CΔ →
        ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
          T.IsTree → (∀ x, T.degree x ≤ Δ) →
          ∃ σ : Equiv.Perm (Fin n), ∀ ⦃x y⦄, T.Adj x y → G.Adj (σ x) (σ y) := by
  obtain ⟨C,hC,h⟩ := alon_krivelevich_sudakov
  have hd : 0 < Δ := by omega
  refine ⟨C*(Δ:ℝ)^4,by positivity,?_⟩
  intro n d hd' G inst hr L hL hs hu T inst' ht hdeg
  exact h Δ hΔ n d hd' G hr (Reduction.spectral_mono G hL hu hs) T ht hdeg

end AKSChecks.Trees
