import IntegralReduction
import TiltSample
import VerifiedHalving
import PreciseHost
import SampleAssembly

/- Endpoints of the construction and the spanning-tree theorem.
All intermediate hypotheses have been discharged. -/
namespace AKSChecks.Arcs

theorem sampling : SamplingLemma :=
  Tilt.sampling

theorem precise_host : PreciseHostLemma := precise_host_from_sample sampling

end AKSChecks.Arcs

namespace AKSChecks.Trees

theorem alon_krivelevich_sudakov : MainStatement :=
  Reduction.from_host_by_integral Arcs.precise_host.host Reduction.witness_expansion

open Paired Kernels

/-- For a regular graph, subtracting d times the constant projection
on the full space gives the same bound as restriction to zero-sum vectors. -/
theorem centered_iff {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (reg : G.IsRegularOfDegree d) (L : ℝ) :
    (∀ f : Fin n → ℝ, (∑ i, (∑ j, (G.adjMatrix ℝ i j - (d:ℝ)/n) * f j)^2) ≤
      L^2 * ∑ i, (f i)^2) ↔ spectral G L := by
  have key (f : Fin n → ℝ) :
      op (fun i j => G.adjMatrix ℝ i j - (d:ℝ)/n) f =
        op (G.adjMatrix ℝ) (deviation f) := by
    funext i
    simp only [op,deviation,sub_mul,mul_sub,Finset.sum_sub_distrib,
      ← Finset.sum_mul,← Finset.mul_sum,row_adj G reg]
    ring
  change (∀ f, sqMass (op (fun i j => G.adjMatrix ℝ i j - (d:ℝ)/n) f) ≤
      L^2 * sqMass f) ↔ _
  constructor
  · intro h f hf
    have hh := h f
    rw [key,show deviation f = f by ext; simp [deviation,hf]] at hh
    exact hh
  intro h f
  rw [key]
  exact (h _ (dev_sum hn f)).trans (mul_le_mul_of_nonneg_left (dev_bound hn f) (sq_nonneg _))

/-- The same theorem with the centered matrix of the short manuscript. -/
theorem manuscript_statement :
    ∃ C : ℝ, 0 < C ∧ ∀ Δ : ℕ, 2 ≤ Δ → ∀ n d : ℕ, 0 < d →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsRegularOfDegree d →
        (∀ f : Fin n → ℝ,
          (∑ i, (∑ j, (G.adjMatrix ℝ i j - (d:ℝ)/n) * f j)^2) ≤
            ((d:ℝ)/(C*(Δ:ℝ)^4))^2 * ∑ i, (f i)^2) →
      ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
        T.IsTree → (∀ i, T.degree i ≤ Δ) →
        ∃ σ : Equiv.Perm (Fin n), ∀ ⦃i j⦄, T.Adj i j → G.Adj (σ i) (σ j) := by
  obtain ⟨C,hC,h⟩ := alon_krivelevich_sudakov
  refine ⟨C,hC,?_⟩
  intro Δ hΔ n d hd G _ reg hs T _ tree deg
  obtain ⟨x⟩ := tree.isConnected.nonempty
  have hn := Nat.zero_lt_of_lt x.isLt
  exact h Δ hΔ n d hd G reg ((centered_iff G hn reg _).mp hs) T tree deg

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
