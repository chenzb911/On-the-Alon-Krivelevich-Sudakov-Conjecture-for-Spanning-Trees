import TiltBreach

/- Sum the cut bounds over sizes, switching conventions at n/D. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Tilt
open Draw Paired.Seeds
variable {n : ℕ}

variable {m : ℕ} {q D : ℝ} {μ : Measure n}
    {F : SimpleGraph (Fin n)} [DecidableRel F.Adj]

theorem size_estimate (a : Setup F q D) (hd : 1 ≤ D) (hq : 4 ≤ q)
    (b : Bound (D/q) μ) (hm : 0 < m) (hmn : m ≤ n) :
    mass μ (fun w => live μ w ∧ breachAt F D m w) ≤
      (1/100:ℝ)^m * mass μ (live μ) := by
  let z := min D ((n:ℝ)/m)
  have hz : 1 ≤ z := le_min hd ((one_le_div (by positivity : 0 < (m:ℝ))).mpr (by exact_mod_cast hmn))
  apply le_trans (b := ((100*z)^25)^m * (lossAt n m D * mass μ (live μ)))
  · rcases le_total D ((n:ℝ)/m) with h|h
    · unfold z; rw [min_eq_left h]
      exact small_supports a.prep hd hq b hm
    · unfold z; rw [min_eq_right h]
      exact large_supports a.prep hd b hm hmn
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (budget hz m) b.pos.le

theorem cuts (a : Setup F q D) (hd : 1 ≤ D) (hq : 4 ≤ q) :
    mass (law F (D/q) D) (fun w => live (law F (D/q) D) w ∧ ¬ BothCuts F D cutConstant (trim w)) ≤
      mass (law F (D/q) D) (live (law F (D/q) D)) / 8 := by
  let ν := law F (D/q) D
  apply (Tilt.union_mass a.law_nn (Ico 1 (n+1)) _
    (fun m w => live ν w ∧ breachAt F D m w) (cover F hd)).trans
  apply le_trans (b := ∑ i ∈ Ico 1 (n+1), (1/100:ℝ)^i * mass ν (live ν))
  · apply sum_le_sum
    intro i ht
    exact size_estimate a hd hq a.bound (mem_Ico.mp ht).1 (Nat.le_of_lt_succ (mem_Ico.mp ht).2)
  rw [← sum_mul,div_eq_inv_mul (mass _ _)]
  apply mul_le_mul_of_nonneg_right _ a.bound.pos.le
  exact (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans (by norm_num)

end AKSChecks.Arcs.Tilt
end
