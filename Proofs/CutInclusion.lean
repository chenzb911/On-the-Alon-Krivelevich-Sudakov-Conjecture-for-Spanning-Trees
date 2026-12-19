import CycleMoments

/- The conditional survival bound gives a Laplace-transform estimate
for the number of distinct retained undirected edges in any set. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw
open Paired.Seeds ProductLaw Rings
variable {n : ℕ} {p q D : ℝ}

namespace CutTail
variable {good : Ω n → Prop}

def kept (S : Finset (Sym2 (Fin n))) (w : Ω n) := S.filter fun e => w e ≠ 0

theorem expansion (S : Finset (Sym2 (Fin n))) (a : ℝ) (w : Ω n) :
    (1+a)^(kept S w).card = ∑ T ∈ S.powerset, if survive T w then a^T.card else 0 := by
  have he : (1+a)^(kept S w).card = ∏ e ∈ S, (1 + if w e ≠ 0 then a else 0) := by
    rw [← prod_const,kept,prod_filter]
    apply prod_congr rfl
    intro e _
    split <;> simp
  rw [he,prod_one_add]
  apply sum_congr rfl
  intro T _
  rw [prod_ite_zero,prod_const]
  by_cases h : survive T w
  · rw [if_pos h]; exact if_pos h
  · rw [if_neg h]; exact if_neg h

theorem conditional_moment (hi : Included p good) (S : Finset (Sym2 (Fin n)))
    {a : ℝ} (ha : 0 ≤ a) :
    (∑ w ∈ univ.filter good, wt (dist p) w * (1+a)^(kept S w).card) ≤
      (1+a*(8*p))^S.card * prob p good := by
  have he (w : Ω n) : wt (dist p) w * (1+a)^(kept S w).card =
      ∑ T ∈ S.powerset, if survive T w then a^T.card * wt (dist p) w else 0 := by
    rw [expansion,mul_sum]
    apply sum_congr rfl
    intro T _
    split <;> simp [mul_comm]
  simp_rw [he]
  rw [sum_comm,← prod_const (s := S),prod_one_add,sum_mul]
  apply sum_le_sum
  intro T _
  rw [← sum_filter,filter_filter,← mul_sum,prod_const,mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ha _)
  apply le_trans _ (hi T)
  unfold prob mass
  apply le_of_eq
  apply sum_congr _ (fun _ _ => rfl)
  ext
  simp

theorem conditional_tail (hp : 0 ≤ p) (hu : 4*p ≤ 1) (hi : Included p good)
    (S : Finset (Sym2 (Fin n))) (A : Ω n → Prop) (t b : ℝ)
    (h : ∀ w, A w → b + 8*(p*S.card)*Real.exp t ≤ t*(kept S w).card) :
    prob p (fun w => good w ∧ A w) ≤ Real.exp (-b) * prob p good := by
  let a := Real.exp t
  have ha : 0 < a := Real.exp_pos _
  have hw (w : Ω n) : 0 ≤ wt (dist p) w := prod_nonneg fun _ _ => pos_dist hp hu _ _
  have hg : 0 ≤ prob p good := ProductLaw.nonneg _ (pos_dist hp hu) _
  let u := 8*(p*S.card)*Real.exp t
  apply le_of_mul_le_mul_right _ (Real.exp_pos (b+u))
  calc
    _ ≤ ∑ w ∈ univ.filter (fun w => good w ∧ A w),
        wt (dist p) w * (1+a)^(kept S w).card := by
      rw [prob,mass,sum_mul]
      apply le_trans (b := ∑ w ∈ univ.filter (fun w => good w ∧ A w),
        wt (dist p) w * Real.exp (b+u))
      · apply le_of_eq
        apply sum_congr _ (fun _ _ => rfl)
        ext
        simp
      apply sum_le_sum
      intro w hmem
      apply mul_le_mul_of_nonneg_left _ (hw w)
      apply (Real.exp_le_exp.mpr (h w (mem_filter.mp hmem).2.2)).trans
      rw [mul_comm,Real.exp_nat_mul]
      exact pow_le_pow_left₀ ha.le (le_add_of_nonneg_left zero_le_one) _
    _ ≤ ∑ w ∈ univ.filter good, wt (dist p) w * (1+a)^(kept S w).card :=
      sum_le_sum_of_subset_of_nonneg (fun _ hmem =>
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hmem).2.1⟩)
        (fun w _ _ => mul_nonneg (hw w) (by positivity))
    _ ≤ (1+a*(8*p))^S.card * prob p good := conditional_moment hi S ha.le
    _ ≤ Real.exp u * prob p good := by
      apply mul_le_mul_of_nonneg_right _ hg
      rw [show u = (S.card:ℝ)*(a*(8*p)) by unfold u a; ring,Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
    _ = _ := by rw [mul_right_comm (Real.exp (-b)),← Real.exp_add,neg_add_cancel_left]

end CutTail

end AKSChecks.Arcs.Draw
end

