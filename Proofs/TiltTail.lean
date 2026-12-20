import TiltCycles
import ConditionalCut

/- Require a tree J and charge only edges outside J in the exponential
moment. No independence of the two events is assumed. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Tilt
open Draw Paired.Seeds
variable {n : ℕ}

open Rings Draw.CutTail
variable {μ : Measure n} {p q D : ℝ}

def hasTree (μ : Measure n) (J : Finset (Edge n)) (w : Ω n) := live μ w ∧ kept J w

theorem moment_off (hi : Bound p μ) (S J : Finset (Edge n)) (hd : Disjoint S J)
    {a : ℝ} (ha : 0 ≤ a) :
    (∑ w ∈ univ.filter (hasTree μ J), μ w * (1+a)^(Draw.CutTail.kept S (trim w)).card) ≤
      (1+a*(8*p))^S.card * ((8*p)^J.card * mass μ (live μ)) := by
  have he (w : Ω n) : μ w * (1+a)^(Draw.CutTail.kept S (trim w)).card =
      ∑ T ∈ S.powerset, if survive T (trim w) then a^T.card * μ w else 0 := by
    rw [expansion,mul_sum]
    apply sum_congr rfl
    intro T _
    split <;> simp [mul_comm]
  simp_rw [he]
  rw [sum_comm,← prod_const (s := S),prod_one_add,sum_mul]
  apply sum_le_sum
  intro T ht
  rw [← sum_filter,filter_filter,← mul_sum,prod_const,mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ha _)
  have h := hi.includeEdges (T ∪ J)
  rw [card_union_of_disjoint (Disjoint.mono_left (mem_powerset.mp ht) hd),pow_add,mul_assoc] at h
  apply le_trans _ h
  unfold mass
  apply le_of_eq
  apply sum_congr _ (fun _ _ => rfl)
  ext w
  simp [hasTree,kept,survive_union,and_assoc,and_left_comm,and_comm]

theorem tail_off (hp : 0 ≤ p) (hi : Bound p μ) (S J : Finset (Edge n))
    (hd : Disjoint S J) (A : Ω n → Prop) (t b : ℝ)
    (h : ∀ w, A w → b + 8*(p*S.card)*Real.exp t ≤ t*(Draw.CutTail.kept S (trim w)).card) :
    mass μ (fun w => hasTree μ J w ∧ A w) ≤ Real.exp (-b) *
      ((8*p)^J.card * mass μ (live μ)) := by
  let a := Real.exp t
  have ha : 0 < a := Real.exp_pos _
  have hw := hi.nn
  have hg : 0 ≤ (8*p)^J.card * mass μ (live μ) :=
    mul_nonneg (by positivity) hi.pos.le
  let u := 8*(p*S.card)*Real.exp t
  apply le_of_mul_le_mul_right _ (Real.exp_pos (b+u))
  calc
    _ ≤ ∑ w ∈ univ.filter (fun w => hasTree μ J w ∧ A w),
        μ w * (1+a)^(Draw.CutTail.kept S (trim w)).card := by
      rw [mass,sum_mul]
      apply le_trans (b := ∑ w ∈ univ.filter (fun w => hasTree μ J w ∧ A w),
        μ w * Real.exp (b+u))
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
    _ ≤ ∑ w ∈ univ.filter (hasTree μ J), μ w * (1+a)^(Draw.CutTail.kept S (trim w)).card :=
      sum_le_sum_of_subset_of_nonneg (fun _ hmem =>
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hmem).2.1⟩)
        (fun w _ _ => mul_nonneg (hw w) (by positivity))
    _ ≤ (1+a*(8*p))^S.card * ((8*p)^J.card * mass μ (live μ)) := moment_off hi S J hd ha.le
    _ ≤ Real.exp u * ((8*p)^J.card * mass μ (live μ)) := by
      apply mul_le_mul_of_nonneg_right _ hg
      rw [show u = (S.card:ℝ)*(a*(8*p)) by unfold u a; ring,Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
    _ = _ := by rw [mul_right_comm (Real.exp (-b)),← Real.exp_add,neg_add_cancel_left]


end AKSChecks.Arcs.Tilt
end