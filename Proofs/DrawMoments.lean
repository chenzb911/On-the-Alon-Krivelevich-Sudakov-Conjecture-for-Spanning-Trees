import DrawSpace

/- Exact product moments and an explicit Chernoff estimate for the
four degree constraints at a vertex. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw
open Paired.Seeds ProductLaw
variable {n : ℕ}

theorem mixed (p : ℝ) (S : Finset (Sym2 (Fin n))) (f : Sym2 (Fin n) → Fin 5 → ℝ) :
    (∑ w : Ω n, wt (dist p) w * ∏ i ∈ S, f i (w i)) =
      ∏ i ∈ S, ∑ b, dist p i b * f i b := by
  let a := fun (i : Sym2 (Fin n)) b => dist p i b * (if i ∈ S then f i b else 1)
  have hs (w : Ω n) : wt (dist p) w * (∏ i ∈ S, f i (w i)) = ∏ i, a i (w i) := by
    simp only [a,wt,prod_mul_distrib]
    rw [← prod_filter]
    simp
  simp_rw [hs]
  rw [← Fintype.prod_sum a,← prod_subset (subset_univ S) (f := fun i => ∑ b, a i b)
    (fun i _ hi => by simp [a,hi,total_dist])]
  exact prod_congr rfl (fun i hi => by simp [a,hi])

theorem survive_prob (p : ℝ) (S : Finset (Sym2 (Fin n))) :
    prob p (survive S) = (4*p)^S.card := by
  let f := fun (_ : Sym2 (Fin n)) (b : Fin 5) => if b ≠ 0 then (1:ℝ) else 0
  have ht (i : Sym2 (Fin n)) : ∑ b, dist p i b * f i b = 4*p := by
    norm_num [dist,f,Fin.sum_univ_succ]
  have he (w : Ω n) : (if survive S w then wt (dist p) w else 0) =
      wt (dist p) w * ∏ i ∈ S, f i (w i) := by
    by_cases h : survive S w
    · have ha := prod_eq_one (s := S) (f := fun i => f i (w i)) (fun i hi => if_pos (h i hi))
      rw [if_pos h,ha,mul_one]
    rw [if_neg h]
    unfold survive at h
    push_neg at h
    obtain ⟨i,hi,hh⟩ := h
    rw [prod_eq_zero hi (show f i (w i) = 0 by simp [f,hh]),mul_zero]
  simp only [prob,mass,sum_filter]
  apply Eq.trans (sum_congr rfl (fun w _ => he w))
  rw [mixed]
  simp only [ht,prod_const]

abbrev Choice (n : ℕ) := Sym2 (Fin n) → Fin 5

def hits (S : Finset (Sym2 (Fin n))) (a : Choice n) (w : Ω n) : ℝ :=
  ((S.filter fun i => w i = a i).card : ℝ)

theorem hits_moment (p : ℝ) (S : Finset (Sym2 (Fin n))) (a : Choice n)
    (ha : ∀ i ∈ S, a i ≠ 0) (t : ℝ) :
    (∑ w : Ω n, wt (dist p) w * Real.exp (t * hits S a w)) =
      (1 + p * (Real.exp t - 1))^S.card := by
  let f := fun (i : Sym2 (Fin n)) (b : Fin 5) => if b = a i then Real.exp t else 1
  have ht (i : Sym2 (Fin n)) (hi : i ∈ S) :
      ∑ b, dist p i b * f i b = 1 + p * (Real.exp t - 1) := by
    have he (b : Fin 5) : dist p i b * f i b =
        dist p i b + if b = a i then p * (Real.exp t - 1) else 0 := by
      by_cases h : b = a i
      · simp [f,h,dist,ha i hi]; ring
      simp [f,h]
    simp only [he,sum_add_distrib,total_dist,sum_ite_eq',mem_univ,if_true]
  have he (w : Ω n) : Real.exp (t * hits S a w) = ∏ i ∈ S, f i (w i) := by
    unfold f
    rw [← prod_filter,prod_const,hits,mul_comm,Real.exp_nat_mul]
  simp_rw [he]
  rw [mixed,← prod_const]
  exact prod_congr rfl ht

theorem exp_tail {p : ℝ} (hp : 0 ≤ p) (hu : 4*p ≤ 1) (S : Finset (Sym2 (Fin n)))
    (a : Choice n) (ha : ∀ i ∈ S, a i ≠ 0) (t u : ℝ) :
    prob p (fun w => t*u ≤ t*hits S a w) ≤
      Real.exp ((S.card : ℝ) * p * (Real.exp t - 1) - t*u) := by
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)]
  unfold prob mass
  rw [sum_mul]
  apply le_trans (b := ∑ w : Ω n, wt (dist p) w * Real.exp (t * hits S a w))
  · have h₀ (w : Ω n) : 0 ≤ wt (dist p) w := prod_nonneg fun i _ => pos_dist hp hu i _
    apply (sum_le_sum (fun w hw => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mem_filter.mp hw).2) (h₀ w))).trans
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ =>
      mul_nonneg (h₀ w) (Real.exp_pos _).le)
  rw [hits_moment p S a ha,mul_assoc,Real.exp_nat_mul]
  apply pow_le_pow_left₀
  · nlinarith [mul_nonneg hp (Real.exp_pos t).le]
  · linarith [Real.add_one_le_exp (p * (Real.exp t - 1))]

theorem tail_degrees {p D : ℝ} (hp : 0 ≤ p) (hu : 4*p ≤ 1)
    (S : Finset (Sym2 (Fin n))) (a : Choice n) (ha : ∀ i ∈ S, a i ≠ 0)
    (hm : 31*D/32 ≤ (S.card:ℝ)*p) (hM : (S.card:ℝ)*p ≤ 33*D/32) :
    prob p (fun w => ¬(7*D/8 ≤ hits S a w ∧ hits S a w ≤ 9*D/8)) ≤
      2 * Real.exp (-D/1000) := by
  have hd : 0 ≤ D := by linarith
  let u := Real.log (17/16)
  have hlow : 1/17 ≤ u := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < (17/16)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    unfold u
    linarith
  have hhigh : u ≤ 1/16 := by
    unfold u
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 17/16 by norm_num)]
  have he : Real.exp u = 17/16 := Real.exp_log (by norm_num)
  have hup := exp_tail hp hu S a ha u (9*D/8)
  have hlo := exp_tail hp hu S a ha (-u) (7*D/8)
  rw [he] at hup
  rw [Real.exp_neg,he] at hlo
  have ht := ProductLaw.split (dist p)
    (fun w => ¬(7*D/8 ≤ hits S a w ∧ hits S a w ≤ 9*D/8))
    (fun w => hits S a w < 7*D/8)
  unfold prob at *
  rw [ht,two_mul]
  apply add_le_add
  · apply le_trans _ (hlo.trans (Real.exp_le_exp.mpr (by nlinarith)))
    apply ProductLaw.mono _ (pos_dist hp hu)
    intro w hw
    exact mul_le_mul_of_nonpos_left hw.2.le (by linarith)
  · apply le_trans _ (hup.trans (Real.exp_le_exp.mpr (by nlinarith)))
    apply ProductLaw.mono _ (pos_dist hp hu)
    intro w hw
    have h : 9*D/8 < hits S a w := lt_of_not_ge fun h => hw.1 ⟨le_of_not_gt hw.2,h⟩
    exact mul_le_mul_of_nonneg_left h.le (by linarith)

end AKSChecks.Arcs.Draw
end
