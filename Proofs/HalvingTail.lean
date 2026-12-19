import HalvingParameters

/- At p = 1/8, the four nonzero symbols together retain an edge
with probability 1/2. A single orientation uses distinct coordinates. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Halving
open Paired.Seeds ProductLaw Draw
variable {n : ℕ} {q : ℝ}

def half (a : Fin 5) : ℝ := (if a = 0 then 0 else 1) - 1/2

theorem half_moment (i : Sym2 (Fin n)) {t : ℝ} (ht : |t| ≤ 1) :
    (∑ a, dist (1/8) i a * Real.exp (t * half a)) ≤ Real.exp (t^2) := by
  have hp : |t*(1-1/2)| ≤ 1 := by rw [abs_mul]; norm_num [abs_div]; linarith
  have hm : |t*(0-1/2)| ≤ 1 := by rw [abs_mul]; norm_num [abs_div]; linarith
  have h₁ := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hp)
  have h₂ := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hm)
  apply le_trans _ (Real.add_one_le_exp _)
  norm_num [Fin.sum_univ_succ,Draw.dist,half] at h₁ h₂ ⊢
  linarith only [h₁,h₂,sq_nonneg t]

def deviation (S : Finset (Fin n × Fin n)) (w : Ω n) :=
  ∑ e ∈ S, half (w (Light.key e))

theorem half_markov [Nonempty (Fin n)] {S : Finset (Fin n × Fin n)}
    (hi : Set.InjOn (Light.key (n := n)) ↑S) {t : ℝ} (ht : |t| ≤ 1) (u : ℝ) :
    prob (1/8) (fun w => u ≤ t*deviation S w) ≤ Real.exp (S.card*t^2 - u) := by
  let f := fun (_ : Fin n × Fin n) a => Real.exp (t * half a)
  have hw (w : Ω n) : 0 ≤ wt (dist (1/8)) w :=
    prod_nonneg fun _ _ => pos_dist (by norm_num) (by norm_num) _ _
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)]
  unfold prob mass
  rw [sum_mul]
  apply le_trans (b := ∑ w : Ω n, wt (dist (1/8)) w * Real.exp (t * deviation S w))
  · apply (sum_le_sum (fun w h => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mem_filter.mp h).2) (hw w))).trans
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun w _ _ => mul_nonneg (hw w) (Real.exp_pos _).le)
  have he (w : Ω n) : Real.exp (t*deviation S w) = ∏ i ∈ S, f i (w (Light.key i)) := by
    rw [deviation,mul_sum,Real.exp_sum]
  simp_rw [he]
  rw [Light.mixed_image (1/8) S _ hi f,Real.exp_nat_mul,← prod_const]
  apply prod_le_prod
  · exact fun i _ => sum_nonneg fun _ _ =>
      mul_nonneg (pos_dist (by norm_num) (by norm_num) _ _) (Real.exp_pos _).le
  · exact fun i _ => half_moment _ ht

theorem half_tail [Nonempty (Fin n)] {S : Finset (Fin n × Fin n)}
    (hi : Set.InjOn (Light.key (n := n)) ↑S) (hq : 1 ≤ q) {m : ℕ}
    (hs : (S.card:ℝ) ≤ 2*q*m) :
    prob (1/8) (fun w => radius q*m/2 ≤ |deviation S w|) ≤ 2*Real.exp (-rate q*m) := by
  have hp : 0 < q := by linarith
  let t := radius q / (16*q)
  have hr : 0 < radius q := by unfold radius; positivity
  have ht : 0 < t := by unfold t; positivity
  have hb : |t| ≤ 1 := by
    rw [abs_of_pos ht]
    apply (div_le_iff₀ (by positivity : 0 < 16*q)).mpr
    linarith only [Real.rpow_le_self_of_one_le hq (by norm_num : (2/3:ℝ) ≤ 1),hp,
      show radius q = q^(2/3:ℝ) from rfl]
  let u := t * (radius q*m/2)
  have he : radius q ^ 2 = q * q^(1/3:ℝ) := by
    unfold radius
    rw [← Real.rpow_mul_natCast hp.le,show (2/3:ℝ)*(↑(2:ℕ)) = 1+1/3 by norm_num,Real.rpow_add hp,Real.rpow_one]
  have hle : S.card*t^2 - u ≤ -rate q*m := by
    apply le_trans (tsub_le_tsub_right (mul_le_mul_of_nonneg_right hs (sq_nonneg t)) _)
    have htq : t*(16*q) = radius q := div_mul_cancel₀ _ (by positivity)
    have ha : 256*t^2*q = q^(1/3:ℝ) := by
      apply (mul_right_cancel₀ hp.ne')
      linarith only [congrArg (fun x : ℝ => x^2) htq,he]
    unfold u rate
    rw [← htq,← ha]
    linarith only [show 0 ≤ t^2*q*m by positivity]
  have h₁ := (half_markov hi hb u).trans (Real.exp_le_exp.mpr hle)
  have h₂ := half_markov hi (t := -t) (by rw [abs_neg]; exact hb) u
  rw [neg_sq] at h₂
  rw [two_mul]
  apply le_trans _ (add_le_add h₁ (h₂.trans (Real.exp_le_exp.mpr hle)))
  apply Light.union_bound (by norm_num) (by norm_num)
  intro w hw
  rcases le_abs.mp hw with h|h
  · exact .inl (mul_le_mul_of_nonneg_left h ht.le)
  · right
    rw [neg_mul,← mul_neg]
    exact mul_le_mul_of_nonneg_left h ht.le

end AKSChecks.Arcs.Halving
end

