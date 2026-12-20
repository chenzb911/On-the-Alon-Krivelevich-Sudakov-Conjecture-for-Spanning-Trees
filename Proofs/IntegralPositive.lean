import SingletonIntegral

/- Split the integral at n/8. The additive error pays for the whole
negative part on the initial interval. -/
open MeasureTheory Set
noncomputable section
namespace AKSChecks.Singletons

theorem integral_positive {n : ℕ} (hn : 0 < n) (F : ℝ → ℝ)
    (hi : IntegrableOn (fun t : ℝ => Real.exp (-t) * F (t/n)) (Ioi 0))
    (small : ∀ s : ℝ, 0 ≤ s → s ≤ 1/8 → |F s| ≤ (s+1/16)^n)
    (large : ∀ s : ℝ, 1/8 ≤ s → (s-1/16)^n ≤ F s) :
    0 < ∫ t : ℝ in Ioi 0, Real.exp (-t) * F (t/n) := by
  let b := (n:ℝ)/8
  let c := (3/16:ℝ)^n
  let f (t : ℝ) := Real.exp (-t) * F (t/n)
  let g (t : ℝ) := Real.exp (-t) * c
  let r (t : ℝ) := Real.exp (-t) * (t/n - b/n)^n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb : b / n = 1 / 8 := by unfold b; field_simp; ring
  have hc : 0 ≤ c := by unfold c; positivity
  have hr : c < ∫ t in Ioi b, r t := by
    rw [show r = _ from rfl, shifted_moment]
    simpa [c,b,neg_div] using tail_dominates hn
  have hir : IntegrableOn r (Ioi b) :=
    Integrable.of_integral_ne_zero (hc.trans_lt hr).ne'
  have h0 : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) := by
    simpa using integrable_monomial 0
  have hg : IntegrableOn g (Ioi 0) := h0.mul_const _
  have eg : (∫ t in Ioi 0, g t) = c := by
    unfold g
    rw [integral_mul_const, show (∫ t : ℝ in Ioi 0, Real.exp (-t)) = 1 by
      simpa using factorial_integral 0, one_mul]
  have hall : IntegrableOn (fun t => f t + g t) (Ioi 0) := Integrable.add hi hg
  have big (t : ℝ) (ht : b ≤ t) : (t/n - b/n)^n ≤ F (t/n) := by
    have he := div_le_div_of_nonneg_right ht hn'.le
    rw [hb] at he ⊢
    exact (pow_le_pow_left₀ (sub_nonneg.mpr he) (by linarith : t/n - 1/8 ≤ t/n - 1/16) n).trans
      (large _ he)
  have hnon (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : 0 ≤ f t + g t := by
    unfold f g
    rw [← mul_add]
    apply mul_nonneg (Real.exp_pos _).le
    rcases le_total b t with h|h
    · exact add_nonneg ((pow_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_right h hn'.le)) n).trans
        (big t h)) hc
    have he := div_le_div_of_nonneg_right h hn'.le
    rw [hb] at he
    have hp := div_pos (show 0 < t from ht) hn'
    have hx := (small _ hp.le he).trans
      (pow_le_pow_left₀ (by positivity) (by linarith : t/n+1/16 ≤ 3/16) n)
    exact neg_le_iff_add_nonneg.mp (abs_le.mp hx).1
  have hsub : Ioi b ⊆ Ioi 0 := Ioi_subset_Ioi (by unfold b; positivity)
  have ht := setIntegral_mono_on hir (hall.mono_set hsub) measurableSet_Ioi
    (fun t ht => (mul_le_mul_of_nonneg_left (big t (le_of_lt ht)) (Real.exp_pos (-t)).le).trans
      (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le hc)))
  have he := hr.trans_le (ht.trans (setIntegral_mono_set hall
    (ae_restrict_of_forall_mem measurableSet_Ioi hnon) (Filter.Eventually.of_forall hsub)))
  rw [integral_add hi hg,eg] at he
  exact pos_of_lt_add_left he

end AKSChecks.Singletons
end
