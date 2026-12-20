import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/- The factorial integral and the tail comparison in Lemma 3. -/
open MeasureTheory Set
noncomputable section
namespace AKSChecks.Singletons

theorem integrable_monomial (m : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ m) (Ioi 0) := by
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using
    (Real.GammaIntegral_convergent (show (0:ℝ) < m+1 by positivity))

theorem factorial_integral (m : ℕ) :
    (∫ t : ℝ in Ioi 0, Real.exp (-t) * t ^ m) = m.factorial := by
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using
    (Real.Gamma_eq_integral (show (0:ℝ) < m+1 by positivity)).symm.trans
      (Real.Gamma_nat_eq_factorial m)

theorem shift (f : ℝ → ℝ) (b : ℝ) :
    (∫ t in Ioi b, f t) = ∫ t in Ioi (0:ℝ), f (t+b) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self ((Ioi b).indicator f) b]
  congr 1
  funext t
  simp [Set.indicator, lt_add_iff_pos_left]

theorem shifted_moment (n : ℕ) (b : ℝ) :
    (∫ t : ℝ in Ioi b, Real.exp (-t) * (t/n - b/n)^n) =
      Real.exp (-b) * (n.factorial / (n:ℝ)^n) := by
  rw [shift]
  simp only [add_div, add_sub_cancel_right, neg_add, Real.exp_add, div_pow]
  have eq (t : ℝ) : Real.exp (-t) * Real.exp (-b) * (t^n / (n:ℝ)^n) =
      Real.exp (-t) * t^n * (Real.exp (-b) / (n:ℝ)^n) := by ring
  simp_rw [eq]
  rw [integral_mul_const, factorial_integral]
  ring

theorem tail_dominates {n : ℕ} (hn : 0 < n) :
    (3/16:ℝ)^n < Real.exp (-(n:ℝ)/8) * (n.factorial / (n:ℝ)^n) := by
  have h : Real.exp (9/8) < 16/3 := by
    rw [show (9/8:ℝ) = ((3:ℕ):ℝ) * (3/8) by norm_num, Real.exp_nat_mul]
    have hu := Real.exp_bound_div_one_sub_of_interval (x := 3/8) (by norm_num) (by norm_num)
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hu 3).trans_lt (by norm_num)
  have he : 3/16 < Real.exp (-(9/8)) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    convert h using 1
    norm_num
  have hp := pow_lt_pow_left₀ he (by norm_num) hn.ne'
  rw [← Real.exp_nat_mul, show (n:ℝ)*-(9/8) = -(n:ℝ)/8 + -(n:ℝ) by ring,
    Real.exp_add, Real.exp_neg (n:ℝ)] at hp
  apply hp.trans_le
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul, mul_comm]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < n.factorial)).mp
    (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg n) n)

end AKSChecks.Singletons
end
