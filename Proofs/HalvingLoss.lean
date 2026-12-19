import Halving

/- The accumulated relative loss is geometric along the halving sequence.
The bound is valid at every scale at least D^12. -/
noncomputable section
namespace AKSChecks.Arcs.Thin

def loss (C q : ℝ) := 32*C / q^(1/6:ℝ)
def increment (C q : ℝ) := 2*C / q^(1/6:ℝ)

variable {C D q : ℝ}

theorem sixth_two : (17/16:ℝ) ≤ (2:ℝ)^(1/6:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : (6:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num

theorem loss_step (hc : 1 ≤ C) (hq : 0 < q) : loss C q + increment C q ≤ loss C (q/2) := by
  unfold loss increment
  rw [Real.div_rpow hq.le (by norm_num),div_div_eq_mul_div,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [sixth_two]

theorem step_factor (hq : 0 < q) (C : ℝ) :
    2/q * (C*q^(5/6:ℝ)) = increment C q := by
  rw [increment,show (5/6:ℝ) = 1-1/6 by norm_num,
    Real.rpow_sub hq,Real.rpow_one]
  field_simp
  ring

theorem loss_small (hc : 1 ≤ C) (hD : 3200*C ≤ D) (hq : D^12 ≤ q) :
    loss C q ≤ 1/(100*D) := by
  have hd : 0 < D := by linarith
  have hp : 0 < q := lt_of_lt_of_le (by positivity) hq
  have ht : D^2 ≤ q^(1/6:ℝ) := by
    apply le_trans _ (Real.rpow_le_rpow (by positivity) hq (by norm_num : (0:ℝ) ≤ 1/6))
    rw [← Real.rpow_natCast_mul hd.le]
    norm_num
  unfold loss
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem threshold (hc : 1 ≤ C) (hD : 3200*C ≤ D) : 100*D ≤ D^12 := by
  apply le_trans _ (pow_le_pow_right₀ (by linarith : 1 ≤ D) (by decide : 2 ≤ 12))
  nlinarith

theorem error_small (hc : 1 ≤ C) (hD : 3200*C ≤ D) (hq : D^12 ≤ q) :
    loss C q ≤ 1/32 := by
  apply (loss_small hc hD hq).trans
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem degree_error (hc : 1 ≤ C) (hq : 1 ≤ q) :
    2/q * q^(2/3:ℝ) ≤ increment C q := by
  have hp : 0 < q := by linarith
  rw [← step_factor hp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le hq (by norm_num : (2/3:ℝ) ≤ 5/6)).trans
    (le_mul_of_one_le_left (by positivity) hc)

end AKSChecks.Arcs.Thin
end
