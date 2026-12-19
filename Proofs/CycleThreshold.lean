import CycleMoments

/- Choose one absolute constant for the long-cycle estimates. The fifth
power of n is absorbed by the kth power at every eligible length. -/
open Finset
noncomputable section
namespace AKSChecks.Arcs.Rings
variable {n k s : ℕ} {D : ℝ}

def cycleConstant : ℝ := 26 * Real.exp 10

theorem log_one (h : 240 ≤ D) : 1 ≤ Real.log D := by
  have hi := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at hi
  have hh := Real.log_le_log (show 0 < (2:ℝ)*2 by norm_num) (show (2:ℝ)*2 ≤ D by linarith)
  rw [Real.log_mul (by norm_num) (by norm_num)] at hh
  linarith

theorem order_bounds (h : 240 ≤ D) :
    1 ≤ (⌈Real.log D⌉₊:ℝ) ∧ (⌈Real.log D⌉₊:ℝ) ≤ D ∧
      (⌈Real.log D⌉₊:ℝ) ≤ 2 * Real.log D := by
  have hl := log_one h
  have h' := Nat.ceil_lt_add_one (show 0 ≤ Real.log D by linarith)
  exact ⟨hl.trans (Nat.le_ceil _),by linarith [Real.log_le_sub_one_of_pos (show 0 < D by linarith)],
    by linarith⟩

theorem exp_factor (h : 240 ≤ D) (hs : (n:ℝ) < (240*D)^s) (hk : Real.log D ≤ (k:ℝ)) :
    (n:ℝ)^5 ≤ ((Real.exp 10)^s)^k := by
  have hd : 0 < D := by linarith
  have he : D ≤ Real.exp k := (Real.log_le_iff_le_exp hd).mp hk
  have hb : 240*D ≤ (Real.exp k)^2 :=
    (show 240*D ≤ D^2 by nlinarith).trans (pow_le_pow_left₀ hd.le he _)
  apply (pow_le_pow_left₀ (Nat.cast_nonneg n)
    (hs.le.trans (pow_le_pow_left₀ (by positivity) hb s)) 5).trans
  rw [← pow_mul,← pow_mul,← pow_mul,← Real.exp_nat_mul,← Real.exp_nat_mul]
  apply le_of_eq
  congr 1
  push_cast
  ring

theorem large_threshold (h : 240 ≤ D) (hs : (n:ℝ) < (240*D)^s)
    (hk : Real.log D ≤ (k:ℝ)) (hu : (k:ℝ) ≤ 2 * Real.log D) :
    (n:ℝ)^5 * ((26*D)^s / n + (3*(k:ℝ))^s)^k ≤
      (cycleConstant^s * (D^s / n + (Real.log D)^s))^k := by
  have hd : 0 < D := by linarith
  have hl := log_one h
  apply (mul_le_mul_of_nonneg_right (exp_factor h hs hk) (by positivity :
    0 ≤ ((26*D)^s / (n:ℝ) + (3*(k:ℝ))^s)^k)).trans
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [cycleConstant,mul_comm (26:ℝ) (Real.exp 10),mul_pow (Real.exp 10) 26,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add,← mul_div_assoc,← mul_pow,← mul_pow]
  exact add_le_add le_rfl (pow_le_pow_left₀ (by positivity) (by linarith) _)

end AKSChecks.Arcs.Rings
end
