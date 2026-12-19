import LightTail
import DrawDegrees

/- Numerical choices for a random halving. Each bad event is charged
according to the number of vertices in its support. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Halving
open Paired.Seeds ProductLaw Draw
variable {n : ℕ} {q : ℝ}

abbrev Pair (n : ℕ) := Finset (Fin n) × Finset (Fin n)
def support (z : Pair n) := z.1 ∪ z.2

def radius (q : ℝ) := q^(2/3:ℝ)
def rate (q : ℝ) := q^(1/3:ℝ)/64
def threshold : ℝ := (100000:ℝ)^6

def cost (q : ℝ) (m : ℕ) := ((100*q)^(10*m))⁻¹

theorem threshold_one : 1 ≤ threshold := by norm_num [threshold]

theorem rate_bound (hq : threshold ≤ q) : 10*Real.log (100*q) + 10 ≤ rate q := by
  have hp : 0 < q := lt_of_lt_of_le (by norm_num [threshold]) hq
  let r := q^(1/6:ℝ)
  have hr : 100000 ≤ r := by
    apply le_trans _ (Real.rpow_le_rpow (show 0 ≤ threshold by norm_num [threshold])
      hq (by norm_num : (0:ℝ) ≤ 1/6))
    unfold threshold
    rw [← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  have he : q^(1/3:ℝ) = r^2 := by
    unfold r
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have hl : Real.log q ≤ 6*r := by
    simpa only [div_one,div_div_eq_mul_div,mul_comm] using
      (Real.log_le_rpow_div hp.le (by norm_num : (0:ℝ) < 1/6))
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)
  rw [rate,he,Real.log_mul (by norm_num) hp.ne']
  nlinarith

theorem cost_bounds (hq : 1 ≤ q) (m : ℕ) : 0 ≤ cost q m ∧ cost q m ≤ 1 := by
  have hp : 1 ≤ 100*q := by linarith
  unfold cost
  exact ⟨by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ hp)⟩

theorem retention_lower {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    x/2 ≤ 1 - Real.exp (-x) := by
  rw [Real.exp_neg,le_sub_comm]
  apply (inv_le_iff_one_le_mul₀ (Real.exp_pos x)).mpr
  have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (show 0 ≤ 1-x/2 by linarith)
  nlinarith

theorem bad_budget (hq : threshold ≤ q) {m : ℕ} (hm : 0 < m) :
    4*Real.exp (-rate q*m) * Real.exp m ≤ 1 - Real.exp (-cost q m) := by
  have hp : 1 ≤ q := threshold_one.trans hq
  have h₁ : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hc := cost_bounds hp m
  apply le_trans _ (retention_lower hc.1 hc.2)
  have he : cost q m = Real.exp (-(10*(m:ℝ))*Real.log (100*q)) := by
    rw [neg_mul,Real.exp_neg,show (10:ℝ)*m = ((10*m:ℕ):ℝ) by push_cast; rfl,
      Real.exp_nat_mul,Real.exp_log (by positivity)]
    rfl
  rw [he,le_div_iff₀ (by norm_num)]
  have hm' := mul_le_mul_of_nonneg_right (rate_bound hq) (Nat.cast_nonneg (α := ℝ) m)
  have hh : (8:ℝ) ≤ Real.exp 8 := le_trans (by norm_num) (Real.add_one_le_exp _)
  calc
    _ = 8*(Real.exp (-rate q*m)*Real.exp m) := by ring
    _ ≤ Real.exp 8*(Real.exp (-rate q*m)*Real.exp m) :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ ≤ _ := by rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]; linarith

theorem cost_count (hq : 1 ≤ q) (m : ℕ) :
    (100*q)^(5*m) * cost q m ≤ ((100*q)⁻¹)^m := by
  have hp : 1 ≤ 100*q := by linarith
  unfold cost
  rw [show 10*m = 5*m+5*m by omega,pow_add,mul_inv,mul_inv_cancel_left₀ (by positivity),inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hp (show m ≤ 5*m by omega))


end AKSChecks.Arcs.Halving
end

