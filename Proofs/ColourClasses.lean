import ColourCuts

/- Bounds on the two moments of the capacities of the dyadic classes.
The classes beyond D/8 are empty and may safely be retained. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs
open Sampling Paired Kernels
variable {n D : ℕ} {c : ℝ} {A J R : Edges n} {r : Fin n → ℕ}

namespace Correction

def levels (D : ℕ) := range (Nat.log 2 D + 1)

def demand (r : Fin n → ℕ) (j : ℕ) (i : Fin n) :=
  if Nat.log 2 (r i) = j then r i else 0

theorem demand_le (r : Fin n → ℕ) (j : ℕ) (i : Fin n) : demand r j i ≤ r i := by
  unfold demand
  split <;> simp

theorem level_mem (hr : ∀ i, (r i : ℝ) ≤ D/8) (i : Fin n) :
    Nat.log 2 (r i) ∈ levels D := by
  have hi : (r i : ℝ) ≤ D := by linarith [hr i, Nat.cast_nonneg (α := ℝ) D]
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (by exact_mod_cast hi)))

theorem log_sq (j : ℕ) : (j+1)^2 ≤ 4*2^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ (2:ℕ) j]
    by_cases hj : j < 2
    · interval_cases j <;> norm_num
    · have ht : (j+1+1)^2 ≤ 2*(j+1)^2 := by
        nlinarith [Nat.mul_le_mul (show 2 ≤ j by omega) (show 2 ≤ j by omega)]
      linarith

theorem levels_card (hd : 0 < D) : ((levels D).card : ℝ) ≤ 2*Real.sqrt D := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),levels,card_range]
  have h := (log_sq (Nat.log 2 D)).trans (Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 hd.ne'))
  norm_num
  exact_mod_cast h

theorem levels_sum (hd : 0 < D) : (∑ j ∈ levels D, (2:ℝ)^j) ≤ 2*D := by
  have hg (k : ℕ) : (∑ j ∈ range k, (2:ℝ)^j) + 1 = 2^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,pow_succ]; linarith
  have hp : (2:ℝ)^Nat.log 2 D ≤ D := by exact_mod_cast Nat.pow_log_le_self 2 hd.ne'
  have h := hg (Nat.log 2 D + 1)
  rw [pow_succ] at h
  unfold levels
  linarith

theorem total_demand (hr : ∀ i, (r i : ℝ) ≤ D/8) :
    (∑ j ∈ levels D, ∑ i, (demand r j i : ℝ)) = ∑ i, (r i : ℝ) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [demand,level_mem hr i]

theorem weighted_demand (hr : ∀ i, (r i : ℝ) ≤ D/8) :
    (∑ j ∈ levels D, (2:ℝ)^j * ∑ i, (demand r j i : ℝ)) ≤ ∑ i, (r i : ℝ)^2 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  simp only [demand,Nat.cast_ite,Nat.cast_zero,mul_ite,mul_zero,sum_ite_eq,
    level_mem hr i,if_true]
  by_cases h : r i = 0
  · simp [h]
  · rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_log_le_self 2 h)
      (Nat.cast_nonneg _)

theorem demand_cauchy (hc : 1 ≤ c) (h₂ : (∑ i, (r i : ℝ)^2) ≤ c^2*D*n) :
    (∑ i, (r i : ℝ)) ≤ c*Real.sqrt D * n := by
  have hc' : 0 ≤ c := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ)) (fun i => (r i : ℝ))
  simp only [one_pow,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  exact hh.trans ((mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)).trans_eq (by ring))

theorem sum_capacity (hn : 0 < n) (hd : 0 < D) (hc : 1 ≤ c)
    (hr : ∀ i, (r i : ℝ) ≤ D/8) (h₂ : (∑ i, (r i : ℝ)^2) ≤ c^2*D*n) :
    (∑ j ∈ levels D, (capacity c (demand r j) : ℝ)) ≤ 8*c^2*Real.sqrt D := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  apply (sum_le_sum (s := levels D) (fun j _ => capacity_le c (demand r j))).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div,← mul_sum,total_demand hr]
  have ht : 4*(∑ i, (r i : ℝ))/n ≤ 4*c*Real.sqrt D :=
    (div_le_iff₀ hn').mpr (by linarith only [demand_cauchy hc h₂])
  have hb : 2*(c^2+1)+4*c ≤ 8*c^2 := by nlinarith
  linarith only [ht,mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg D),
    mul_le_mul_of_nonneg_right (levels_card hd) (show 0 ≤ c^2+1 by positivity)]

theorem weighted_capacity (hn : 0 < n) (hd : 0 < D) (hc : 1 ≤ c)
    (hr : ∀ i, (r i : ℝ) ≤ D/8) (h₂ : (∑ i, (r i : ℝ)^2) ≤ c^2*D*n) :
    (∑ j ∈ levels D, (2:ℝ)^(j+1) * capacity c (demand r j)) ≤ 16*c^2*D := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  apply (sum_le_sum (s := levels D) (fun j _ =>
    mul_le_mul_of_nonneg_left (capacity_le c (demand r j))
      (show 0 ≤ (2:ℝ)^(j+1) by positivity))).trans
  have he (j : ℕ) : (2:ℝ)^(j+1) * (c^2+1 + 4*(∑ i, (demand r j i:ℝ))/n) =
      2^j * (2*(c^2+1)) + 8*(2^j * ∑ i, (demand r j i:ℝ))/n := by ring
  simp_rw [he]
  rw [sum_add_distrib,← sum_mul,← sum_div,← mul_sum]
  have ht : 8*(∑ j ∈ levels D, (2:ℝ)^j * ∑ i, (demand r j i : ℝ))/n ≤ 8*c^2*D :=
    (div_le_iff₀ hn').mpr (by linarith only [(weighted_demand hr).trans h₂])
  have hb : 1 ≤ c^2 := by nlinarith
  linarith only [ht,mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) D),
    mul_le_mul_of_nonneg_right (levels_sum hd) (show 0 ≤ 2*(c^2+1) by positivity)]

end Correction

end AKSChecks.Arcs
end

