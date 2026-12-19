import AKSChecks
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative

/- A self-contained disk argument for Section 5. Repeated polar
derivatives replace the invocation of the Grace–Walsh–Szegő theorem.
Only the open disk of radius 1/5 is needed. -/

open Polynomial Finset
open scoped ComplexConjugate
noncomputable section
namespace AKSChecks.Polar

def safe (p : ℂ[X]) : Prop := ∀ z : ℂ, ‖z‖ < 1/5 → p.eval z ≠ 0

def axis (z u : ℂ) := 1 - 25 * z * conj u

/-- All root contributions lie in a common open half-plane. -/
theorem half_plane (z u v : ℂ) (hz : ‖z‖ < 1/5) (hu : ‖u‖ < 1/5)
    (hv : ‖v - 1‖ ≤ 5 * ‖v*z-u‖) : 0 < (axis z u * v).re := by
  have hs : Complex.normSq (v-1) ≤ 25 * Complex.normSq (v*z-u) := by
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (v-1), norm_nonneg (v*z-u)]
  rw [Complex.normSq_sub, Complex.normSq_sub, Complex.normSq_one,
    Complex.normSq_mul, map_one, mul_one] at hs
  have hk : (axis z u * v).re = v.re - 25 * (v*z*conj u).re := by
    rw [show axis z u * v = v - (25:ℂ) * (v*z*conj u) by unfold axis; ring]
    simp [Complex.mul_re]
  have hz' : 25 * Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have hu' : 25 * Complex.normSq u < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg u]
  rw [hk]
  linarith [mul_lt_mul_of_pos_left hz' (show 0 < Complex.normSq v + 1 by
    linarith [Complex.normSq_nonneg v]), mul_le_mul_of_nonneg_left hz'.le (Complex.normSq_nonneg v)]

theorem root_term {z u r : ℂ} (hz : ‖z‖ < 1/5) (hu : ‖u‖ < 1/5)
    (hr : 1/5 ≤ ‖r‖) :
    0 < (axis z u * (1 + (u-z) / (z-r))).re := by
  have hne : z-r ≠ 0 := sub_ne_zero.mpr (fun h => (hz.trans_le hr).ne (congrArg norm h))
  let v := 1 + (u-z) / (z-r)
  have he : v*z-u = (v-1)*r := by
    unfold v
    field_simp
    ring
  apply half_plane _ _ _ hz hu
  change ‖v-1‖ ≤ 5 * ‖v*z-u‖
  rw [he,norm_mul]
  nlinarith [norm_nonneg (v-1)]

theorem safe_zero {p : ℂ[X]} (hp : safe p) : p ≠ 0 := by
  intro he
  have h := hp 0 (by norm_num)
  rw [he,eval_zero] at h
  exact h rfl

/-- Factor off a single root. The degree limit can exceed the true degree. -/
theorem factor {p : ℂ[X]} {m : ℕ} (h : p.natDegree ≠ 0)
    (hd : p.natDegree ≤ m+1) :
    ∃ (r : ℂ) (q : ℂ[X]), p = (X-C r)*q ∧ q.natDegree ≤ m := by
  obtain ⟨r,hr⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h))
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hr
  have hn : q ≠ 0 := by
    intro he
    simp [he] at hq
    simp [hq] at h
  rw [hq,natDegree_mul (X_sub_C_ne_zero r) hn,natDegree_X_sub_C] at hd
  exact ⟨r,q,hq,by omega⟩

def score (p : ℂ[X]) (m : ℕ) (z u : ℂ) :=
  (axis z u * ((m:ℂ) + (u-z) * (derivative p).eval z / p.eval z)).re

theorem score_positive (p : ℂ[X]) (m : ℕ) (hd : p.natDegree ≤ m)
    (hs : safe p) {z u : ℂ} (hz : ‖z‖ < 1/5) (hu : ‖u‖ < 1/5) :
    0 ≤ score p m z u ∧ (0 < m → 0 < score p m z u) := by
  have ha : 0 < (axis z u).re := by
    simpa using half_plane z u 1 hz hu (by simp)
  induction m generalizing p with
  | zero =>
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
    rw [he]
    simp [score]
  | succ m ih =>
    suffices 0 < score p (m+1) z u from ⟨this.le,fun _ => this⟩
    by_cases hc : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hc]
      simp [score,Complex.mul_re]
      positivity
    obtain ⟨r,q,he,hq⟩ := factor hc hd
    subst p
    have hr : 1/5 ≤ ‖r‖ := le_of_not_gt fun h => hs r h (by simp)
    have hsafe : safe q := by
      intro x hx hne
      exact hs x hx (by simp [hne])
    have hqz := hsafe z hz
    have hrz : z-r ≠ 0 := sub_ne_zero.mpr (fun h => (hz.trans_le hr).ne (congrArg norm h))
    have eq : score ((X-C r)*q) (m+1) z u =
        score q m z u + (axis z u * (1 + (u-z)/(z-r))).re := by
      unfold score
      rw [← Complex.add_re]
      congr 1
      simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
        one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, Nat.cast_succ]
      field_simp
      ring
    rw [eq]
    exact add_pos_of_nonneg_of_pos (ih q hq hsafe).1 (root_term hz hu hr)

def polar (m : ℕ) (u : ℂ) (p : ℂ[X]) :=
  C ((m:ℂ)+1) * p + (C u - X) * derivative p

theorem polar_safe {p : ℂ[X]} (m : ℕ) (hd : p.natDegree ≤ m+1)
    (hs : safe p) {u : ℂ} (hu : ‖u‖ < 1/5) : safe (polar m u p) := by
  intro z hz hzero
  have hp := (score_positive p (m+1) hd hs hz hu).2 (Nat.succ_pos m)
  have hn := hs z hz
  have he : (((m+1:ℕ):ℂ) + (u-z) * (derivative p).eval z / p.eval z) = 0 := by
    rw [← mul_div_cancel_right₀ ((m+1:ℕ):ℂ) hn, ← add_div, Nat.cast_succ]
    simp only [polar,eval_add,eval_mul,eval_sub,eval_C,eval_X] at hzero
    rw [hzero,zero_div]
  rw [score,he,mul_zero] at hp
  exact lt_irrefl _ hp

theorem polar_coeff (m : ℕ) (u : ℂ) (p : ℂ[X]) (i : ℕ) :
    (polar m u p).coeff i =
      ((m:ℂ)+1-i)*p.coeff i + u*((i:ℂ)+1)*p.coeff (i+1) := by
  rw [polar, sub_mul, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_derivative]
  cases i with
  | zero => rw [coeff_X_mul_zero]; push_cast; ring
  | succ i => rw [coeff_X_mul,coeff_derivative]; push_cast; ring

theorem polar_degree (m : ℕ) (u : ℂ) {p : ℂ[X]} (hd : p.natDegree ≤ m+1) :
    (polar m u p).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [polar_coeff,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i+1)]
  by_cases he : i = m+1
  · subst i; simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i)]
    ring

/-- Factorials remove all binomial denominators from the induction. -/
def bracket (m : ℕ) (f p : ℂ[X]) :=
  ∑ i ∈ range (m+1), (i.factorial : ℂ) * ((m-i).factorial : ℂ) * f.coeff i * p.coeff i

theorem split_bracket (m : ℕ) (g p : ℂ[X]) (r : ℂ) (hg : g.natDegree ≤ m) :
    bracket (m+1) ((X-C r)*g) p =
    (∑ i ∈ range (m+1), ((i+1).factorial:ℂ) * ((m-i).factorial:ℂ) * g.coeff i * p.coeff (i+1)) -
    ∑ i ∈ range (m+1), (i.factorial:ℂ) * ((m+1-i).factorial:ℂ) * (r*g.coeff i) * p.coeff i := by
  simp only [bracket,sub_mul,coeff_sub,coeff_C_mul,mul_sub,sum_sub_distrib]
  congr 1
  · rw [sum_range_succ']
    simp only [coeff_X_mul, coeff_X_mul_zero, Nat.succ_sub_succ_eq_sub, mul_zero, zero_mul, add_zero]
  · rw [sum_range_succ]
    rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < m+1)]
    ring

theorem bracket_step (m : ℕ) (g p : ℂ[X]) {r : ℂ} (hr : r ≠ 0) (hg : g.natDegree ≤ m) :
    bracket (m+1) ((X-C r)*g) p = -r * bracket m g (polar m (-1/r) p) := by
  rw [split_bracket m g p r hg, ← sum_sub_distrib, bracket, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hle : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [polar_coeff, show m+1-i = m-i+1 by omega, Nat.factorial_succ i, Nat.factorial_succ (m-i)]
  push_cast [Nat.cast_sub hle]
  field_simp
  ring

theorem bracket_nonzero (m : ℕ) (f p : ℂ[X]) (hf : f.natDegree ≤ m)
    (hp : p.natDegree ≤ m) (hfree : ∀ z : ℂ, ‖z‖ ≤ 5 → f.eval z ≠ 0) (hs : safe p) :
    bracket m f p ≠ 0 := by
  induction m generalizing f p with
  | zero =>
    simpa [bracket,coeff_zero_eq_eval_zero] using
      mul_ne_zero (hfree 0 (by norm_num)) (hs 0 (by norm_num))
  | succ m ih =>
    by_cases hc : f.natDegree = 0
    · rw [bracket, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
      · simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.sub_zero,coeff_zero_eq_eval_zero]
        exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          (hfree 0 (by norm_num))) (hs 0 (by norm_num))
      · intro i _ hne
        rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i)]
        ring
    obtain ⟨r,g,he,hg⟩ := factor hc hf
    subst f
    have hr : 5 < ‖r‖ := lt_of_not_ge fun h => hfree r h (by simp)
    have hr0 : r ≠ 0 := norm_pos_iff.mp (by linarith)
    have hu : ‖(-1/r : ℂ)‖ < 1/5 := by
      rw [norm_div,norm_neg,norm_one]
      exact one_div_lt_one_div_of_lt (by norm_num) hr
    have hz : ∀ z : ℂ, ‖z‖ ≤ 5 → g.eval z ≠ 0 := by
      intro z h hzero
      exact hfree z h (by simp [hzero])
    rw [bracket_step m g p hr0 hg]
    exact mul_ne_zero (neg_ne_zero.mpr hr0)
      (ih g _ hg (polar_degree m _ hp) hz (polar_safe m hp hs hu))

def diagonal (n : ℕ) : ℂ[X] :=
  ∑ i ∈ range (n+1), monomial i (((n:ℂ)^i) / i.factorial)

theorem diagonal_safe (n : ℕ) : safe (diagonal n) := by
  intro z hz
  rw [diagonal,eval_finset_sum]
  have he (i : ℕ) : eval z (monomial i ((n:ℂ)^i / i.factorial)) =
      ((n:ℂ) * z)^i / i.factorial := by rw [eval_monomial,mul_pow]; ring
  simp_rw [he]
  exact diagonal_nonzero n z hz.le

theorem diagonal_coeff (n i : ℕ) (hi : i ∈ range (n+1)) :
    (diagonal n).coeff i = (n:ℂ)^i / i.factorial := by
  rw [diagonal,finset_sum_coeff]
  simp only [coeff_monomial, sum_ite_eq', if_pos hi]

/-- The coefficient lift in the manuscript, with the stronger
normalization that f(0) can be any nonzero number. -/
theorem coefficient_lift (n : ℕ) (f : ℂ[X]) (hd : f.natDegree ≤ n)
    (hfree : ∀ z : ℂ, ‖z‖ ≤ 5 → f.eval z ≠ 0) :
    (∑ i ∈ range (n+1), ((n:ℂ)^i / ((n.factorial:ℂ) / (n-i).factorial)) * f.coeff i) ≠ 0 := by
  have hdiag : (diagonal n).natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp hi))
  have hn := bracket_nonzero n f (diagonal n) hd hdiag hfree (diagonal_safe n)
  have he : bracket n f (diagonal n) =
      n.factorial * (∑ i ∈ range (n+1),
        ((n:ℂ)^i / ((n.factorial:ℂ) / (n-i).factorial)) * f.coeff i) := by
    rw [bracket,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [diagonal_coeff n i hi]
    have hfac (k : ℕ) : (k.factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [div_div_eq_mul_div]
    field_simp [hfac]
    ring
  rw [he] at hn
  exact right_ne_zero_of_mul hn

end AKSChecks.Polar
end
