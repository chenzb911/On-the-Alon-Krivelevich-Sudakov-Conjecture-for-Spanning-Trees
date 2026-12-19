import ForestEstimate
import Ordered

/- Numerical conversion of the regular subgraph lemma. Only the lower
bound k ≥ D from the asymptotic degree estimate is used. -/
open Finset
noncomputable section
namespace AKSChecks.Reduction
open Trees Routes Sampling Sampling.Forest
variable {n k : ℕ} {C D : ℝ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]

structure Controlled (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (k : ℕ) (C D : ℝ) : Prop where
  degree : D ≤ k
  reg : H.IsRegularOfDegree k
  spec : spectral H ((C/Real.sqrt D)*k)
  girth : ∀ y s, (cycles H y s).Nonempty → (n:ℝ) < (240*D)^s
  counts : ∀ y s, (n:ℝ) < (240*D)^s → s ≤ n →
    ((cycles H y s).card:ℝ) ≤ C^s * (D^s / n + (Real.log D)^s)

/-- The absolute constant can be increased uniformly. -/
theorem Controlled.enlarge (hc : 0 ≤ C) (hd : 1 ≤ D) (h : Controlled H k C D)
    {B : ℝ} (hb : C ≤ B) : Controlled H k B D := by
  have hD : 0 < D := by linarith
  have hlog := Real.log_nonneg hd
  refine ⟨h.degree,h.reg,spectral_mono H (by positivity)
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb (Real.sqrt_nonneg _))
      (Nat.cast_nonneg k)) h.spec,h.girth,?_⟩
  intro y s hs hn
  exact (h.counts y s hs hn).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hc hb _) (by positivity))

theorem log_power (hd : 1 ≤ D) : (Real.log D)^2 ≤ 16 * Real.sqrt D := by
  have hd0 : 0 < D := by linarith
  have he := Real.log_le_rpow_div hd0.le (by norm_num : (0:ℝ) < 1/4)
  apply (pow_le_pow_left₀ (Real.log_nonneg hd) he 2).trans
  rw [div_pow,← Real.rpow_mul_natCast hd0.le,Real.sqrt_eq_rpow]
  norm_num
  exact le_of_eq (by ring)

theorem host_rate (hd : 1 ≤ D) (hc : 3840 ≤ C) (hk : D ≤ k) :
    (Real.log D / k)^2 * (240*D) ≤ C / Real.sqrt D := by
  have hd0 : 0 < D := by linarith
  have hk0 : 0 < (k:ℝ) := hd0.trans_le hk
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (div_nonneg (Real.log_nonneg hd) hk0.le)
    (div_le_div_of_nonneg_left (Real.log_nonneg hd) hd0 hk) 2) (by positivity : 0 ≤ 240*D)).trans
  rw [div_pow]
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (log_power hd)
    (sq_nonneg D)) (by positivity : 0 ≤ 240*D)).trans
  apply le_trans _ (div_le_div_of_nonneg_right hc (Real.sqrt_nonneg D))
  apply le_of_eq
  field_simp
  nlinarith [Real.sq_sqrt hd0.le]

theorem Controlled.host (h : Controlled H k C D) (hn : 0 < n) (hd : 1 ≤ D)
    (hc : 3840 ≤ C) (hs : 3*(C/Real.sqrt D) ≤ 1) : Host H k (C/Real.sqrt D) C D := by
  have hd0 : 0 < D := by linarith
  have hc0 : 0 < C := by linarith
  have hk : 0 < (k:ℝ) := hd0.trans_le h.degree
  refine ⟨hn,by exact_mod_cast hk,h.reg,h.spec,by positivity,by linarith,by linarith,
    hd,h.degree,host_rate hd hc h.degree,?_,h.girth,h.counts⟩
  rw [div_pow,Real.sq_sqrt hd0.le]
  exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) hd0 h.degree).trans
    (div_le_div_of_nonneg_right (by nlinarith) hd0.le)

end AKSChecks.Reduction
end
