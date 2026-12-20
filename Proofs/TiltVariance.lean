import TiltPairs

/- No normalization is needed in the moment bounds. In particular, we do
not assume positivity of the mass whose lower bound is being proved. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Tilt
open Draw Paired.Seeds
variable {n : ℕ}

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D p : ℝ}
    {U : Finset (Fin n)} {A : Family n} {v : Fin n}

theorem variance_coeff (hd : 0 < D) {q : ℝ} (hq : q * p = D) :
    q * (2*p + q * (4 * (p * slope D)^2)) ≤ 3*D := by
  have hs := Real.sqrt_pos.mpr hd
  calc
    _ = 2 * D + 4 * D^2 * (slope D)^2 := by
      rw [show q * (2*p + q * (4 * (p * slope D)^2)) =
        2*(q*p) + 4*(q*p)^2 * (slope D)^2 by ring,hq]
    _ = 2 * D + 16 * D / 10000 := by
      unfold slope
      rw [div_pow,mul_pow,Real.sq_sqrt hd.le]
      field_simp
      ring
    _ ≤ _ := by linarith

theorem Free.variance (h : Free G D U A v) (r : Rate p) (st : Stable G D p U)
    (hd : 0 < D) (hq : (G.degree v : ℝ)*p = D) (out : Bool) :
    avg p (fun w => (deg G w v true out - D)^2 * weight G D U A w) ≤
      3*D * Z G D p U A := by
  let S := star G v
  have hdg (w : Ω n) : deg G w v true out - D = ∑ e ∈ S, offset v out p e w := by
    simp only [offset,S,sum_sub_distrib,sum_const,nsmul_eq_mul,card_star,hq,deg_bits]
  let c := 4 * (p * slope D)^2
  have hu (e : Edge n) (he : e ∈ S) :
      (∑ g ∈ S, avg p (fun w => offset v out p e w *
        (offset v out p g w * weight G D U A w))) ≤
        (2*p + (S.card : ℝ) * c) * Z G D p U A := by
    apply (sum_le_sum fun g hg => h.pair r st out he hg).trans
    rw [← sum_mul,sum_add_distrib,sum_ite_eq_of_mem S e (fun _ => 2*p) he,sum_const,nsmul_eq_mul]
  have he : avg p (fun w => (deg G w v true out - D)^2 * weight G D U A w) =
      ∑ e ∈ S, ∑ g ∈ S, avg p (fun w => offset v out p e w *
        (offset v out p g w * weight G D U A w)) := by
    simp only [hdg,pow_two,avg,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [sum_comm]
    simp only [mul_left_comm (offset v out p e _)]
  rw [he]
  apply (sum_le_sum hu).trans
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Z_nn r)
  simpa only [S,card_star] using variance_coeff hd hq

theorem Free.deviation (h : Free G D U A v) (r : Rate p) (st : Stable G D p U)
    (hd : 0 < D) (hq : (G.degree v : ℝ)*p = D) (out : Bool) :
    avg p (fun w => |deg G w v true out - D| * weight G D U A w) ≤
      Real.sqrt (3*D) * Z G D p U A := by
  let s := Real.sqrt (3*D)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s^2 = 3*D := Real.sq_sqrt (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 2*s by positivity)
  rw [← avg_scale]
  apply le_trans (b := avg p (fun w => (deg G w v true out - D)^2 * weight G D U A w +
    (3*D) * weight G D U A w))
  · apply avg_mono r
    intro w
    rw [← add_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (weight_nn _ _ _ _ _)
    generalize deg G w v true out - D = x
    nlinarith [sq_nonneg (|x| - s),sq_abs x]
  rw [avg_add,avg_scale]
  change _ + 3*D * Z G D p U A ≤ 2*s * (s * Z G D p U A)
  rw [show 2*s * (s * Z G D p U A) = 2*s^2*Z G D p U A by ring,hs2]
  linarith [h.variance r st hd hq out]

theorem Free.penalty (h : Free G D U A v) (r : Rate p) (st : Stable G D p U)
    (hd : 0 < D) (hq : (G.degree v : ℝ)*p = D) :
    avg p (fun w => loss G D v w * weight G D U A w) ≤ (4/100)*Z G D p U A := by
  have hs : Real.sqrt (3*D) ≤ 2 * Real.sqrt D := by
    nlinarith [Real.sq_sqrt hd.le,Real.sq_sqrt (show 0 ≤ 3*D by positivity),Real.sqrt_nonneg D]
  have h1 := (h.deviation r st hd hq true).trans (mul_le_mul_of_nonneg_right hs (Z_nn r))
  have h2 := (h.deviation r st hd hq false).trans (mul_le_mul_of_nonneg_right hs (Z_nn r))
  apply le_of_mul_le_mul_left _ (show 0 < 100 * Real.sqrt D by positivity)
  rw [← avg_scale]
  have hs' : 100 * Real.sqrt D ≠ 0 := by positivity
  simp only [loss,← mul_assoc,mul_div_cancel₀ _ hs',add_mul,avg_add]
  linarith

end AKSChecks.Arcs.Tilt
end
