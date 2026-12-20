import CutCandidates

/- A single exponential parameter works for all admissible r. When
the expected cut is small, use a logarithmic tilt. In the other range
the cut threshold itself absorbs the logarithm. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw
open Paired.Seeds ProductLaw Rings
variable {n : ℕ} {p q D : ℝ}

namespace CutTail
variable {x y z N m w r : ℝ}

theorem log_scale (hz : 1 ≤ z) :
    1/2 ≤ Real.log (100*z) ∧
    (Real.exp (Real.log (100*z)/8))^8 = 100*z := by
  constructor
  · apply (Real.le_log_iff_exp_le (by positivity)).mpr
    apply (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
    linarith
  · rw [← Real.exp_nat_mul,show ((8:ℕ):ℝ)*(Real.log (100*z)/8) = Real.log (100*z) by ring,
      Real.exp_log (by positivity)]

theorem small_mean (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : 0 < N)
    (hym : y ≤ m) (hw : 1 ≤ w) (hd : w^8 ≤ 100*D) (hs : w^8*m ≤ 100*N)
    (hl : D*x ≤ w^3*m) :
    (D*x*y/N + Real.sqrt (x*y))*w ≤ 110*m := by
  have hm := hy.trans hym
  have hw' : 0 < w := by linarith
  have hu : w^4*y ≤ 100*N := by
    apply le_trans _ hs
    exact mul_le_mul (pow_le_pow_right₀ hw (by decide : 4 ≤ 8)) hym hy (by positivity)
  have h₁ : (D*x*y/N)*w ≤ 100*m := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ y*w by positivity),
      mul_le_mul_of_nonneg_right hu hm]
  have h₂ : Real.sqrt (x*y)*w ≤ 10*m := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have hle : x*w^2 ≤ 100*m := by
      apply le_of_mul_le_mul_right _ (show 0 < w^3 by positivity)
      have h₁' := (pow_le_pow_right₀ hw (by decide : 5 ≤ 8)).trans hd
      linarith only [mul_le_mul_of_nonneg_right h₁' hx,hl]
    linarith only [mul_le_mul hle hym hy (by positivity)]
  linarith only [h₁,h₂]

theorem large_threshold (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : m ≤ x+y) (hw : 1 ≤ w)
    (hl : w^3*m ≤ D*x) (hr : 1 ≤ r) (hu : r^3 ≤ D) :
    w*m ≤ D/r^2*x + r*y := by
  have hr' : 0 < r := by linarith
  have hw' : 0 < w := by linarith
  have hd : 0 < D := (by positivity : 0 < r^3).trans_le hu
  by_cases h : r ≤ w
  · have hh : w*m ≤ D/w^2*x := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith
    apply hh.trans
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hd.le (by positivity) (pow_le_pow_left₀ hr'.le h 2)) hx
  · have h₁ : r ≤ D/r^2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
    apply (mul_le_mul_of_nonneg_left hm hw'.le).trans
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right ((le_of_not_ge h).trans h₁) hx)
      (mul_le_mul_of_nonneg_right (le_of_not_ge h) hy)

theorem scale_reserving_tree (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : 0 < N)
    (hxm : x ≤ m) (hym : y ≤ m) (hm : m ≤ x+y)
    (hz : 1 ≤ z) (hD : z ≤ D) (hN : z*m ≤ N) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ r : ℝ, 1 ≤ r → r^3 ≤ D →
      100*Real.log (100*z)*m + 8*(D*x*y/N + Real.sqrt (x*y))*Real.exp t + t*m ≤
        t*(cutConstant*(D*x*y/N+x+y+D/r^2*x+r*y)) := by
  let w := Real.exp (Real.log (100*z)/8)
  obtain ⟨hz',he⟩ := log_scale hz
  have hw : 1 ≤ w := Real.one_le_exp_iff.mpr (by linarith)
  have hd : 0 < D := by linarith
  have hm' := hx.trans hxm
  have hm₁ : 0 ≤ D*x*y/N := by positivity
  by_cases hs : D*x ≤ w^3*m
  · have hb := small_mean hx hy hn hym hw (by linarith only [he,hD] : w^8 ≤ 100*D)
      (by unfold w; rw [he]; linarith) hs
    refine ⟨Real.log (100*z)/8,by linarith,?_⟩
    intro r hr _
    have hle : m ≤ D*x*y/N+x+y+D/r^2*x+r*y := by
      linarith only [hm,hm₁,show 0 ≤ D/r^2*x by positivity,show 0 ≤ r*y by positivity]
    have hl : 0 ≤ Real.log (100*z) := by linarith
    unfold w at hb
    unfold cutConstant
    linarith only [hb,mul_le_mul_of_nonneg_right hz' hm',
      mul_le_mul_of_nonneg_left hle hl,hm']
  · refine ⟨1/2,by norm_num,?_⟩
    intro r hr hu
    have hb := large_threshold hx hy hm hw (le_of_not_ge hs) hr hu
    have hsqrt : Real.sqrt (x*y) ≤ m :=
      Real.sqrt_le_iff.mpr ⟨hm',by rw [sq]; exact mul_le_mul hxm hym hy hm'⟩
    have he' : Real.exp (1/2) ≤ 2 :=
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    have hlog : Real.log (100*z) ≤ 8*w := by
      unfold w
      linarith only [Real.add_one_le_exp (Real.log (100*z)/8)]
    unfold cutConstant
    linarith only [hb,hsqrt,hm,hm',hm₁,mul_le_mul_of_nonneg_right hlog hm',
      mul_le_mul_of_nonneg_left he' (show 0 ≤ D*x*y/N + Real.sqrt (x*y) by positivity),
      show 0 ≤ D/r^2*x by positivity,show 0 ≤ r*y by positivity]

theorem scale (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : 0 < N)
    (hxm : x ≤ m) (hym : y ≤ m) (hm : m ≤ x+y)
    (hz : 1 ≤ z) (hD : z ≤ D) (hN : z*m ≤ N) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ r : ℝ, 1 ≤ r → r^3 ≤ D →
      100*Real.log (100*z)*m + 8*(D*x*y/N + Real.sqrt (x*y))*Real.exp t ≤
        t*(cutConstant*(D*x*y/N+x+y+D/r^2*x+r*y)) := by
  obtain ⟨t,ht,h⟩ := scale_reserving_tree hx hy hn hxm hym hm hz hD hN
  exact ⟨t,ht,fun r hr hu => (le_add_of_nonneg_right
    (mul_nonneg ht (hx.trans hxm))).trans (h r hr hu)⟩

end CutTail

end AKSChecks.Arcs.Draw
end

