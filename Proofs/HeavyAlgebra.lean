import RatioWeight

/- Optimization of the free cut parameter. The larger coordinate is on
the row side. Beyond the square-root scale, the row sum alone suffices. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw.Dyadic

theorem raw_parameter {z t : ℝ} (hz : 1 ≤ z) (ht : z ≤ t) :
    ∃ r : ℝ, 1 ≤ r ∧ z*r = t*wave t z ∧ t^2/r^2 ≤ z*(t*wave t z) := by
  have hz' : 0 < z := by linarith
  have ht' : 0 < t := by linarith
  let w := quarter (z/t)
  have hw : 0 < w := quarter_pos (by positivity)
  have h₁ : w ≤ 1 := quarter_le_one (by positivity) ((div_le_one ht').mpr ht)
  have h₄ : w^4*t = z := by rw [show w^4 = z/t from quarter_four (by positivity),
    div_mul_cancel₀ _ ht'.ne']
  rw [wave,if_pos ht]
  refine ⟨1/w^3,(one_le_div (by positivity)).mpr (pow_le_one₀ hw.le h₁),?_,?_⟩
  · change z*(1/w^3) = t*w
    rw [← h₄]
    field_simp; ring
  · change t^2/(1/w^3)^2 ≤ z*(t*w)
    rw [← h₄,div_pow,one_pow,one_div,div_inv_eq_mul]
    calc
      _ = (t^2*w^5)*w := by ring
      _ ≤ t^2*w^5 := mul_le_of_le_one_right (by positivity) h₁
      _ = _ := by ring

theorem parameter {z t : ℝ} (hz : 1 ≤ z) (ht : z ≤ t) :
    ∃ r : ℝ, 1 ≤ r ∧ r^3 ≤ t^2 ∧ z*r ≤ t*wave t z ∧ t^2/r^2 ≤ z*(t*wave t z) := by
  obtain ⟨r,hr,he,hh⟩ := raw_parameter hz ht
  by_cases hu : r^3 ≤ t^2
  · exact ⟨r,hr,hu,he.le,hh⟩
  let u := (t^2) ^ ((↑(3:ℕ):ℝ)⁻¹)
  have ha : u^3 = t^2 := Real.rpow_inv_natCast_pow (sq_nonneg t) (by decide)
  have hu' : 0 < u := by have ht' : 0 < t := by linarith
                         unfold u
                         positivity
  have hl : 1 ≤ u := by
    apply (pow_le_pow_iff_left₀ zero_le_one hu'.le (show 3 ≠ 0 by decide)).mp
    rw [one_pow,ha]
    exact one_le_pow₀ (by linarith)
  have hr' : u ≤ r := by
    apply (pow_le_pow_iff_left₀ hu'.le (by linarith) (show 3 ≠ 0 by decide)).mp
    rw [ha]
    exact le_of_not_ge hu
  refine ⟨u,hl,ha.le,(mul_le_mul_of_nonneg_left hr' (by linarith : 0 ≤ z)).trans he.le,?_⟩
  rw [← ha,← he,show u^3/u^2 = u by field_simp; ring]
  exact hr'.trans ((le_mul_of_one_le_left (by linarith : 0 ≤ r) hz).trans
    (le_mul_of_one_le_left (by nlinarith : 0 ≤ z*r) hz))

theorem heavy_ratio {a b x y t C m N : ℝ}
    (hb : 0 < b) (hab : b ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 < t) (hc : 1 ≤ C) (hn : 0 < N) (hbig : t < 4*(a*b))
    (hrow : m ≤ 2*t^2*x)
    (hcut : ∀ r : ℝ, 1 ≤ r → r^3 ≤ t^2 → m ≤ C*(t^2*x*y/N+x+y+t^2/r^2*x+r*y)) :
    a*b*m ≤ C*(4*t*(a^2*x)*(b^2*y)/N + 2*t*wave t (a/b)*(a^2*x+b^2*y)) := by
  have ha := hb.trans_le hab
  have hz : 1 ≤ a/b := (one_le_div hb).mpr hab
  have hw := wave_pos ht (div_pos ha hb)
  have hc' : 0 < C := by linarith
  by_cases ht' : a/b ≤ t
  · obtain ⟨r,hr,hu,he,hh⟩ := parameter hz ht'
    have h₁ : 1 ≤ a/b*(t*wave t (a/b)) := by
      exact one_le_mul_of_one_le_of_one_le hz ((one_le_mul_of_one_le_of_one_le hz hr).trans he)
    have h₂ : a*b*(a/b) = a^2 := by field_simp; ring
    have h₃ : a*b*r ≤ b^2*(t*wave t (a/b)) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left he (sq_nonneg b))
      exact le_of_eq (by field_simp; ring)
    have hr₁ : a*b ≤ a^2*(t*wave t (a/b)) := by
      rw [← h₂,mul_assoc]
      exact le_mul_of_one_le_right (by positivity) h₁
    have hr₂ : a*b*(t^2/r^2) ≤ a^2*(t*wave t (a/b)) := by
      rw [← h₂,mul_assoc (a*b) (a/b)]
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    have hr₃ : a*b ≤ b^2*(t*wave t (a/b)) := (le_mul_of_one_le_right (by positivity) hr).trans h₃
    have hmean : a*b*(t^2*x*y/N) ≤ 4*t*(a^2*x)*(b^2*y)/N := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hn.le
      linarith only [mul_le_mul_of_nonneg_right hbig.le (by positivity : 0 ≤ a*b*t*x*y)]
    apply (mul_le_mul_of_nonneg_left (hcut r hr hu) (by positivity : 0 ≤ a*b)).trans
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hc'.le
    linarith only [hmean,mul_le_mul_of_nonneg_right hr₁ hx,mul_le_mul_of_nonneg_right hr₂ hx,
      mul_le_mul_of_nonneg_right hr₃ hy,mul_le_mul_of_nonneg_right h₃ hy]
  · have he : a*b*(2*t^2*x) = 2*t*wave t (a/b)*(a^2*x) := by
      rw [wave,if_neg ht']
      field_simp
      ring
    apply (mul_le_mul_of_nonneg_left hrow (by positivity : 0 ≤ a*b)).trans
    rw [he]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) hc)
    apply le_add_of_nonneg_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem ratio_scale {j k : ℕ} {x y t C m N : ℝ}
    (hab : scale k ≤ scale j) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 < t) (hc : 1 ≤ C) (hn : 0 < N) (hbig : t < 4*(scale j*scale k))
    (hrow : m ≤ 2*t^2*x)
    (hcut : ∀ r : ℝ, 1 ≤ r → r^3 ≤ t^2 → m ≤ C*(t^2*x*y/N+x+y+t^2/r^2*x+r*y)) :
    scale j*scale k*m ≤ C*(4*t*(scale j^2*x)*(scale k^2*y)/N +
      2*t*weight t j k*(scale j^2*x+scale k^2*y)) := by
  apply (heavy_ratio (scale_pos k) hab hx hy ht hc hn hbig hrow hcut).trans
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_add_of_nonneg_right (wave_pos ht (div_pos (scale_pos k) (scale_pos j))).le

end AKSChecks.Arcs.Draw.Dyadic
end
