import HeavyAlgebra
import LevelSums

/- The deterministic heavy-pair estimate, including the transposed
cut hypothesis when the larger coordinate is on the column side. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw
open Dyadic
variable {n : ℕ} {D C : ℝ} {M : Fin n → Fin n → ℝ}

namespace Dyadic

theorem row_box (hm : ∀ i j, 0 ≤ M i j) (hr : ∀ i, ∑ j, M i j ≤ 2*D)
    (X Y : Finset (Fin n)) :
    (∑ i ∈ X, ∑ j ∈ Y, M i j) ≤ 2*D*X.card := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => (sum_le_sum_of_subset_of_nonneg (subset_univ Y)
    (fun j _ _ => hm i j)).trans (hr i)

theorem half_box (hn : 0 < n) (hd : 0 < D) (hc : 1 ≤ C) (hm : ∀ i j, 0 ≤ M i j)
    (hr : ∀ i, ∑ j, M i j ≤ 2*D) (hcut : Cut M D C)
    (f h : Fin n → ℤ) (a b : ℕ) (hab : scale b ≤ scale a)
    (hl : Real.sqrt D < 4*(scale a*scale b)) :
    scale a*scale b*(∑ i ∈ part f a, ∑ j ∈ part h b, M i j) ≤
      C*(4*Real.sqrt D*energy f a*energy h b/n +
        2*Real.sqrt D*weight (Real.sqrt D) a b*(energy f a+energy h b)) := by
  apply ratio_scale hab (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Real.sqrt_pos.mpr hd) hc
    (by positivity) hl
  · rw [Real.sq_sqrt hd.le]
    exact row_box hm hr _ _
  · rw [Real.sq_sqrt hd.le]
    exact hcut _ _

theorem all_box (hn : 0 < n) (hd : 0 < D) (hc : 1 ≤ C) (hm : ∀ i j, 0 ≤ M i j)
    (hr : ∀ i, ∑ j, M i j ≤ 2*D) (hs : ∀ j, ∑ i, M i j ≤ 2*D)
    (hcut : Cut M D C) (hrev : Cut (fun i j => M j i) D C)
    (f h : Fin n → ℤ) (a b : ℕ) (hl : Real.sqrt D < 4*(scale a*scale b)) :
    scale a*scale b*(∑ i ∈ part f a, ∑ j ∈ part h b, M i j) ≤
      C*(4*Real.sqrt D*energy f a*energy h b/n +
        2*Real.sqrt D*weight (Real.sqrt D) a b*(energy f a+energy h b)) := by
  rcases le_total (scale b) (scale a) with hab|hab
  · exact half_box hn hd hc hm hr hcut f h a b hab hl
  rw [mul_comm (scale a),sum_comm,mul_right_comm (4*Real.sqrt D),weight_symm,
    add_comm (energy f a)]
  rw [mul_comm (scale a)] at hl
  exact half_box (M := fun i j => M j i) hn hd hc (fun i j => hm j i) hs hrev h f b a hab hl

theorem product_le (f h : Fin n → ℤ) {a b : ℕ} {i j : Fin n}
    (hi : i ∈ part f a) (hj : j ∈ part h b) :
    |(f i:ℝ)*(h j:ℝ)| ≤ 4*(scale a*scale b) := by
  rw [abs_mul,← (mem_filter.mp hi).2,← (mem_filter.mp hj).2]
  have ha := scale_pos (height f i)
  exact (mul_le_mul (upper f i) (upper h j) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem heavy_box (hn : 0 < n) (hd : 0 < D) (hc : 1 ≤ C) (hm : ∀ i j, 0 ≤ M i j)
    (hr : ∀ i, ∑ j, M i j ≤ 2*D) (hs : ∀ j, ∑ i, M i j ≤ 2*D)
    (hcut : Cut M D C) (hrev : Cut (fun i j => M j i) D C)
    (f h : Fin n → ℤ) (a b : ℕ) :
    (∑ i ∈ part f a, ∑ j ∈ part h b, M i j * |(f i:ℝ)*(h j:ℝ) - light D f h i j|) ≤
      4*(C*(4*Real.sqrt D*energy f a*energy h b/n +
        2*Real.sqrt D*weight (Real.sqrt D) a b*(energy f a+energy h b))) := by
  have ha := scale_pos a
  have hb := scale_pos b
  by_cases hl : Real.sqrt D < 4*(scale a*scale b)
  · apply le_trans _ (mul_le_mul_of_nonneg_left
      (all_box hn hd hc hm hr hs hcut hrev f h a b hl) (by norm_num : (0:ℝ) ≤ 4))
    rw [← mul_assoc]
    simp only [mul_sum]
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    rw [mul_comm _ (M i j)]
    apply mul_le_mul_of_nonneg_left _ (hm i j)
    unfold light
    split
    · rw [sub_self,abs_zero]; positivity
    · rw [sub_zero]; exact product_le f h hi hj
  · have hw : 0 ≤ weight (Real.sqrt D) a b := add_nonneg
      (wave_pos (Real.sqrt_pos.mpr hd) (div_pos ha hb)).le
      (wave_pos (Real.sqrt_pos.mpr hd) (div_pos hb ha)).le
    have he : 0 ≤ C := by linarith
    have hx := energy_nonneg f a
    have hy := energy_nonneg h b
    apply le_trans (b := (0:ℝ)) _ (by positivity)
    apply le_of_eq
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    simp [light,(product_le f h hi hj).trans (le_of_not_gt hl)]

end Dyadic

theorem heavy_sum (hn : 0 < n) (hd : 0 < D) (hc : 1 ≤ C) (hm : ∀ i j, 0 ≤ M i j)
    (hr : ∀ i, ∑ j, M i j ≤ 2*D) (hs : ∀ j, ∑ i, M i j ≤ 2*D)
    (hcut : Cut M D C) (hrev : Cut (fun i j => M j i) D C)
    (f h : Fin n → ℤ) (hf : (∑ i, (f i:ℝ)^2) ≤ 4*n) (hh : (∑ j, (h j:ℝ)^2) ≤ 4*n) :
    (∑ i, ∑ j, M i j * |(f i:ℝ)*(h j:ℝ) - light D f h i j|) ≤
      3000*C*Real.sqrt D*n := by
  rw [← by_blocks f h (fun i j => M i j * |(f i:ℝ)*(h j:ℝ) - light D f h i j|)
    (fun i j hi => by simp [light,hi]) (fun i j hj => by simp [light,hj])]
  apply le_trans _ (total_cost hn (Real.sqrt_pos.mpr hd) hc f h hf hh)
  exact sum_le_sum fun a _ => sum_le_sum fun b _ => heavy_box hn hd hc hm hr hs hcut hrev f h a b

end AKSChecks.Arcs.Draw
end
