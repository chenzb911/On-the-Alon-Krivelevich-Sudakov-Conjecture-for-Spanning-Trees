import SignedLevels
import GridBounds

/- A coarse inverse mixing bound for one step of preliminary sparsification.
Cut estimates control the near-diagonal part of the dyadic decomposition;
absolute row and column sums suffice elsewhere. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw
open Dyadic Paired
variable {n : ℕ} {t : ℝ} {M : Fin n → Fin n → ℝ}

namespace Dyadic

theorem absolute_box (hr : ∀ i, ∑ j, |M i j| ≤ 2*t^6)
    (f h : Fin n → ℤ) (a b : ℕ) :
    |∑ i ∈ part f a, ∑ j ∈ part h b, (f i:ℝ)*M i j*(h j:ℝ)| ≤
      4*(scale a*scale b)*(2*t^6*(part f a).card) := by
  have ha := scale_pos a
  have hb := scale_pos b
  apply le_trans _ (mul_le_mul_of_nonneg_left (row_box (M := fun i j => |M i j|)
    (fun _ _ => abs_nonneg _) hr (part f a) (part h b)) (by positivity : 0 ≤ 4*(scale a*scale b)))
  simp only [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j hj
  rw [mul_right_comm,abs_mul]
  exact mul_le_mul_of_nonneg_right (product_le f h hi hj) (abs_nonneg _)

theorem inverse_ratio {a b x y m : ℝ} (ht : 0 < t) (hb : 0 < b) (hab : b ≤ a)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hrow : m ≤ 4*(a*b)*(2*t^6*x))
    (hcut : m ≤ 16*a*b*t^4*(x+y)) :
    m ≤ 16*t^5*(wave t (a/b)*(a^2*x+b^2*y)) := by
  have ha := hb.trans_le hab
  have hz := (one_le_div hb).mpr hab
  have hw := wave_pos ht (div_pos ha hb)
  by_cases h : a/b ≤ t
  · obtain ⟨r,hr,he,_⟩ := raw_parameter hz h
    have hu : a/b ≤ t*wave t (a/b) := (le_mul_of_one_le_right (by positivity) hr).trans_eq he
    have hv : a*b ≤ t*wave t (a/b)*b^2 := by
      apply le_trans _ (mul_le_mul_of_nonneg_right hu (sq_nonneg b))
      exact le_of_eq (by field_simp; ring)
    have hv' := hv.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hb.le hab 2) (by positivity))
    apply hcut.trans
    linarith only [mul_le_mul_of_nonneg_right hv' (by positivity : 0 ≤ t^4*x),
      mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ t^4*y)]
  · have he : 4*(a*b)*(2*t^6*x) = 8*t^5*(wave t (a/b)*(a^2*x)) := by
      rw [wave,if_neg h]
      field_simp
      ring
    apply hrow.trans
    rw [he]
    linarith only [show 0 ≤ t^5*wave t (a/b)*a^2*x by positivity,
      show 0 ≤ t^5*wave t (a/b)*b^2*y by positivity]

theorem inverse_half (ht : 0 < t) (hr : ∀ i, ∑ j, |M i j| ≤ 2*t^6)
    (hcut : ∀ X Y : Finset (Fin n), |∑ i ∈ X, ∑ j ∈ Y, M i j| ≤ t^4*(X.card+Y.card))
    (f h : Fin n → ℤ) (a b : ℕ) (hab : scale b ≤ scale a) :
    |∑ i ∈ part f a, ∑ j ∈ part h b, (f i:ℝ)*M i j*(h j:ℝ)| ≤
      16*t^5*(weight t a b*(energy f a+energy h b)) := by
  apply (inverse_ratio ht (scale_pos b) hab (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (absolute_box hr f h a b) (signed_box (by positivity) hcut f h a b)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (energy_nonneg f a) (energy_nonneg h b))
  exact le_add_of_nonneg_right (wave_pos ht (div_pos (scale_pos b) (scale_pos a))).le

theorem inverse_box (ht : 0 < t) (hr : ∀ i, ∑ j, |M i j| ≤ 2*t^6)
    (hs : ∀ j, ∑ i, |M i j| ≤ 2*t^6)
    (hcut : ∀ X Y : Finset (Fin n), |∑ i ∈ X, ∑ j ∈ Y, M i j| ≤ t^4*(X.card+Y.card))
    (f h : Fin n → ℤ) (a b : ℕ) :
    |∑ i ∈ part f a, ∑ j ∈ part h b, (f i:ℝ)*M i j*(h j:ℝ)| ≤
      16*t^5*(weight t a b*(energy f a+energy h b)) := by
  rcases le_total (scale b) (scale a) with hab|hab
  · exact inverse_half ht hr hcut f h a b hab
  have he (X Y : Finset (Fin n)) :
      |∑ j ∈ X, ∑ i ∈ Y, M i j| ≤ t^4*(X.card+Y.card) := by
    rw [sum_comm,add_comm]
    exact hcut Y X
  rw [weight_symm,add_comm (energy f a),sum_comm]
  apply le_trans _ (inverse_half (M := fun i j => M j i) ht hs he h f b a hab)
  exact le_of_eq (congrArg abs (sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring))

end Dyadic

theorem inverse_mixing (M : Fin n → Fin n → ℝ) {t : ℝ} (ht : 1 ≤ t)
    (hr : ∀ i, ∑ j, |M i j| ≤ 2*t^6) (hs : ∀ j, ∑ i, |M i j| ≤ 2*t^6)
    (hcut : ∀ X Y : Finset (Fin n), |∑ i ∈ X, ∑ j ∈ Y, M i j| ≤ t^4*(X.card+Y.card))
    (u : Fin n → ℝ) : sqMass (op M u) ≤ (5000*t^5)^2 * sqMass u := by
  apply Grid.norm_bound
  intro f hf h hh
  have ht' : 0 < t := by linarith
  have hcost := cost_ratio ht' f h ((energy_le f).trans ((Grid.mem_ball f).mp hf))
    ((energy_le h).trans ((Grid.mem_ball h).mp hh))
  simp only [op,mul_sum,← mul_assoc]
  rw [← by_blocks f h (fun i j => (f i:ℝ)*M i j*(h j:ℝ)) (fun i j hi => by simp [hi])
    (fun i j hj => by simp [hj])]
  apply le_trans (b := 16*t^5 *
      (∑ a ∈ levels f, ∑ b ∈ levels h, weight t a b * (energy f a + energy h b)))
  · simp only [mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro a _
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun b _ => inverse_box ht' hr hs hcut f h a b
  · linarith only [mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 16*t^5),
      show 0 ≤ t^5*n by positivity]

end AKSChecks.Arcs.Draw
end
