import LightRectangles

/- Integer vectors are partitioned by the logarithm to base two
of the absolute coordinate. Zero coordinates have no effect on the sums. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw
open Paired Rings
variable {n : ℕ}

def light (D : ℝ) (f h : Fin n → ℤ) (i j : Fin n) :=
  if |(f i:ℝ)*(h j:ℝ)| ≤ Real.sqrt D then (f i:ℝ)*(h j:ℝ) else 0

def Cut (M : Fin n → Fin n → ℝ) (D C : ℝ) : Prop :=
  ∀ (X Y : Finset (Fin n)) (r : ℝ), 1 ≤ r → r^3 ≤ D →
    (∑ i ∈ X, ∑ j ∈ Y, M i j) ≤
      C * (D*X.card*Y.card/n + X.card + Y.card + D/r^2*X.card + r*Y.card)

namespace Dyadic

def height (f : Fin n → ℤ) (i : Fin n) := Nat.log 2 (f i).natAbs
def levels (f : Fin n → ℤ) := univ.image (height f)
def scale (k : ℕ) := (2:ℝ)^k

theorem scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity

theorem scale_step {j k : ℕ} (h : j < k) : 2*scale j ≤ scale k := by
  unfold scale
  rw [mul_comm,← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) h

theorem lower (f : Fin n → ℤ) (i : Fin n) (h : f i ≠ 0) :
    scale (height f i) ≤ |(f i:ℝ)| := by
  have he : ((f i).natAbs:ℝ) = |(f i:ℝ)| := by rw [Int.cast_natAbs,Int.cast_abs]
  rw [← he,scale,height]
  exact_mod_cast Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.mpr h)

theorem upper (f : Fin n → ℤ) (i : Fin n) : |(f i:ℝ)| ≤ 2*scale (height f i) := by
  have he : ((f i).natAbs:ℝ) = |(f i:ℝ)| := by rw [Int.cast_natAbs,Int.cast_abs]
  rw [← he,scale,height,mul_comm,← pow_succ]
  exact_mod_cast (Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (f i).natAbs).le

theorem mem_levels (f : Fin n → ℤ) (i : Fin n) : height f i ∈ levels f :=
  mem_image_of_mem _ (mem_univ _)

theorem geometric {R c : ℝ} (hR : 0 ≤ R) (hc : 1 < c)
    (S : Finset ℕ) (f : ℕ → ℝ) (hb : ∀ k ∈ S, f k ≤ R)
    (hs : ∀ j ∈ S, ∀ k ∈ S, j < k → c*f j ≤ (c-1)*f k) :
    ∑ k ∈ S, f k ≤ c*R := by
  induction S using Finset.strongInductionOn generalizing R with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h,sum_empty]; exact mul_nonneg (by linarith) hR
    let m := S.max' h
    have hm : m ∈ S := S.max'_mem h
    have hc' : 0 < c := by linarith
    have hsub := erase_ssubset hm
    rw [← add_sum_erase S f hm]
    have hle := ih _ hsub (R := (c-1)*R/c) (div_nonneg (mul_nonneg (by linarith) hR) hc'.le)
      (fun j hj => by
        obtain ⟨hne,hh⟩ := mem_erase.mp hj
        have hjm : j < m := lt_of_le_of_ne (le_max' S j hh) hne
        rw [le_div_iff₀ hc',mul_comm]
        exact (hs j hh m hm hjm).trans (mul_le_mul_of_nonneg_left (hb _ hm) (by linarith)))
      (fun j hj k hk => hs j (hsub.1 hj) k (hsub.1 hk))
    rw [mul_div_cancel₀ _ hc'.ne'] at hle
    linarith [hb _ hm]

end Dyadic
end AKSChecks.Arcs.Draw
end
