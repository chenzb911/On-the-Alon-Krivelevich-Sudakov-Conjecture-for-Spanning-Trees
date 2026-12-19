import DyadicBlocks

/- A fourth-root cut parameter gives a summable weight on the ratio
of the two dyadic scales. The same weight works in either orientation. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw.Dyadic

def quarter (x : ℝ) := Real.sqrt (Real.sqrt x)

theorem quarter_pos {x : ℝ} (hx : 0 < x) : 0 < quarter x := by unfold quarter; positivity

theorem quarter_four {x : ℝ} (hx : 0 ≤ x) : (quarter x)^4 = x := by
  unfold quarter
  rw [show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt hx]

theorem quarter_le_one {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : quarter x ≤ 1 := by
  apply (pow_le_pow_iff_left₀ (by unfold quarter; positivity) zero_le_one
    (show 4 ≠ 0 by norm_num)).mp
  rw [quarter_four hx,one_pow]
  exact hu

theorem quarter_step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : 2*x ≤ y) :
    9*quarter x ≤ 8*quarter y := by
  have hx' := quarter_pos hx
  have hy' := quarter_pos hy
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 4 ≠ 0 by norm_num)).mp
  rw [mul_pow,mul_pow,quarter_four hx.le,quarter_four hy.le]
  linarith

def wave (t z : ℝ) := if z ≤ t then quarter (z/t) else t/z

theorem wave_pos {t z : ℝ} (ht : 0 < t) (hz : 0 < z) : 0 < wave t z := by
  unfold wave
  split
  · exact quarter_pos (by positivity)
  · positivity

theorem separated (S : Finset ℕ) (f : ℕ → ℝ)
    (hb : ∀ k ∈ S, f k ≤ 1)
    (hs : ∀ j ∈ S, ∀ k ∈ S, j < k → 9*f j ≤ 8*f k ∨ 9*f k ≤ 8*f j) :
    ∑ k ∈ S, f k ≤ 9 := by
  suffices ∀ R : ℝ, 0 ≤ R → (∀ k ∈ S, f k ≤ R) → (∑ k ∈ S, f k) ≤ 9*R by
    simpa using this 1 zero_le_one hb
  clear hb
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro R hr hu
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h,sum_empty]; positivity
    obtain ⟨m,hm,hmax⟩ := exists_max_image S f h
    have hsub := erase_ssubset hm
    rw [← add_sum_erase S f hm]
    have hle := ih _ hsub (fun j hj k hk => hs j (hsub.1 hj) k (hsub.1 hk)) (8*R/9)
      (by positivity) (fun j hj => by
        obtain ⟨hne,hh⟩ := mem_erase.mp hj
        have hcomp : 9*f j ≤ 8*f m ∨ 9*f m ≤ 8*f j := by
          rcases lt_or_gt_of_ne hne with h|h
          · exact hs j hh m hm h
          · exact (hs m hm j hh h).symm
        rcases hcomp with h|h <;> linarith [hmax j hh,hu m hm])
    linarith [hu m hm]

theorem wave_sum {t : ℝ} (ht : 0 < t) (S : Finset ℕ) (z : ℕ → ℝ)
    (hp : ∀ k, 0 < z k)
    (hs : ∀ j k, j < k → 2*z j ≤ z k ∨ 2*z k ≤ z j) :
    ∑ k ∈ S, wave t (z k) ≤ 18 := by
  rw [← sum_filter_add_sum_filter_not S (fun k => z k ≤ t)]
  have hb (k : ℕ) : wave t (z k) ≤ 1 := by
    unfold wave
    split
    next h => exact quarter_le_one (div_nonneg (hp k).le ht.le) ((div_le_one ht).mpr h)
    next h => exact (div_le_one (hp k)).mpr (le_of_not_ge h)
  have ha (j k : ℕ) (hj : z j ≤ t) (hk : z k ≤ t) (h : 2*z j ≤ z k) :
      9*wave t (z j) ≤ 8*wave t (z k) := by
    rw [wave,wave,if_pos hj,if_pos hk]
    apply quarter_step (div_pos (hp _) ht) (div_pos (hp _) ht)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h ht.le
  have hd (j k : ℕ) (hj : ¬z j ≤ t) (hk : ¬z k ≤ t) (h : 2*z j ≤ z k) :
      9*wave t (z k) ≤ 8*wave t (z j) := by
    rw [wave,wave,if_neg hk,if_neg hj,← mul_div_assoc,← mul_div_assoc,
      div_le_div_iff₀ (hp k) (hp j)]
    nlinarith only [mul_lt_mul_of_pos_left (hp j) ht,mul_le_mul_of_nonneg_left h ht.le]
  rw [show (18:ℝ) = 9+9 by norm_num]
  apply add_le_add <;> apply separated _ _ (fun k _ => hb k)
  · intro j hj k hk h
    exact (hs j k h).imp (ha j k (mem_filter.mp hj).2 (mem_filter.mp hk).2)
      (ha k j (mem_filter.mp hk).2 (mem_filter.mp hj).2)
  · intro j hj k hk h
    exact (hs j k h).symm.imp (hd k j (mem_filter.mp hk).2 (mem_filter.mp hj).2)
      (hd j k (mem_filter.mp hj).2 (mem_filter.mp hk).2)

def weight (t : ℝ) (a b : ℕ) := wave t (scale a / scale b) + wave t (scale b / scale a)

theorem weight_symm (t : ℝ) (a b : ℕ) : weight t a b = weight t b a := add_comm _ _

theorem weight_sum {t : ℝ} (ht : 0 < t) (S : Finset ℕ) (a : ℕ) :
    ∑ b ∈ S, weight t a b ≤ 36 := by
  simp only [weight,sum_add_distrib]
  rw [show (36:ℝ) = 18+18 by norm_num]
  have ha := scale_pos a
  apply add_le_add
  · apply wave_sum ht _ _ (fun k => div_pos ha (scale_pos k))
    intro j k hj
    right
    rw [← mul_div_assoc,div_le_div_iff₀ (scale_pos k) (scale_pos j)]
    nlinarith only [mul_le_mul_of_nonneg_left (scale_step hj) ha.le]
  · apply wave_sum ht _ _ (fun k => div_pos (scale_pos k) ha)
    intro j k hj
    left
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (scale_step hj) ha.le

end AKSChecks.Arcs.Draw.Dyadic
end
