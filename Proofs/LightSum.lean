import DyadicBlocks

/- The light-pair variance only requires a decomposition of one vector.
The reciprocal truncation of the other has a geometric square sum. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw
open Paired Rings Dyadic
variable {n : ℕ} {D q : ℝ}

namespace Light

def layer (f : Fin n → ℤ) (k : ℕ) (i : Fin n) : ℝ :=
  if height f i = k then (f i:ℝ)^2 else 0

def clipped (D : ℝ) (h : Fin n → ℤ) (k : ℕ) (j : Fin n) : ℝ :=
  if scale k * |(h j:ℝ)| ≤ Real.sqrt D then (h j:ℝ)^2 else 0

theorem layer_nonneg (f : Fin n → ℤ) (k : ℕ) (i : Fin n) : 0 ≤ layer f k i := by
  unfold layer
  split <;> positivity

theorem layer_square (f : Fin n → ℤ) (k : ℕ) :
    sqMass (layer f k) ≤ 4*(scale k)^2 * (∑ i, layer f k i) := by
  rw [sqMass,mul_sum]
  apply sum_le_sum
  intro i _
  have h : layer f k i ≤ 4*(scale k)^2 := by
    by_cases e : height f i = k
    · rw [layer,if_pos e,← e]
      have hl := pow_le_pow_left₀ (abs_nonneg _) (upper f i) 2
      rw [sq_abs] at hl
      linarith
    rw [layer,if_neg e]
    positivity
  rw [sq]
  exact mul_le_mul_of_nonneg_right h (layer_nonneg _ _ _)

theorem layer_total (f : Fin n → ℤ) :
    (∑ k ∈ levels f, ∑ i, layer f k i) = ∑ i, (f i:ℝ)^2 := by
  rw [sum_comm]
  simp [layer,mem_levels]

theorem clipped_sum (h : Fin n → ℤ) (D : ℝ) (k : ℕ) :
    (∑ j, clipped D h k j) ≤ ∑ j, (h j:ℝ)^2 := by
  apply sum_le_sum
  intro j _
  unfold clipped
  split
  · exact le_rfl
  · positivity

theorem clip_coordinate (hd : 0 ≤ D) (h : Fin n → ℤ) (S : Finset ℕ) (j : Fin n) :
    (∑ k ∈ S, (scale k)^2 * (clipped D h k j)^2) ≤ 2*D*(h j:ℝ)^2 := by
  let R := D*(h j:ℝ)^2
  have hR : 0 ≤ R := by unfold R; positivity
  let A := S.filter (fun k => scale k * |(h j:ℝ)| ≤ Real.sqrt D)
  have hf (k : ℕ) : (scale k)^2 * (clipped D h k j)^2 =
      if scale k * |(h j:ℝ)| ≤ Real.sqrt D then (scale k)^2 * ((h j:ℝ)^2)^2 else 0 := by
    unfold clipped; split <;> simp
  simp_rw [hf]
  rw [← sum_filter,mul_assoc]
  apply geometric hR (by norm_num : (1:ℝ) < 2) A
  · intro k hk
    have he := pow_le_pow_left₀ (mul_nonneg (scale_pos k).le (abs_nonneg _))
      (mem_filter.mp hk).2 2
    rw [mul_pow,sq_abs,Real.sq_sqrt hd] at he
    unfold R
    nlinarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (h j:ℝ))]
  · intro i _ k _ hik
    have he := pow_le_pow_left₀ (by have := scale_pos i; positivity) (scale_step hik) 2
    nlinarith only [mul_le_mul_of_nonneg_right he (sq_nonneg ((h j:ℝ)^2)),
      mul_nonneg (sq_nonneg (scale i)) (sq_nonneg ((h j:ℝ)^2))]

theorem clipped_total (hd : 0 ≤ D) (h : Fin n → ℤ) (S : Finset ℕ) :
    (∑ k ∈ S, (scale k)^2 * sqMass (clipped D h k)) ≤ 2*D*(∑ j, (h j:ℝ)^2) := by
  simp only [sqMass,mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun j _ => clip_coordinate hd h S j

theorem dominates (D : ℝ) (f h : Fin n → ℤ) (i j : Fin n) :
    (light D f h i j)^2 ≤ ∑ k ∈ levels f, layer f k i * clipped D h k j := by
  rw [sum_eq_single_of_mem (height f i) (mem_levels f i)]
  · rw [layer,if_pos rfl]
    by_cases hz : f i = 0
    · simp [light,hz]
    unfold light
    split
    next he =>
      rw [abs_mul] at he
      have hs := (mul_le_mul_of_nonneg_right (lower f i hz) (abs_nonneg (h j:ℝ))).trans he
      rw [clipped,if_pos hs,mul_pow]
    · rw [show (0:ℝ)^2 = 0 by norm_num]; unfold clipped; split <;> positivity
  · intro k _ hk
    simp [layer,Ne.symm hk]

end Light

theorem light_sum {F : SimpleGraph (Fin n)} [DecidableRel F.Adj] (a : Prepared F q D)
    (hd : 1 ≤ D) (f h : Fin n → ℤ) (hf : (∑ i, (f i:ℝ)^2) ≤ 4*n)
    (hh : (∑ j, (h j:ℝ)^2) ≤ 4*n) :
    (∑ i, ∑ j, D/q * F.adjMatrix ℝ i j * (light D f h i j)^2) ≤ 100*D*n := by
  have hd' := a.dpos
  have hs := sum_le_sum (s := levels f) (fun k _ =>
    Light.rectangle a (Light.layer_nonneg f k) (Light.layer_square f k)
      ((Light.clipped_sum h D k).trans hh))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,Light.layer_total] at hs
  have hl := Light.clipped_total hd'.le h (levels f)
  apply le_trans _ (hs.trans _)
  · rw [sum_comm (s := levels f)]
    apply sum_le_sum
    intro i _
    rw [sum_comm (s := levels f)]
    apply sum_le_sum
    intro j _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (Light.dominates D f h i j) (Light.mean_nonneg a i j)
  · nlinarith only [mul_le_mul_of_nonneg_left hf hd'.le,mul_le_mul_of_nonneg_left hh hd'.le,
      hl,hf,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n : (0:ℝ) ≤ n),Nat.cast_nonneg (α := ℝ) n]

end AKSChecks.Arcs.Draw
end
