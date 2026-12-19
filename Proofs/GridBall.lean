import Kernels
import Mathlib.Analysis.SpecialFunctions.Exp

/- Integer vectors in the Euclidean ball of radius 2 sqrt n. Its box
description makes the discrete Gaussian estimate a finite product. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Grid
open Paired

def interval (n : ℕ) : Finset ℤ :=
  ((range (2*n+1)).image fun k : ℕ => (k:ℤ)) ∪ ((range (2*n+1)).image fun k : ℕ => -(k:ℤ))

def ball (n : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset (fun _ : Fin n => interval n)).filter fun f =>
    sqMass (fun i => (f i:ℝ)) ≤ 4*n

theorem interval_mem {n : ℕ} {j : ℤ} (h : (j:ℝ)^2 ≤ 4*n) : j ∈ interval n := by
  have hh : j^2 ≤ (4:ℤ)*n := by exact_mod_cast h
  have h1 : (n:ℤ) ≤ (n:ℤ)^2 := by
    exact_mod_cast (show n ≤ n^2 by simpa [sq] using Nat.le_mul_self n)
  have h2 : -(2*(n:ℤ)) ≤ j ∧ j ≤ 2*(n:ℤ) := by
    constructor <;> by_contra! he <;> nlinarith
  by_cases hj : 0 ≤ j
  · exact mem_union.mpr (.inl (mem_image.mpr ⟨j.toNat,mem_range.mpr (by omega),
      Int.toNat_of_nonneg hj⟩))
  · exact mem_union.mpr (.inr (mem_image.mpr ⟨(-j).toNat,mem_range.mpr (by omega),
      by omega⟩))

theorem mem_ball {n : ℕ} (f : Fin n → ℤ) :
    f ∈ ball n ↔ sqMass (fun i => (f i:ℝ)) ≤ 4*n := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  intro h
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => interval_mem ?_),h⟩
  exact (single_le_sum (f := fun j => (f j:ℝ)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans h

theorem exp_series (a : ℕ) : ∑ j ∈ range a, Real.exp (-((j:ℝ)^2)) ≤ 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ']
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),
      neg_zero,Real.exp_zero]
    have hh : ∑ j ∈ range a, Real.exp (-(((j:ℝ)+1)^2)) ≤
        ∑ j ∈ range a, Real.exp (-((j:ℝ)^2)) * (1/2) := by
      apply sum_le_sum
      intro j _
      have he : Real.exp (-1) ≤ 1/2 := by
        rw [Real.exp_neg,← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
      apply le_trans _ (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [← sum_mul] at hh
    linarith

theorem interval_sum (n : ℕ) : ∑ j ∈ interval n, Real.exp (-((j:ℝ)^2)) ≤ 4 := by
  unfold interval
  apply le_trans (le_add_of_nonneg_right (sum_nonneg (s :=
    ((range (2*n+1)).image fun k : ℕ => (k:ℤ)) ∩ ((range (2*n+1)).image fun k : ℕ => -(k:ℤ)))
    (f := fun j : ℤ => Real.exp (-((j:ℝ)^2))) (fun j _ => (Real.exp_pos _).le)))
  rw [sum_union_inter,sum_image (fun _ _ _ _ e => Int.ofNat_inj.mp e),
    sum_image (fun _ _ _ _ e => Int.ofNat_inj.mp (neg_inj.mp e))]
  simp only [Int.cast_natCast,Int.cast_neg,neg_sq]
  linarith [exp_series (2*n+1)]

theorem card_bound (n : ℕ) : ((ball n).card:ℝ) ≤ Real.exp (10*n) := by
  let g := fun j : ℤ => Real.exp (-((j:ℝ)^2))
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-(4*(n:ℝ))))
  calc
    _ = ∑ _ ∈ ball n, Real.exp (-(4*(n:ℝ))) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ f ∈ ball n, ∏ i, g (f i) := by
      apply sum_le_sum
      intro f hf
      unfold g
      rw [← Real.exp_sum,sum_neg_distrib,Real.exp_le_exp,neg_le_neg_iff]
      exact (mem_ball _).mp hf
    _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin n => interval n), ∏ i, g (f i) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => prod_nonneg fun _ _ => (Real.exp_pos _).le)
    _ = (∑ j ∈ interval n, g j)^n := by
      rw [sum_prod_piFinset _ (fun _ : Fin n => g),prod_const,card_univ,Fintype.card_fin]
    _ ≤ (Real.exp 6)^n := pow_le_pow_left₀
      (sum_nonneg fun _ _ => (Real.exp_pos _).le)
      ((interval_sum n).trans (by linarith [Real.add_one_le_exp 6])) _
    _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add]; ring_nf

end AKSChecks.Arcs.Grid
end
