import ColourClasses

/- Consolidate the disjoint row selections. The second column estimate
is the weighted one needed to apply Cauchy–Schwarz in each row. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs
open Sampling Paired Kernels
variable {n D : ℕ} {c : ℝ} {A J R : Edges n} {r : Fin n → ℕ}

namespace Correction

def budget (D c : ℝ) := 8*c^2*Real.sqrt D

def Bounded (A : Edges n) (E : ℝ) : Prop :=
  ∀ f, sqMass (op (mat A) f) ≤ E^2 * sqMass f

theorem nonneg_mat (A : Edges n) (i j : Fin n) : 0 ≤ mat A i j := by
  unfold mat
  split <;> norm_num

theorem weighted_bound {S : Edges n} (hc : 1 ≤ c)
    (hs : ∀ i, (row S i).card = r i)
    (hw : ∀ j, (∑ i, (r i : ℝ)*mat S i j) ≤ 16*c^2*D) :
    Bounded S (budget D c) := by
  intro f
  have hx (x : Fin n) : (op (mat S) f x)^2 ≤ ∑ y, (r x : ℝ)*mat S x y * (f y)^2 := by
    have hc' := sum_mul_sq_le_sq_mul_sq univ
      (fun y => Real.sqrt (mat S x y)) (fun y => Real.sqrt (mat S x y) * f y)
    simp only [← mul_assoc,← sq,mul_pow,Real.sq_sqrt (nonneg_mat S _ _),
      entry_row,hs] at hc'
    simp_rw [mul_assoc,← mul_sum]
    exact hc'
  apply (sum_le_sum (fun x _ => hx x)).trans
  rw [sum_comm]
  have hb : 16*c^2*D ≤ (budget D c)^2 := by
    unfold budget
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [show 16*c^2 = (4*c)^2 by ring]
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) 2
  rw [sqMass,mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right ((hw j).trans hb) (sq_nonneg _)

theorem selection (hn : 0 < n) (hd : 0 < D) (hc : 1 ≤ c) (ha : Colour A D c)
    (hr : ∀ i, (r i : ℝ) ≤ D/8) (h₂ : (∑ i, (r i : ℝ)^2) ≤ c^2*D*n) :
    ∃ S ⊆ A, (∀ i, (row S i).card = r i) ∧
      (∀ j, ((col S j).card:ℝ) ≤ budget D c) ∧ Bounded S (budget D c) := by
  have hu (k : ℕ) (i : Fin n) : (demand r k i : ℝ) ≤ D/8 :=
    (Nat.cast_le.mpr (demand_le r k i)).trans (hr i)
  choose T ht hrow hcol using fun k => colour_select hn hd hc ha (hu k)
  let S := (levels D).biUnion T
  have hs : S ⊆ A := by
    intro e he
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp he
    exact ht k hk
  have huniq {e : Fin n × Fin n} {k : ℕ} (he : e ∈ T k) : Nat.log 2 (r e.1) = k := by
    have hp := card_pos.mpr (show (row (T k) e.1).Nonempty from
      ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩)
    rw [hrow,demand] at hp
    split at hp
    · assumption
    · omega
  have hdeg (i : Fin n) : (row S i).card = r i := by
    have he : row S i = row (T (Nat.log 2 (r i))) i := by
      ext e
      simp only [row,mem_filter]
      constructor
      · rintro ⟨h,hi⟩
        obtain ⟨k,_,hk⟩ := mem_biUnion.mp h
        exact ⟨by rw [← hi,huniq hk]; exact hk,hi⟩
      · exact fun h => ⟨mem_biUnion.mpr ⟨_,level_mem hr i,h.1⟩,h.2⟩
    rw [he,hrow]
    simp [demand]
  have hmat (i j : Fin n) : mat S i j ≤ ∑ k ∈ levels D, mat (T k) i j := by
    by_cases h : (i,j) ∈ S
    · obtain ⟨k,hk,he⟩ := mem_biUnion.mp h
      apply le_trans _ (single_le_sum (f := fun k => mat (T k) i j)
        (fun k _ => nonneg_mat _ _ _) hk)
      simp [mat,h,he]
    · rw [show mat S i j = 0 by simp [mat,h]]
      exact sum_nonneg (fun _ _ => nonneg_mat _ _ _)
  refine ⟨S,hs,hdeg,?_,weighted_bound hc hdeg ?_⟩
  · intro j
    rw [← entry_col]
    apply (sum_le_sum (fun i _ => hmat i j)).trans
    rw [sum_comm]
    apply le_trans _ (sum_capacity hn hd hc hr h₂)
    apply sum_le_sum
    intro k _
    rw [entry_col]
    exact Nat.cast_le.mpr (hcol k j)
  · intro j
    apply (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      (hmat i j) (Nat.cast_nonneg (r i)))).trans
    simp_rw [mul_sum]
    rw [sum_comm]
    apply le_trans _ (weighted_capacity hn hd hc hr h₂)
    apply sum_le_sum
    intro k _
    have ht' : (∑ i, mat (T k) i j) ≤ capacity c (demand r k) := by
      rw [entry_col]
      exact Nat.cast_le.mpr (hcol k j)
    apply le_trans _ (mul_le_mul_of_nonneg_left ht' (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    by_cases he : (i,j) ∈ T k
    · have he' : Nat.log 2 (r i) = k := huniq he
      have hl : r i < 2^(k+1) := he' ▸ Nat.lt_pow_succ_log_self (by decide : 1<2) (r i)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl.le) (nonneg_mat _ _ _)
    · simp [mat,he]

end Correction

end AKSChecks.Arcs
end

