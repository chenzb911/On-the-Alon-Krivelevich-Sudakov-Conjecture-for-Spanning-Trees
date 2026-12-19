import ArcSelection

/- Two uses of the selection lemma: the deficient rows of one
correction class, and the final constant-degree factor. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs
open Sampling
variable {n : ℕ} {A : Edges n} {r b : Fin n → ℕ} {a : ℕ} {D ξ : ℝ}

theorem block_sum (A : Edges n) (X Y : Finset (Fin n)) :
    ∑ i ∈ X, (block A {i} Y).card = (block A X Y).card := by
  have hf := sum_fiberwise_of_maps_to (s := block A X Y) (t := X) (g := Prod.fst)
    (fun _ h => (mem_filter.mp h).2.1) (fun _ => (1:ℕ))
  simp only [sum_const_nat,mul_one] at hf
  apply Eq.trans _ hf
  apply sum_congr rfl
  intro i hi
  congr 1
  ext e
  simp only [block,mem_filter,mem_singleton]
  have him : e.1 = i → e.1 ∈ X := fun h => h.symm ▸ hi
  tauto

def deficient (A : Edges n) (r : Fin n → ℕ) (Y : Finset (Fin n)) :=
  univ.filter fun i => (block A {i} Yᶜ).card < r i

theorem correct_rows (h : ∀ Y, ∑ i ∈ deficient A r Y, r i ≤ ∑ j ∈ Y, b j) :
    ∃ S ⊆ A, (∀ i, (row S i).card = r i) ∧ ∀ j, (col S j).card ≤ b j := by
  apply select
  intro X Y
  rw [← block_sum]
  apply le_trans _ (Nat.add_le_add_left (h Y) _)
  have he : ∑ i ∈ X, (if i ∈ deficient A r Y then r i else 0) ≤ ∑ i ∈ deficient A r Y, r i := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset (fun _ hi => (mem_filter.mp hi).2)
  apply le_trans _ (Nat.add_le_add_left he _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split
  · omega
  · rename_i hn
    simpa [deficient] using hn

theorem col_block (A : Edges n) (X Y : Finset (Fin n)) :
    (block A X Y).card + (block A Xᶜ Y).card = ∑ j ∈ Y, (col A j).card := by
  let s := A.filter fun e => e.2 ∈ Y
  have hf := sum_fiberwise_of_maps_to (s := s) (t := Y) (g := Prod.snd)
    (fun _ h => (mem_filter.mp h).2) (fun _ => (1:ℕ))
  simp only [sum_const_nat,mul_one] at hf
  apply Eq.trans _ (Eq.trans hf.symm _)
  · simpa only [block,s,filter_filter,mem_compl,and_comm] using
      filter_card_add_filter_neg_card_eq_card (s := s) (fun e => e.1 ∈ X)
  · apply sum_congr rfl
    intro i hi
    congr 1
    ext e
    simp only [s,col,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hi⟩,h.2⟩⟩

theorem numeric_cut {x y w N p : ℝ} (hD : 0 < D) (hξ : 0 ≤ ξ) (hsmall : ξ ≤ 1/4)
    (hy : 0 ≤ y) (hlt : y < x) (hn : x+y ≤ N) (ha : p ≤ (1-3*ξ)*D)
    (h : (1-ξ)*D*x ≤ w + D*(x*y/N + ξ*Real.sqrt (x*y))) :
    p * (x-y) ≤ w := by
  have hx : 0 < x := hy.trans_lt hlt
  have hxy : 0 < x+y := by positivity
  have hr : Real.sqrt (x*y) ≤ x :=
    (Real.sqrt_le_iff).mpr ⟨hx.le,by nlinarith⟩
  have he := h.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (add_le_add
      (div_le_div_of_nonneg_left (by positivity : 0 ≤ x*y) hxy hn)
      (mul_le_mul_of_nonneg_left hr hξ)) hD.le) w)
  apply (mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ x-y)).trans
  apply le_of_mul_le_mul_right _ hxy
  have hs : 0 ≤ D*((y - 2*ξ*(x+y))^2 + (ξ*(1-4*ξ))*(x+y)^2) := by
    have hp : 0 ≤ 1-4*ξ := by linarith
    positivity
  have hb := mul_le_mul_of_nonneg_right he hxy.le
  rw [add_mul,mul_assoc D,add_mul,div_mul_cancel₀ _ hxy.ne'] at hb
  linarith only [hb,hs]

end AKSChecks.Arcs
end
