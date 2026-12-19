import SupportPairs

/- A cut estimate with an affine error term passes from connected
supports to arbitrary supports, including those with overlap. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Support
open Halving
variable {n : ℕ} (G : SimpleGraph (Fin n)) (M : Fin n → Fin n → ℝ)
variable (hz : ∀ i j, ¬G.Adj i j → M i j = 0)

include hz in
theorem split_sum (X Y T : Finset (Fin n))
    (h : ∀ i ∈ T, ∀ j ∈ (X ∪ Y) \ T, ¬G.Adj i j) :
    (∑ i ∈ X, ∑ j ∈ Y, M i j) =
    (∑ i ∈ X ∩ T, ∑ j ∈ Y ∩ T, M i j) + ∑ i ∈ X \ T, ∑ j ∈ Y \ T, M i j := by
  rw [← sum_inter_add_sum_diff X T]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [← sum_inter_add_sum_diff Y T]
    refine add_eq_left.mpr (sum_eq_zero fun j hj => hz i j (h i (mem_inter.mp hi).2 j ?_))
    exact mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2⟩
  · apply sum_congr rfl
    intro i hi
    rw [← sum_inter_add_sum_diff Y T]
    refine add_eq_right.mpr (sum_eq_zero fun j hj => hz i j fun hij =>
      h j (mem_inter.mp hj).2 i ?_ hij.symm)
    exact mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩

def linear (a b c x y : ℝ) := a*x*y + b*x + c*y

theorem add_linear {a b c : ℝ} (ha : 0 ≤ a) (X Y T : Finset (Fin n)) :
    linear a b c (X ∩ T).card (Y ∩ T).card + linear a b c (X \ T).card (Y \ T).card ≤
      linear a b c X.card Y.card := by
  have hx : ((X ∩ T).card:ℝ) + (X \ T).card = X.card := by
    exact_mod_cast card_inter_add_card_sdiff X T
  have hy : ((Y ∩ T).card:ℝ) + (Y \ T).card = Y.card := by
    exact_mod_cast card_inter_add_card_sdiff Y T
  rw [← hx,← hy]
  unfold linear
  linarith only [show 0 ≤ a*((X ∩ T).card:ℝ)*(Y \ T).card by positivity,
    show 0 ≤ a*((X \ T).card:ℝ)*(Y ∩ T).card by positivity]

include hz in
theorem transfer {a b c : ℝ} (ha : 0 ≤ a)
    (h : ∀ z ∈ pairs G, (∑ i ∈ z.1, ∑ j ∈ z.2, M i j) ≤ linear a b c z.1.card z.2.card)
    (X Y : Finset (Fin n)) :
    (∑ i ∈ X, ∑ j ∈ Y, M i j) ≤ linear a b c X.card Y.card := by
  suffices ∀ S : Finset (Fin n), ∀ A B, A ∪ B = S →
      (∑ i ∈ A, ∑ j ∈ B, M i j) ≤ linear a b c A.card B.card from this _ X Y rfl
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro A B hS
    subst S
    rcases (A ∪ B).eq_empty_or_nonempty with he|he
    · obtain ⟨rfl,rfl⟩ := union_eq_empty.mp he
      simp [linear]
    by_cases hc : Joined G (A ∪ B)
    · exact h (A,B) (mem_filter.mpr ⟨mem_univ _,he,hc⟩)
    unfold Joined at hc
    push_neg at hc
    obtain ⟨T,ht,hp,hn,hno⟩ := hc
    have h₁ : A ∩ T ∪ B ∩ T = T := by rw [← union_inter_distrib_right,inter_eq_right.mpr ht]
    have h₂ : (A \ T) ∪ (B \ T) = (A ∪ B) \ T := by ext; simp; tauto
    have hlt : (A ∪ B) \ T ⊂ A ∪ B := by
      refine ⟨sdiff_subset,fun hbad => ?_⟩
      obtain ⟨i,hi⟩ := hp
      exact (mem_sdiff.mp (hbad (ht hi))).2 hi
    rw [split_sum G M hz A B T hno]
    exact (add_le_add (ih T (Finset.ssubset_iff_subset_ne.mpr ⟨ht,hn⟩) _ _ h₁)
      (ih _ hlt _ _ h₂)).trans (add_linear ha A B T)

end AKSChecks.Arcs.Support
end
