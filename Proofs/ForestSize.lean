import ForestCodes

/- Grow a nonempty set one vertex at a time along a crossing edge.
Applied to the ambient tree, this gives sparsity on every vertex set.
Applied to a connected subset, it also gives the reverse inequality. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest
open Trees
variable {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
  {A B : Edges n} {S U : Finset (Fin n)} {x y : Fin n}

def inside (A : Edges n) (S : Finset (Fin n)) :=
  A.filter fun e => e.1 ∈ S ∧ e.2 ∈ S
def rim (A : Edges n) (S : Finset (Fin n)) :=
  A.filter fun e => e.1 ∈ S ∨ e.2 ∈ S
def Crosses (A : Edges n) (S : Finset (Fin n)) (x : Fin n) :=
  x ∉ S ∧ (incident (rim A S) x).Nonempty

theorem crossing (h : connected A x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ z, Crosses A S z := by
  by_contra he
  have sameSide {a b : Fin n} (hab : connected A a b) : a ∈ S ↔ b ∈ S := by
    induction hab with
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij
    | rel a b hab =>
      constructor
      · intro ha
        by_contra hb
        exact he ⟨b,hb,(a,b),mem_filter.mpr
          ⟨mem_filter.mpr ⟨hab,.inl ha⟩,.inr rfl⟩⟩
      · intro hb
        by_contra ha
        exact he ⟨a,ha,(a,b),mem_filter.mpr
          ⟨mem_filter.mpr ⟨hab,.inr hb⟩,.inl rfl⟩⟩
  exact hy ((sameSide h).mp hx)

theorem cross_vertex (h : Crosses A S x) : x ∈ vertices A := by
  obtain ⟨e,he⟩ := h.2
  obtain ⟨ha,hx⟩ := mem_filter.mp he
  have hv := edge_support A e (mem_filter.mp ha).1
  rcases hx with h|h
  · exact h ▸ hv.1
  · exact h ▸ hv.2

theorem increment (A : Edges n) (hx : x ∉ S) :
    (inside A S).card + (incident (rim A S) x).card ≤ (inside A (insert x S)).card := by
  have hd : Disjoint (inside A S) (incident (rim A S) x) := by
    apply disjoint_left.mpr
    intro e he hf
    have hs := (mem_filter.mp he).2
    rcases (mem_filter.mp hf).2 with h|h
    · exact hx (h ▸ hs.1)
    · exact hx (h ▸ hs.2)
  rw [← card_union_of_disjoint hd]
  apply card_le_card
  intro e he
  simp only [inside,incident,rim,mem_filter,mem_union,mem_insert] at he ⊢
  have h₁ : e.1 = x → e.1 ∉ S := fun h => h.symm ▸ hx
  have h₂ : e.2 = x → e.2 ∉ S := fun h => h.symm ▸ hx
  tauto

theorem growth_bound {S : Finset (Fin n)} (hs : S.Nonempty) (hsu : S ⊆ U)
    (h : ∀ x ∈ U, ∀ y ∈ U, connected A x y) (hA : vertices A ⊆ U) :
    (inside A S).card + U.card ≤ (inside A U).card + S.card := by
  by_cases he : S = U
  · rw [he]
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy,hy'⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsu,he⟩)
  obtain ⟨z,hz⟩ := crossing (h x (hsu hx) y hy) hx hy'
  have hsub := insert_subset (hA (cross_vertex hz)) hsu
  have hi := growth_bound (insert_nonempty z S) hsub h hA
  rw [card_insert_of_not_mem hz.1] at hi
  have hj := increment A hz.1
  have hp := card_pos.mpr hz.2
  omega
termination_by U.card - S.card
decreasing_by
  have := card_le_card hsub
  rw [card_insert_of_not_mem hz.1] at this ⊢
  omega

theorem from_adj (h : T.Adj x y) : connected (edges T) x y := by
  have hm : s(x,y) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (T.mem_edgeSet.mpr h)
  have he := edge (F := edges T) (mem_image_of_mem (fun e => e.out) hm)
  rcases Sym2.eq_iff.mp (representative s(x,y)) with h'|h'
  · rwa [h'.1,h'.2] at he
  · rw [h'.1,h'.2] at he
    exact rev he

theorem from_walk (w : T.Walk x y) : connected (edges T) x y := by
  induction w with
  | nil => exact .refl _
  | cons h _ ih => exact via (from_adj h) ih

theorem sparse (tree : T.IsTree) (ha : A ⊆ edges T) (hs : S.Nonempty) :
    (inside A S).card + 1 ≤ S.card := by
  have hc (x : Fin n) (_ : x ∈ univ) (y : Fin n) (_ : y ∈ univ) :
      connected (edges T) x y := from_walk (tree.isConnected.preconnected x y).some
  have hi := growth_bound hs (subset_univ S) hc (subset_univ _)
  rw [card_univ,Fintype.card_fin] at hi
  have hj := card_le_card (filter_subset (fun e => e.1 ∈ univ ∧ e.2 ∈ univ) (edges T))
  change (inside (edges T) univ).card ≤ _ at hj
  have hk : (inside A S).card ≤ (inside (edges T) S).card :=
    card_le_card (filter_subset_filter _ ha)
  obtain ⟨x,_⟩ := hs
  have hn := x.isLt
  rw [edges_count T tree] at hj
  omega

theorem inside_self (A : Edges n) : inside A (vertices A) = A :=
  filter_eq_self.mpr fun _ he => edge_support _ _ he

theorem full_size (tree : T.IsTree) (ha : A ⊆ edges T) (hf : full A) :
    (vertices A).card = A.card + 1 := by
  have hn := support_nonempty hf.1
  have hh := sparse tree ha hn
  obtain ⟨x,hx⟩ := hn
  have hi := growth_bound (singleton_nonempty x) (singleton_subset_iff.mpr hx) hf.2 (Subset.rfl)
  rw [inside_self] at hh hi
  rw [card_singleton] at hi
  omega

theorem forest_size (tree : T.IsTree) (ha : A ⊆ edges T) :
    (vertices A).card = A.card + (pieces A).card := by
  rw [← total_size, (system _).sizes A (mem_powerset.mpr ha)]
  change _ = ∑ a ∈ pieces A, a.card + (pieces A).card
  rw [← sum_const_nat (s := pieces A) (m := 1) (f := fun _ => 1) (by simp) |>.trans (Nat.mul_one _)]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a h
  obtain ⟨hs,hf⟩ := mem_filter.mp (within ha h)
  exact full_size tree (mem_powerset.mp hs) hf

end AKSChecks.Sampling.Forest
end
