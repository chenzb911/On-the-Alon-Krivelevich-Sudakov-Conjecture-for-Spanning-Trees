import ArcHall

/- A selection with prescribed row demands and column capacities.
The final thinning step preserves unit entry capacities. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs
open Sampling
variable {n : ℕ} {A S : Edges n} {r b : Fin n → ℕ}

theorem row_capacity (cut : Cut A r b) (i : Fin n) : r i ≤ (row A i).card := by
  simpa [block,row] using cut {i} ∅

theorem rough (cut : Cut A r b) :
    ∃ S ⊆ A, (∀ i, r i ≤ (row S i).card) ∧ ∀ j, (col S j).card ≤ b j := by
  obtain ⟨f,hf,ht⟩ := assignment cut
  let S := A.filter fun e => (f e).isRight
  refine ⟨S,filter_subset _ _,?_,?_⟩
  · intro i
    let B := (row A i).filter fun e => ¬(f e).isRight
    have hB : B ⊆ A := (filter_subset _ _).trans (filter_subset _ _)
    have hi : B.card ≤ (room (slack A r) {i}).card := by
      rw [← card_map (s := room (slack A r) {i}) (Function.Embedding.inl (β := (Σ _ : Fin n, ℕ)))]
      apply card_le_card_of_injOn f _ (hf.mono (fun _ h => hB h))
      intro e he
      obtain ⟨ha,hne⟩ := mem_filter.mp he
      obtain ⟨ha,eq⟩ := mem_filter.mp ha
      rcases mem_disjSum.mp (ht e ha) with ⟨v,hv,h⟩ | ⟨v,_,h⟩
      · rw [← eq]
        exact mem_map.mpr ⟨v,hv,h⟩
      · simp [← h] at hne
    rw [room_card,sum_singleton,slack] at hi
    have he : (row S i).card + B.card = (row A i).card := by
      have h := filter_card_add_filter_neg_card_eq_card (s := row A i) (fun e => (f e).isRight)
      have hh : row S i = (row A i).filter (fun e => (f e).isRight) := by
        ext e
        simp only [S,row,mem_filter]
        tauto
      rw [hh]
      exact h
    have := row_capacity cut i
    omega
  · intro j
    have hs : col S j ⊆ A := (filter_subset _ _).trans (filter_subset _ _)
    have hi : (col S j).card ≤ (room b {j}).card := by
      rw [← card_map (s := room b {j}) (Function.Embedding.inr (α := (Σ _ : Fin n, ℕ)))]
      apply card_le_card_of_injOn f _ (hf.mono (fun _ h => hs h))
      intro e he
      obtain ⟨ha,eq⟩ := mem_filter.mp he
      obtain ⟨ha,hne⟩ := mem_filter.mp ha
      rcases mem_disjSum.mp (ht e ha) with ⟨v,_,h⟩ | ⟨v,hv,h⟩
      · simp [← h] at hne
      · rw [← eq]
        exact mem_map.mpr ⟨v,hv,h⟩
    simpa [room_card] using hi

theorem select (cut : Cut A r b) :
    ∃ S ⊆ A, (∀ i, (row S i).card = r i) ∧ ∀ j, (col S j).card ≤ b j := by
  obtain ⟨S,hs,hr,hb⟩ := rough cut
  choose g hg hc using fun i => exists_subset_card_eq (hr i)
  let B := univ.biUnion g
  have hB : B ⊆ S := by
    intro e he
    obtain ⟨i,_,h⟩ := mem_biUnion.mp he
    exact (mem_filter.mp (hg i h)).1
  refine ⟨B,hB.trans hs,?_,fun j => (card_le_card (filter_subset_filter _ hB)).trans (hb j)⟩
  intro i
  have eq : row B i = g i := by
    ext e
    constructor
    · intro he
      obtain ⟨ha,hi⟩ := mem_filter.mp he
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp ha
      have hji := (mem_filter.mp (hg j hj)).2.symm.trans hi
      exact hji ▸ hj
    · intro he
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,he⟩,(mem_filter.mp (hg i he)).2⟩
  exact eq ▸ hc i

theorem total_rows (A : Edges n) : ∑ i, (row A i).card = A.card := by
  simpa using row_sum A univ

theorem total_cols (A : Edges n) : ∑ j, (col A j).card = A.card := by
  simpa [col] using sum_fiberwise_of_maps_to (s := A) (t := univ) (g := Prod.snd)
    (fun _ _ => mem_univ _) (fun _ => (1:ℕ))

theorem balanced (cut : Cut A r b) (h : ∑ i, r i = ∑ j, b j) :
    ∃ S ⊆ A, (∀ i, (row S i).card = r i) ∧ ∀ j, (col S j).card = b j := by
  obtain ⟨S,hs,hr,hb⟩ := select cut
  have he : ∑ j, (col S j).card = ∑ j, b j := by
    rw [total_cols,← h,← total_rows S]
    exact sum_congr rfl (fun i _ => hr i)
  exact ⟨S,hs,hr,fun j => (sum_eq_sum_iff_of_le (fun i _ => hb i)).mp he j (mem_univ j)⟩

end AKSChecks.Arcs
end
