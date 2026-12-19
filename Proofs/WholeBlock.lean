import OrientBlock

/- In a partition with disjoint vertex supports an entire connected
component belongs to a single part. In particular a connected set has
cumulant equal to its moment. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest
open Polymer
variable {n : ℕ} {E F : Edges n} {D : Finset (Finset (Fin n))}
  {f : ↥D → Edges n} {x y : Fin n}

theorem edge_owner (hd : D ∈ families univ) (ha : f ∈ assignments E D) (hj : joined f = F)
    (i : ↥D) {e : Fin n × Fin n} (he : e ∈ F) (hx : e.1 ∈ i.val ∨ e.2 ∈ i.val) :
    e ∈ f i := by
  rw [← hj] at he
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp he
  by_cases hi : k = i
  · exact hi ▸ hk
  have hdis := (mem_fam.mp hd).2.2 _ k.property _ i.property (fun eq => hi (Subtype.ext eq))
  have hv := edge_support _ _ hk
  rw [(parts ha k).2] at hv
  exact (hx.elim (fun h => disjoint_left.mp hdis hv.1 h) (fun h => disjoint_left.mp hdis hv.2 h)).elim

theorem component_owner (hd : D ∈ families univ) (ha : f ∈ assignments E D) (hj : joined f = F)
    (i : ↥D) (h : connected F x y) : x ∈ i.val ↔ y ∈ i.val := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij
  | rel a b he =>
    have hv (h : a ∈ i.val ∨ b ∈ i.val) : a ∈ i.val ∧ b ∈ i.val := by
      rw [← (parts ha i).2]
      exact edge_support _ _ (edge_owner hd ha hj i he h)
    exact ⟨fun h => (hv (.inl h)).2,fun h => (hv (.inr h)).1⟩

theorem inside_part (hd : D ∈ families univ) (ha : f ∈ assignments E D) (hj : joined f = F)
    (i : ↥D) (hx : x ∈ i.val) : part F x ⊆ f i := by
  intro e he
  obtain ⟨he,hc⟩ := mem_filter.mp he
  exact edge_owner hd ha hj i he (.inl ((component_owner hd ha hj i hc).mp hx))

theorem full_cumulant (E : Edges n) (M : Edges n → ℂ) (hf : full F) :
    cumulant E M F = M F := by
  rw [cumulant,sub_eq_self,partitionSum]
  apply sum_eq_zero
  intro D hd
  apply sum_eq_zero
  intro f ha
  split
  · rename_i hj
    obtain ⟨e,he⟩ := hf.1
    have hx := (edge_support F e he).1
    rw [← hj] at he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    have hv := (edge_support _ _ hi).1
    rw [(parts ha i).2] at hv
    have hsub := inside_part hd ha hj i hv
    rw [part_eq hf hx] at hsub
    exact prod_eq_zero (mem_univ i) (dif_neg (not_lt.mpr (card_le_card hsub)))
  · rfl

theorem single (h : full F) : pieces F = {F} := by
  ext A
  rw [pieces,mem_image,mem_singleton]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact part_eq h hx
  · rintro rfl
    obtain ⟨x,hx⟩ := support_nonempty h.1
    exact ⟨x,hx,part_eq h hx⟩

end AKSChecks.Sampling.Forest
end
