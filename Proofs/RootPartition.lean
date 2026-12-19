import EdgeFamilies

/- Extract the unique part whose vertex support contains the chosen
root. Summing over the remaining parts gives the moment of the
complement, including the case of an empty complement. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest
variable {n : ℕ} {E F A B : Edges n} {U : Finset (Edges n)} {x : Fin n}

theorem support_mono (h : A ⊆ F) : vertices A ⊆ vertices F :=
  union_subset_union (image_subset_image h) (image_subset_image h)

theorem support_join (U : Finset (Edges n)) :
    vertices (U.biUnion id) = U.biUnion vertices := by
  ext i
  simp only [vertices,mem_union,mem_image,mem_biUnion,id_eq]
  constructor
  · rintro (⟨e,⟨B,hb,he⟩,rfl⟩|⟨e,⟨B,hb,he⟩,rfl⟩)
    · exact ⟨B,hb,.inl ⟨e,he,rfl⟩⟩
    · exact ⟨B,hb,.inr ⟨e,he,rfl⟩⟩
  · rintro ⟨B,hb,⟨e,he,rfl⟩|⟨e,he,rfl⟩⟩
    · exact .inl ⟨e,⟨B,hb,he⟩,rfl⟩
    · exact .inr ⟨e,⟨B,hb,he⟩,rfl⟩

theorem root_erase (hu : U ∈ edgeFamilies F) (ha : A ∈ U) :
    U.erase A ∈ edgeFamilies (F \ A) ∧ Disjoint (vertices A) (vertices (F \ A)) := by
  obtain ⟨hj,hne,hd⟩ := mem_edgeFamilies.mp hu
  have he : (U.erase A).biUnion id = F \ A := by
    ext e
    rw [mem_sdiff,← hj,mem_biUnion,mem_biUnion]
    constructor
    · rintro ⟨B,hb,he⟩
      obtain ⟨hn,hb⟩ := mem_erase.mp hb
      exact ⟨⟨B,hb,he⟩,fun h => disjoint_left.mp (hd _ hb _ ha hn)
        (edge_support B e he).1 (edge_support A e h).1⟩
    · rintro ⟨⟨B,hb,he⟩,hna⟩
      exact ⟨B,mem_erase.mpr ⟨fun eq => hna (eq ▸ he),hb⟩,he⟩
  refine ⟨mem_edgeFamilies.mpr ⟨he,fun B hb => hne B (mem_erase.mp hb).2,
    fun B hb C hc => hd B (mem_erase.mp hb).2 C (mem_erase.mp hc).2⟩,?_⟩
  rw [← he,support_join,disjoint_biUnion_right]
  exact fun _ hb => hd _ ha _ (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm

theorem root_insert (ha : A ⊆ F) (hx : x ∈ vertices A)
    (hd : Disjoint (vertices A) (vertices (F \ A))) (hu : U ∈ edgeFamilies (F \ A)) :
    insert A U ∈ edgeFamilies F ∧ A ∉ U := by
  obtain ⟨hj,hne,hdis⟩ := mem_edgeFamilies.mp hu
  have hs (B : Edges n) (hb : B ∈ U) : Disjoint (vertices A) (vertices B) :=
    hd.mono_right (support_mono (family_subset hj hb))
  refine ⟨mem_edgeFamilies.mpr ⟨?_,?_,?_⟩,fun h => disjoint_left.mp (hs A h) hx hx⟩
  · rw [biUnion_insert,hj,id,union_sdiff_of_subset ha]
  · intro B hb
    rcases mem_insert.mp hb with rfl|hb0
    · by_contra hh
      rw [not_nonempty_iff_eq_empty.mp hh] at hx
      simp [vertices] at hx
    · exact hne B hb0
  · intro B hb C hc h
    rcases mem_insert.mp hb with rfl|hb0
    · exact hs _ ((mem_insert.mp hc).resolve_left h.symm)
    rcases mem_insert.mp hc with rfl|hc0
    · exact (hs _ hb0).symm
    exact hdis _ hb0 _ hc0 h

theorem root_block (hF : F ⊆ E) (ha : A ⊆ F) (hx : x ∈ vertices A)
    (hd : Disjoint (vertices A) (vertices (F \ A))) (K : Edges n → ℂ) :
    K A * partitionSum E K (F \ A) =
      ∑ U ∈ (edgeFamilies F).filter (A ∈ ·), ∏ B ∈ U, K B := by
  rw [edge_partition K (sdiff_subset.trans hF),mul_sum]
  refine sum_bij' (fun U _ => insert A U) (fun U _ => U.erase A) ?_ ?_ ?_ ?_ ?_
  · exact fun _ hu => mem_filter.mpr ⟨(root_insert ha hx hd hu).1,mem_insert_self _ _⟩
  · exact fun _ hu => (root_erase (mem_filter.mp hu).1 (mem_filter.mp hu).2).1
  · exact fun _ hu => erase_insert (root_insert ha hx hd hu).2
  · exact fun _ hu => insert_erase (mem_filter.mp hu).2
  · exact fun _ hu => (prod_insert (root_insert ha hx hd hu).2).symm

theorem root_partition_sum (hF : F ⊆ E) (hx : x ∈ vertices F) (K : Edges n → ℂ) :
    partitionSum E K F = ∑ A ∈ F.powerset.filter
      (fun A => x ∈ vertices A ∧ Disjoint (vertices A) (vertices (F \ A))),
        K A * partitionSum E K (F \ A) := by
  let s := F.powerset.filter (fun A => x ∈ vertices A ∧ Disjoint (vertices A) (vertices (F \ A)))
  rw [edge_partition K hF]
  calc
    _ = ∑ U ∈ edgeFamilies F, ∑ A ∈ s, if A ∈ U then (∏ B ∈ U, K B) else 0 := by
      apply sum_congr rfl
      intro U hu
      obtain ⟨hj,_,hd⟩ := mem_edgeFamilies.mp hu
      have hv := hx
      rw [← hj,support_join] at hv
      obtain ⟨A,ha,hax⟩ := mem_biUnion.mp hv
      have hm : A ∈ s := mem_filter.mpr ⟨mem_powerset.mpr (family_subset hj ha),hax,
        (root_erase hu ha).2⟩
      rw [sum_eq_single_of_mem A hm,if_pos ha]
      intro B hb hne
      exact if_neg fun h => disjoint_left.mp (hd B h A ha hne) (mem_filter.mp hb).2.1 hax
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro A ha
      obtain ⟨hsub,hx',hdis⟩ := mem_filter.mp ha
      rw [← sum_filter]
      exact (root_block hF (mem_powerset.mp hsub) hx' hdis K).symm

theorem root_cumulant_sum (E F : Edges n) (hF : F ⊆ E) (x : Fin n) (hx : x ∈ vertices F)
    (M : Edges n → ℂ) (hM : M ∅ = 1) :
    M F = ∑ A ∈ F.powerset.filter
      (fun A => x ∈ vertices A ∧ Disjoint (vertices A) (vertices (F \ A))),
        cumulant E M A * M (F \ A) := by
  rw [moment_identity E M hM F (mem_powerset.mpr hF),root_partition_sum hF hx]
  apply sum_congr rfl
  intro A _
  rw [moment_identity E M hM (F \ A) (mem_powerset.mpr (sdiff_subset.trans hF))]

end AKSChecks.Sampling.Forest
end
