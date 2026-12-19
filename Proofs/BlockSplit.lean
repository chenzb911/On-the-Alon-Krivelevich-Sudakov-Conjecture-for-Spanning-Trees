import BlockSets

/- The root part of a partition can be parameterized by all choices
of additional components accompanying the specified root component. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest.Blocks
variable {n : ℕ} {D S U : Finset (Edges n)} {A R : Edges n}

def sides (F : Edges n) (x : Fin n) := F.powerset.filter fun A =>
  x ∈ vertices A ∧ Disjoint (vertices A) (vertices (F \ A))

theorem split_data (h : Good (insert R S)) (hr : R ∉ S) (hu : U ⊆ S) :
    flat (insert R U) ∪ flat (S \ U) = flat (insert R S) ∧
    Disjoint (vertices (flat (insert R U))) (vertices (flat (S \ U))) ∧
    flat (insert R S) \ flat (insert R U) = flat (S \ U) := by
  have hsub : insert R U ⊆ insert R S := insert_subset_insert R hu
  have hd : insert R S \ insert R U = S \ U := by
    ext x
    by_cases hx : x = R
    · simp [hx,hr]
    · simp [hx]
  rw [← hd]
  exact ⟨by rw [← flat_union,union_sdiff_of_subset hsub],
    disjoint_vertices h hsub sdiff_subset disjoint_sdiff, (flat_diff h hsub).symm⟩

theorem reindex_sides (h : Good (insert R S)) (hr : R ∉ S) {x : Fin n} (hx : x ∈ vertices R)
    (p : Edges n → Edges n → ℂ) :
    ∑ A ∈ sides (flat (insert R S)) x, p A (flat (insert R S) \ A) =
    ∑ U ∈ S.powerset, p (flat (insert R U)) (flat (S \ U)) := by
  symm
  apply sum_bij (fun U _ => flat (insert R U))
  · intro U hu
    have hs := mem_powerset.mp hu
    have hp := split_data h hr hs
    rw [sides,mem_filter,mem_powerset,hp.2.2]
    exact ⟨flat_sub (insert_subset_insert R hs),vertex_sub (in_flat (mem_insert_self R U)) hx,hp.2.1⟩
  · intro U hu V hv eq
    have he := flat_inj h (insert_subset_insert R (mem_powerset.mp hu))
      (insert_subset_insert R (mem_powerset.mp hv)) eq
    have hn : R ∉ U := fun hm => hr (mem_powerset.mp hu hm)
    have hn' : R ∉ V := fun hm => hr (mem_powerset.mp hv hm)
    simpa [erase_insert hn,erase_insert hn'] using congrArg (fun A => A.erase R) he
  · intro A ha
    obtain ⟨hA,hx',hd⟩ := mem_filter.mp ha
    let D := (insert R S).filter (fun B => B ⊆ A)
    have hr' : R ∈ D := mem_filter.mpr ⟨mem_insert_self _ _,
      contains_block hd (in_flat (mem_insert_self R S)) (h.conn R (mem_insert_self _ _)) hx hx'⟩
    refine ⟨D.erase R,mem_powerset.mpr ?_,?_⟩
    · intro B hb
      obtain ⟨hn,he⟩ := mem_erase.mp hb
      exact (mem_insert.mp (mem_filter.mp he).1).resolve_left hn
    · rw [insert_erase hr']
      exact reassemble h (mem_powerset.mp hA) hd
  · intro U hu
    rw [(split_data h hr (mem_powerset.mp hu)).2.2]

theorem v_union (A B : Edges n) : vertices (A ∪ B) = vertices A ∪ vertices B := by
  ext x
  simp only [vertices,image_union,mem_union]
  tauto

theorem v_card (hd : Disjoint (vertices A) (vertices R)) :
    (vertices (A ∪ R)).card = (vertices A).card + (vertices R).card := by
  rw [v_union,card_union_of_disjoint hd]

end AKSChecks.Sampling.Forest.Blocks
end
