import LayerSteps

/- Integer-valued layer maps are enumerated without multiplicity.
The first layer and the lowered suffix recover each recursive choice. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Layers
variable {I : Type*} [DecidableEq I] {R : I → I → Prop} {P S : Finset I} {f : I → ℕ}

def assignments (R : I → I → Prop) (P S : Finset I) : Finset (I → ℕ) :=
  if S = ∅ then {0} else S.powerset.biUnion fun T =>
    if _h : T ⊆ S ∧ next R P T then (assignments R T (S \ T)).image (up S) else ∅
termination_by S.card
decreasing_by exact shrink _h.1 _h.2.1

theorem mem_assignments : f ∈ assignments R P S ↔ Suffix R P S f := by
  induction S using Finset.strongInductionOn generalizing P f with
  | _ S ih =>
    rw [assignments]
    by_cases hs : S = ∅
    · rw [if_pos hs,mem_singleton,hs]
      constructor
      · rintro rfl
        exact ⟨by simp,by simp,by simp⟩
      · exact fun h => funext fun i => h.outside i (not_mem_empty i)
    rw [if_neg hs,mem_biUnion]
    constructor
    · rintro ⟨T,ht,hf⟩
      split at hf
      · rename_i h
        obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
        have hlt : S \ T ⊂ S := Finset.ssubset_iff_subset_ne.mpr
          ⟨sdiff_subset,fun he => (shrink h.1 h.2.1).ne (congrArg card he)⟩
        exact ((ih _ hlt).mp hg).increase h.1 h.2
      · exact (not_mem_empty _ hf).elim
    · intro h
      have hn := h.next_layer (nonempty_iff_ne_empty.mpr hs)
      have ht : first S f ⊆ S := filter_subset _ _
      have hlt : S \ first S f ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨sdiff_subset,fun he => (shrink ht hn.1).ne (congrArg card he)⟩
      refine ⟨first S f,mem_powerset.mpr ht,?_⟩
      rw [dif_pos ⟨ht,hn⟩]
      exact mem_image.mpr ⟨down f,(ih _ hlt).mpr h.lower,h.restore⟩

theorem card_assignments (R : I → I → Prop) (P S : Finset I) :
    (assignments R P S).card = count R P S := by
  induction S using Finset.strongInductionOn generalizing P with
  | _ S ih =>
    rw [assignments,count]
    by_cases hs : S = ∅
    · simp [hs,next]
    rw [if_neg hs,if_neg hs,zero_add,card_biUnion]
    · apply sum_congr rfl
      intro T ht
      by_cases h : T ⊆ S ∧ next R P T
      · have hlt : S \ T ⊂ S := Finset.ssubset_iff_subset_ne.mpr
          ⟨sdiff_subset,fun he => (shrink h.1 h.2.1).ne (congrArg card he)⟩
        rw [dif_pos h,dif_pos h,← ih _ hlt,card_image_of_injOn]
        intro x hx y hy he
        exact (mem_assignments.mp hx).recover_tail.symm.trans
          ((congrArg down he).trans (mem_assignments.mp hy).recover_tail)
      · simp [h]
    · intro T ht U hu hne
      apply disjoint_left.mpr
      intro g hg hk
      dsimp only at hg hk
      split at hg
      swap
      · exact not_mem_empty _ hg
      split at hk
      swap
      · exact not_mem_empty _ hk
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
      obtain ⟨y,hy,he⟩ := mem_image.mp hk
      have h₁ := (mem_assignments.mp hx).recover_first (mem_powerset.mp ht)
      have h₂ := (mem_assignments.mp hy).recover_first (mem_powerset.mp hu)
      exact hne (h₁.symm.trans ((congrArg (first S) he.symm).trans h₂))

structure Rooted (R : I → I → Prop) (r : I) (S : Finset I) (f : I → ℕ) : Prop where
  zero : f r = 0
  supp : ∀ i, 0 < f i ↔ i ∈ S
  indep : ∀ i ∈ insert r S, ∀ j ∈ insert r S, f i = f j → ¬R i j
  parent : ∀ i ∈ S, ∃ j ∈ insert r S, f i = f j + 1 ∧ R i j

theorem mem_rooted {r : I} (hir : Irreflexive R) (hr : r ∉ S) :
    f ∈ assignments R {r} S ↔ Rooted R r S f := by
  rw [mem_assignments]
  constructor
  · intro h
    have he := h.outside _ hr
    refine ⟨he,h.supp,?_,?_⟩
    · intro i hi j hj eq
      rcases mem_insert.mp hi with rfl|h₁
      · rcases mem_insert.mp hj with rfl|h₂
        · exact hir _
        · exact ((h.supp _).mpr h₂ |>.ne' <| eq.symm.trans he).elim
      rcases mem_insert.mp hj with rfl|h₂
      · exact ((h.supp _).mpr h₁ |>.ne' <| eq.trans he).elim
      · exact h.indep _ h₁ _ h₂ eq
    · intro i hi
      rcases h.parent i hi with ⟨h₁,j,hj,h₂⟩|⟨j,hj,h₁,h₂⟩
      · rw [mem_singleton] at hj
        subst j
        exact ⟨r,mem_insert_self _ _,by rw [he,h₁],h₂⟩
      · exact ⟨j,mem_insert_of_mem hj,h₁,h₂⟩
  · intro h
    refine ⟨h.supp,fun _ hi _ hj => h.indep _ (mem_insert_of_mem hi) _ (mem_insert_of_mem hj),?_⟩
    intro i hi
    obtain ⟨j,hj,h₁,h₂⟩ := h.parent i hi
    rcases mem_insert.mp hj with rfl|h₃
    · exact .inl ⟨by rw [h₁,h.zero],j,mem_singleton_self _,h₂⟩
    · exact .inr ⟨j,h₃,h₁,h₂⟩

end AKSChecks.Layers
end
