import CanonicalPairs

/- With the first hit marked by the order of the block, the legal
labeling conditions refer only to the chosen pairs. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest.Staging
variable {n : ℕ} {F R : Edges n} {l : Edges n → ℕ} {f g : Fin n → Fin n} {c : Choices F R}

def mate (c : Choices F R) (x : Fin n) :=
  if h : part F x ∈ (pieces F).erase R then right c ⟨part F x,h⟩ else x

def earlierMark (c : Choices F R) (x : Fin n) : Bool :=
  decide (∃ A : Index F R, x ∈ vertices A.val ∧ x.val < (left c A).val)

theorem mate_left (c : Choices F R) (A : Index F R) : mate c (left c A) = right c A := by
  unfold mate
  split
  next h => exact congrArg (right c) (Subtype.ext (left_info c A).2)
  next h => exact (h (by rw [(left_info c A).2]; exact A.property)).elim

theorem unmarked_left (c : Choices F R) (A : Index F R) : earlierMark c (left c A) = false := by
  apply decide_eq_false
  rintro ⟨B,hb,hlt⟩
  have he := (located (mem_erase.mp B.property).2 hb).2
  have hh : A = B := Subtype.ext ((left_info c A).2.symm.trans he)
  exact (ne_of_lt hlt) (congrArg (fun i => (left c i).val) hh)

namespace Realized
variable (h : Realized c l f) (hr : R ∈ pieces F)

def spliceData (r : Fin n) (hr₁ : r ∈ vertices F) (hr₂ : part F r = R)
    (h : Realized c l f) : Splices F where
  level := atLevel F l
  chosen := univ.image (left c)
  partner := mate c
  mark := earlierMark c
  root := r
  root_mem := hr₁
  root_zero := by
    rw [atLevel,hr₂]
    exact Nat.eq_zero_of_not_pos (mt (h.staged.supp R).mp (not_mem_erase _ _))
  first := by
    intro x hx he
    rw [hr₂]
    by_contra hne
    exact (ne_of_gt ((h.staged.supp _).mpr
      (mem_erase.mpr ⟨hne,(containing hx).1⟩))) he
  uniform := fun _ _ _ _ he => congrArg l he
  source := by
    intro x hx
    obtain ⟨A,_,rfl⟩ := mem_image.mp hx
    exact (left_info c A).1
  target := by
    intro x hx
    obtain ⟨A,_,rfl⟩ := mem_image.mp hx
    rw [mate_left]
    exact (c A).2.property
  step := by
    intro x hx
    obtain ⟨A,_,rfl⟩ := mem_image.mp hx
    rw [mate_left,h.step,atLevel,(left_info c A).2]
  unmarked := by
    intro x hx
    obtain ⟨A,_,rfl⟩ := mem_image.mp hx
    exact unmarked_left _ _
  once := by
    intro x hx y hy he
    obtain ⟨A,_,rfl⟩ := mem_image.mp hx
    obtain ⟨B,_,rfl⟩ := mem_image.mp hy
    rw [(left_info c A).2,(left_info c B).2] at he
    exact congrArg (left c) (Subtype.ext he)
  separate := by
    intro x hx y hy he
    obtain ⟨A,_,rfl⟩ := mem_image.mp hx
    obtain ⟨B,_,rfl⟩ := mem_image.mp hy
    rw [mate_left,mate_left] at he
    exact congrArg (left c) (h.separate he)
  active := by
    intro x _ hx
    let A : Index F R := ⟨part F x,(h.staged.supp _).mp (Nat.pos_of_ne_zero hx)⟩
    exact ⟨_,mem_image_of_mem _ (mem_univ A),(left_info c A).2⟩

include h hr in
theorem realization :
    ∃ a : Splices F, ∀ g, a.Valid g ↔ ∃ m, Realized c m g := by
  obtain ⟨r,hr₁,hr₂⟩ := mem_image.mp hr
  let a := spliceData r hr₁ hr₂ h
  refine ⟨a,?_⟩
  intro g
  constructor
  · rintro ⟨he,hj,hm⟩
    have hpair (A : Index F R) : g (left c A) = g (right c A) := by
      have eq := he (left c A) (mem_image_of_mem _ (mem_univ A))
      change g (left c A) = g (mate c (left c A)) at eq
      rwa [mate_left] at eq
    refine ⟨l,⟨h.staged.supp,hj,fun A => ⟨_,(c A).1.property,_,(h.pick A).2.1,hpair A⟩⟩,?_⟩
    intro A
    refine ⟨(c A).1.property,(h.pick A).2.1,hpair A,?_⟩
    intro x hx hlt y hy
    obtain ⟨hx',hp⟩ := located (mem_erase.mp A.property).2 hx
    obtain ⟨hy',hl⟩ := mem_filter.mp hy
    have hmark : a.mark x = true := decide_eq_true (show ∃ B : Index F R, x ∈ vertices B.val ∧
      x.val < (left c B).val from ⟨A,hx,hlt⟩)
    apply Ne.symm
    exact hm _ hy' _ hx' (hl.trans (congrArg l hp.symm)) hmark
  · rintro ⟨m,k⟩
    have heq := h.fixed_layers k
    subst m
    refine ⟨?_,k.staged.joint,?_⟩
    · intro x hx
      change x ∈ univ.image (left c) at hx
      obtain ⟨A,_,rfl⟩ := mem_image.mp hx
      change g (left c A) = g (mate c (left c A))
      rw [mate_left]
      exact (k.pick A).2.2.1
    · intro x hx y _ he hm
      change earlierMark c y = true at hm
      obtain ⟨A,hy,hlt⟩ := of_decide_eq_true hm
      have hp := (located (mem_erase.mp A.property).2 hy).2
      exact Ne.symm ((k.pick A).2.2.2 y hy hlt x
        (mem_filter.mpr ⟨hx,he.trans (congrArg l hp)⟩))

end Realized
end AKSChecks.Sampling.Forest.Staging
end
