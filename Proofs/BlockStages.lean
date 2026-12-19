import LayerFunctions
import Splices

/- A layer map on the actual components is admissible precisely when
the labels within each layer are distinct and each positive-level
component has a hit in the preceding layer. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest.Staging
variable {n : ℕ} {F R A : Edges n} {x : Fin n} {f : Fin n → Fin n} {l : Edges n → ℕ}

abbrev Index (F R : Edges n) := ↥((pieces F).erase R)

def images (f : Fin n → Fin n) (A : Edges n) := (vertices A).image f

def onBlocks (F : Edges n) (f : Fin n → Fin n) :=
  ∀ A ∈ pieces F, Set.InjOn f ↑(vertices A)

def maps (F R : Edges n) (f : Fin n → Fin n) :=
  if onBlocks F f then Layers.assignments (Layers.clash (images f)) {R} ((pieces F).erase R) else ∅

def atLevel (F : Edges n) (l : Edges n → ℕ) (x : Fin n) := l (part F x)
def prior (F : Edges n) (l : Edges n → ℕ) (A : Edges n) :=
  (vertices F).filter fun y => atLevel F l y + 1 = l A

structure Staged (F R : Edges n) (l : Edges n → ℕ) (f : Fin n → Fin n) : Prop where
  supp : ∀ A, 0 < l A ↔ A ∈ (pieces F).erase R
  joint : ∀ x ∈ vertices F, ∀ y ∈ vertices F, atLevel F l x = atLevel F l y → f x = f y → x = y
  meets : ∀ A : Index F R, ∃ x ∈ vertices A.val, ∃ y ∈ prior F l A.val, f x = f y

theorem located (ha : A ∈ pieces F) (hx : x ∈ vertices A) :
    x ∈ vertices F ∧ part F x = A := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp ha
  have hh := (support F z x).mp hx
  exact ⟨hh.1,(same hh.2).symm⟩

theorem containing (hx : x ∈ vertices F) : part F x ∈ pieces F ∧ x ∈ vertices (part F x) :=
  ⟨mem_image_of_mem _ hx,(support F _ _).mpr ⟨hx,.refl _⟩⟩

theorem staged_iff (hr : R ∈ pieces F) : l ∈ maps F R f ↔ Staged F R l f := by
  have hi : insert R ((pieces F).erase R) = pieces F := insert_erase hr
  have h₁ := Layers.mem_rooted (f := l) (Layers.clash_irrefl (images f))
    (not_mem_erase R (pieces F))
  constructor
  · intro h
    rw [maps] at h
    split at h
    swap
    · exact (not_mem_empty _ h).elim
    rename_i hB
    obtain ⟨_,hs,hj,hp⟩ := h₁.mp h
    rw [hi] at hj hp
    refine ⟨hs,?_,?_⟩
    · intro x hx y hy he heq
      obtain ⟨hX,hx'⟩ := containing hx
      obtain ⟨hY,hy'⟩ := containing hy
      by_cases hxy : part F x = part F y
      · rw [← hxy] at hy'
        exact hB _ hX hx' hy' heq
      · exact (hj _ hX _ hY he ⟨hxy,_,mem_image_of_mem _ hx',mem_image.mpr ⟨y,hy',heq.symm⟩⟩).elim
    · intro A
      obtain ⟨B,hb,hl,_,z,hx,hy⟩ := hp A A.property
      obtain ⟨x,hx₁,rfl⟩ := mem_image.mp hx
      obtain ⟨y,hy,he⟩ := mem_image.mp hy
      obtain ⟨hy',ht⟩ := located hb hy
      exact ⟨x,hx₁,y,mem_filter.mpr ⟨hy',by rw [atLevel,ht,hl]⟩,he.symm⟩
  · intro h
    have hb : onBlocks F f := by
      intro A ha x hx y hy he
      obtain ⟨hx',hx''⟩ := located ha hx
      obtain ⟨hy',hy''⟩ := located ha hy
      exact h.joint _ hx' _ hy' (by rw [atLevel,atLevel,hx'',hy'']) he
    rw [maps,if_pos hb,h₁]
    refine ⟨Nat.eq_zero_of_not_pos (mt (h.supp R).mp (not_mem_erase _ _)),h.supp,?_,?_⟩
    · rw [hi]
      rintro A ha B hb' he ⟨hne,z,hx,hy⟩
      obtain ⟨x,hx₁,rfl⟩ := mem_image.mp hx
      obtain ⟨y,hy,he'⟩ := mem_image.mp hy
      obtain ⟨hx',hx''⟩ := located ha hx₁
      obtain ⟨hy',hy''⟩ := located hb' hy
      have hh := h.joint x hx' y hy' (by rw [atLevel,atLevel,hx'',hy'',he]) he'.symm
      exact hne (hx''.symm.trans ((congrArg (part F) hh).trans hy''))
    · rw [hi]
      intro A ha
      obtain ⟨x,hx,y,hy,he⟩ := h.meets ⟨A,ha⟩
      obtain ⟨hy,hl⟩ := mem_filter.mp hy
      obtain ⟨hb',hy'⟩ := containing hy
      have hh : A ≠ part F y := by
        change l (part F y) + 1 = l A at hl
        exact fun eq => by rw [eq] at hl; omega
      exact ⟨_,hb',hl.symm,hh,_,mem_image_of_mem _ hx,mem_image.mpr ⟨y,hy',he.symm⟩⟩

end AKSChecks.Sampling.Forest.Staging
end
