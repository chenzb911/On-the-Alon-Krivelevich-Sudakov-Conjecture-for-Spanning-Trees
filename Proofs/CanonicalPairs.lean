import BlockStages

/- The least hit in the block and its unique partner determine the
choice. Conversely the chosen pairs force all layer numbers. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest.Staging
variable {n : ℕ} {F R : Edges n} {l m : Edges n → ℕ} {f g : Fin n → Fin n} {c : Choices F R}

def left (c : Choices F R) (A : Index F R) := (c A).1.val
def right (c : Choices F R) (A : Index F R) := (c A).2.val

theorem left_info (c : Choices F R) (A : Index F R) :
    left c A ∈ vertices F ∧ part F (left c A) = A.val :=
  located (mem_erase.mp A.property).2 (c A).1.property

theorem left_inj (c : Choices F R) : Function.Injective (left c) := by
  intro i j h
  exact Subtype.ext ((left_info c i).2.symm.trans ((congrArg (part F) h).trans (left_info c j).2))

def Hit (F : Edges n) (f : Fin n → Fin n) (l : Edges n → ℕ) (A : Edges n)
    (p : Fin n × Fin n) :=
  p.1 ∈ vertices A ∧ p.2 ∈ prior F l A ∧ f p.1 = f p.2 ∧
    ∀ x ∈ vertices A, x.val < p.1.val → ∀ y ∈ prior F l A, f x ≠ f y

theorem Staged.hit (h : Staged F R l f) (A : Index F R) :
    ∃! p, Hit F f l A.val p := by
  apply Witness.canonical (vertices A.val) (prior F l A.val) Fin.val
    Fin.val_injective.injOn f f _ (h.meets A)
  intro x hx y hy he
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  exact h.joint x hx y hy (Nat.add_right_cancel (hx'.trans hy'.symm)) he

def Pick (c : Choices F R) (l : Edges n → ℕ) (f : Fin n → Fin n) :=
  ∀ A : Index F R, Hit F f l A.val (left c A,right c A)

theorem Staged.unique_pick (h : Staged F R l f) : ∃! c : Choices F R, Pick c l f := by
  choose z hz hu using (show ∀ A : Index F R, ∃ p, Hit F f l A.val p ∧ ∀ q, Hit F f l A.val q → q = p from h.hit)
  let c : Choices F R := fun A => (⟨(z A).1,(hz A).1⟩,⟨(z A).2,(mem_filter.mp (hz A).2.1).1⟩)
  refine ⟨c,fun A => hz A,?_⟩
  intro d hd
  funext A
  have hh := hu A _ (hd A)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (Subtype.ext (congrArg Prod.snd hh))

structure Realized (c : Choices F R) (l : Edges n → ℕ) (f : Fin n → Fin n) : Prop where
  staged : Staged F R l f
  pick : Pick c l f

namespace Realized
variable (h : Realized c l f)
include h

theorem step (A : Index F R) : atLevel F l (right c A) + 1 = l A.val :=
  (mem_filter.mp (h.pick A).2.1).2

theorem separate : Function.Injective (right c) := by
  intro i j eq
  have hs := h.step i
  rw [eq,h.step j] at hs
  apply left_inj c
  apply h.staged.joint _ (left_info c i).1 _ (left_info c j).1
  · rw [atLevel,atLevel,(left_info c i).2,(left_info c j).2,hs]
  · exact (h.pick i).2.2.1.trans ((congrArg f eq).trans (h.pick j).2.2.1.symm)

theorem fixed_layers (k : Realized c m g) : l = m := by
  suffices ∀ A, l A = m A from funext this
  intro A
  generalize ha : l A = a
  induction a using Nat.strong_induction_on generalizing A with
  | h a ih =>
    by_cases hb : A ∈ (pieces F).erase R
    · let i : Index F R := ⟨A,hb⟩
      let B := part F (right c i)
      have hx : l B + 1 = a := (h.step i).trans ha
      have hy : m B + 1 = m A := k.step i
      exact hx.symm.trans ((congrArg (· + 1) (ih (l B) (by omega) B rfl)).trans hy)
    · have hz := Nat.eq_zero_of_not_pos (mt (h.staged.supp A).mp hb)
      have hz' := Nat.eq_zero_of_not_pos (mt (k.staged.supp A).mp hb)
      exact ha.symm.trans (hz.trans hz'.symm)

end Realized
end AKSChecks.Sampling.Forest.Staging
end
