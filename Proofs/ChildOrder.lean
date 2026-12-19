import IntervalTree

/- Local enumeration of all siblings in a given incoming layer. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Messages.IntervalTree
variable {V E : Type} [Fintype V] [DecidableEq V] (a : IntervalTree V E)

theorem pick_inj (u : V) : Function.Injective (a.pick u) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ he
  have h₁ := a.pick_eq u ⟨i,j⟩
  have h₂ := a.pick_eq u ⟨k,l⟩
  rw [he] at h₁
  have hi : i = k := Fin.ext (Int.ofNat_inj.mp (add_left_cancel (h₁.1.symm.trans h₂.1)))
  subst k
  exact congrArg (fun b => (⟨i,b⟩ : Places a.layout a.len u)) (Fin.ext (h₁.2.symm.trans h₂.2))

theorem pick_onto (u : V) : Function.Surjective (a.pick u) := by
  intro v
  obtain ⟨hv,hp⟩ := (mem_filter.mp v.property).2
  have hh := a.above v.val hv
  rw [hp] at hh
  let i : Fin (a.width u + 1) := ⟨(a.inc v.val - a.lo u).toNat,by omega⟩
  have hi : a.inc v.val = a.lo u + i.val := by dsimp [i]; omega
  let z : ↥(a.bucket u (a.lo u + i.val)) := ⟨v.val,mem_filter.mpr ⟨v.property,hi⟩⟩
  let e := Fintype.equivFin ↥(a.bucket u (a.lo u + i.val))
  refine ⟨⟨i,e z⟩,Subtype.ext ?_⟩
  exact congrArg (fun w : ↥(a.bucket u (a.lo u + i.val)) => w.val) (e.symm_apply_apply z)

def enumerate (u : V) : Places a.layout a.len u ≃ ↥(a.q.kids u) :=
  Equiv.ofBijective (a.pick u) ⟨a.pick_inj u,a.pick_onto u⟩

def ordered : OrderedTree a.q a.layout where
  inc := a.inc
  ht := a.ht
  pos := a.pos
  vertex := a.vertex
  incoming := a.incoming
  nonroot := a.nonroot
  inj := a.inj
  onto := a.onto
  par := fun _ => rfl
  layer := fun _ => rfl
  height := fun _ => rfl
  position := fun _ => rfl
  len := a.len
  order := a.enumerate
  indexed := fun u s => ⟨(a.pick_eq u s).1,(a.pick_eq u s).2,a.descends u (a.pick u s)⟩
  longest := by
    intro u r h
    obtain ⟨v,hv⟩ := a.deepest u r h
    obtain ⟨s,rfl⟩ := (a.enumerate u).surjective v
    exact ⟨s,hv⟩

end AKSChecks.Messages.IntervalTree
end
