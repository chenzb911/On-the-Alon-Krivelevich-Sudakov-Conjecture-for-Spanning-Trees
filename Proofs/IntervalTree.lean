import TypeRealization

/- Height, sibling ranks and lists are determined within the finite
tree. The input carries only the underlying incidences and intervals. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Messages
open Eliminate
variable {V E : Type} [Fintype V] [DecidableEq V]

structure IntervalTree (V E : Type) where
  q : Eliminate.Tree V
  lo : V → ℤ
  width : V → ℕ
  mark : V → Bool
  inc : V → ℤ
  vertex : E → V
  nonroot : ∀ e, vertex e ≠ q.root
  inj : Function.Injective vertex
  onto : ∀ u, u ≠ q.root → ∃ e, vertex e = u
  incoming : ∀ u, lo u ≤ inc u ∧ inc u ≤ lo u + width u
  above : ∀ v, v ≠ q.root → lo (q.parent v) ≤ inc v ∧ inc v ≤ lo (q.parent v) + width (q.parent v)

namespace IntervalTree
variable (a : IntervalTree V E)

theorem deeper (u : V) (v : ↥(a.q.kids u)) : a.q.depth u < a.q.depth v.val := by
  obtain ⟨hn,hp⟩ := (mem_filter.mp v.property).2
  conv => lhs; rw [← hp]
  exact a.q.up _ hn

def ht (u : V) : ℕ :=
  univ.sup fun v : ↥(a.q.kids u) => ht v.val + 1
termination_by univ.sup a.q.depth - a.q.depth u
decreasing_by
  have hd := a.deeper u v
  have h := le_sup (f := a.q.depth) (mem_univ v.val)
  omega

theorem descends (u : V) (v : ↥(a.q.kids u)) : a.ht v.val < a.ht u := by
  conv => rhs; rw [ht]
  exact le_sup (f := fun w : ↥(a.q.kids u) => a.ht w.val + 1) (mem_univ v)

theorem deepest (u : V) (r : ℕ) (h : a.ht u = r+1) :
    ∃ v : ↥(a.q.kids u), a.ht v.val = r := by
  by_contra! hn
  have hu : a.ht u ≤ r := by
    conv => lhs; rw [ht]
    apply Finset.sup_le
    intro v _
    have hi := a.descends u v
    have hne := hn v
    omega
  omega

def bucket (u : V) (k : ℤ) := (a.q.kids u).filter (fun v => a.inc v = k)

def rankAt (u : V) (k : ℤ) (v : V) :=
  if h : v ∈ a.bucket u k then (Fintype.equivFin ↥(a.bucket u k) ⟨v,h⟩).val else 0

def pos (v : V) := a.rankAt (a.q.parent v) (a.inc v) v

theorem position_inj {v w : V} (hv : v ≠ a.q.root) (hw : w ≠ a.q.root)
    (hp : a.q.parent v = a.q.parent w) (hi : a.inc v = a.inc w) (he : a.pos v = a.pos w) : v = w := by
  have hv' : v ∈ a.bucket (a.q.parent w) (a.inc w) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hv,hp⟩,hi⟩
  have hw' : w ∈ a.bucket (a.q.parent w) (a.inc w) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hw,rfl⟩,rfl⟩
  unfold pos at he
  rw [hp,hi] at he
  simp only [rankAt,dif_pos hv',dif_pos hw'] at he
  let g := Fintype.equivFin ↥(a.bucket (a.q.parent w) (a.inc w))
  have heq : g ⟨v,hv'⟩ = g ⟨w,hw'⟩ := Fin.ext he
  exact congrArg Subtype.val (g.injective heq)

def layout : Layout V E where
  lo := a.lo
  width := a.width
  mark := a.mark
  parent := fun e => a.q.parent (a.vertex e)
  layer := fun e => a.inc (a.vertex e)
  height := fun e => a.ht (a.vertex e)
  pos := fun e => a.pos (a.vertex e)
  lives := fun e => a.above _ (a.nonroot e)
  slot := fun e f hp hi he => a.inj (a.position_inj (a.nonroot e) (a.nonroot f) hp hi he)

def len (u : V) (i : ℕ) := Fintype.card ↥(a.bucket u (a.lo u + i))

def pick (u : V) (s : Places a.layout a.len u) : ↥(a.q.kids u) :=
  let v := (Fintype.equivFin ↥(a.bucket u (a.lo u + s.1.val))).symm s.2
  ⟨v.val,(mem_filter.mp v.property).1⟩

theorem pick_eq (u : V) (s : Places a.layout a.len u) :
    a.inc (a.pick u s).val = a.lo u + s.1.val ∧ a.pos (a.pick u s).val = s.2.val := by
  let v := (Fintype.equivFin ↥(a.bucket u (a.lo u + s.1.val))).symm s.2
  have he := mem_filter.mp v.property
  have hp := (mem_filter.mp he.1).2.2
  refine ⟨he.2,?_⟩
  change a.pos v.val = _
  rw [pos,hp,he.2,rankAt,dif_pos v.property]
  exact congrArg Fin.val ((Fintype.equivFin _).apply_symm_apply s.2)

end IntervalTree
end AKSChecks.Messages
end
