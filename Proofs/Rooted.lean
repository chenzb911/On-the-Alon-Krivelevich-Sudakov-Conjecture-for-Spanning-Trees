import Realization
import Geometry

/- Section 3. Form the reparented tree and realize the descendant-set
model. The postorder used in the multicut scan is obtained by sorting
on descendant counts and using a finite enumeration to break ties. -/
open Finset
noncomputable section
namespace AKSChecks.Eliminate.Tree
open Geometry
variable {V E : Type*} (q : Tree V)

inductive Up : V → V → Prop
  | refl (u : V) : Up u u
  | step {u v : V} : u ≠ q.root → Up (q.parent u) v → Up u v

theorem trans {x y z : V} (a : q.Up x y) (b : q.Up y z) : q.Up x z := by
  induction a with
  | refl => exact b
  | step hu _ ih => exact .step hu (ih b)

theorem lower {x y : V} (h : q.Up x y) : q.depth y ≤ q.depth x := by
  induction h with
  | refl => exact le_rfl
  | step hu _ ih => exact (ih.trans_lt (q.up _ hu)).le

theorem anti {x y : V} (a : q.Up x y) (b : q.Up y x) : x = y := by
  cases a with
  | refl => rfl
  | step hu h => exact False.elim ((not_lt_of_ge (q.lower b)) ((q.lower h).trans_lt (q.up _ hu)))

theorem chain {x y z : V} (a : q.Up x y) (b : q.Up x z) : q.Up y z ∨ q.Up z y := by
  induction a with
  | refl => exact Or.inl b
  | step hu h ih =>
    cases b with
    | refl => exact Or.inr (.step hu h)
    | step _ h' => exact ih h'

theorem top (x : V) : q.Up x q.root := by
  by_cases h : x = q.root
  · subst x; exact .refl _
  · exact .step h (top (q.parent x))
termination_by q.depth x
decreasing_by exact q.up x h

variable [DecidableEq V]

def move (U : Finset V) : Tree V where
  root := q.root
  depth := q.depth
  parent := fun x => if x ∈ U then q.root else q.parent x
  up := by
    intro x hx
    split
    · exact (q.lower (q.top (q.parent x))).trans_lt (q.up x hx)
    · exact q.up x hx

theorem original_or_root (U : Finset V) {x y : V} (h : (q.move U).Up x y) :
    q.Up x y := by
  induction h with
  | refl => exact .refl _
  | @step u v hu _ ih =>
    by_cases hm : u ∈ U
    · simp only [move,if_pos hm] at ih
      exact q.trans (q.top u) ih
    · simp only [move,if_neg hm] at ih
      exact .step hu ih

variable [Fintype V]
omit [DecidableEq V]

def group (u : V) : Finset V := by
  classical
  exact univ.filter fun x => q.Up x u

theorem mem_group {x u : V} : x ∈ q.group u ↔ q.Up x u := by
  classical
  simp [group]

theorem nested {u v : V} (h : q.Up u v) : q.group u ⊆ q.group v := by
  exact fun _ hx => q.mem_group.mpr (q.trans (q.mem_group.mp hx) h)

theorem distinct : Function.Injective q.group := by
  intro u v h
  have hu : u ∈ q.group u := q.mem_group.mpr (.refl _)
  have hv : v ∈ q.group v := q.mem_group.mpr (.refl _)
  rw [h] at hu
  rw [←h] at hv
  exact q.anti (q.mem_group.mp hu) (q.mem_group.mp hv)

variable [Fintype E] (vertex : E → V)

def order (e : E) := (q.group (vertex e)).card * Fintype.card E + (Fintype.equivFin E e).val

theorem order_lt (e f : E) (h : (q.group (vertex e)).card < (q.group (vertex f)).card) :
    q.order vertex e < q.order vertex f := by
  have hl := Nat.mul_le_mul_right (Fintype.card E) h
  rw [Nat.succ_mul] at hl
  unfold order
  have he := (Fintype.equivFin E e).isLt
  omega

theorem order_inj : Function.Injective (q.order vertex) := by
  intro e f he
  rcases lt_trichotomy (q.group (vertex e)).card (q.group (vertex f)).card with h|h|h
  · exact False.elim ((q.order_lt vertex e f h).ne he)
  · unfold order at he
    rw [h] at he
    exact (Fintype.equivFin E).injective (Fin.ext (Nat.add_left_cancel he))
  · exact False.elim ((q.order_lt vertex f e h).ne he.symm)

def rooting : Rooting E V where
  edges := univ
  below := fun e => q.group (vertex e)
  rank := q.order vertex
  inj := q.order_inj vertex
  laminar := by
    intro a _ b _ x ha hb
    exact (q.chain (q.mem_group.mp ha) (q.mem_group.mp hb)).imp (q.nested) (q.nested)
  postorder := fun a _ b _ h => q.order_lt vertex a b (card_lt_card h)

theorem applies (h : Function.Injective vertex) :
    Set.InjOn (q.rooting vertex).below ↑(q.rooting vertex).edges ∧
      ∀ e ∈ (q.rooting vertex).edges, ((q.rooting vertex).below e).Nonempty :=
  ⟨(q.distinct.comp h).injOn,fun e _ => ⟨vertex e,q.mem_group.mpr (.refl _)⟩⟩

end AKSChecks.Eliminate.Tree
end

noncomputable section
namespace AKSChecks.Geometry.Rooting
variable {E V : Type*} [DecidableEq E] [DecidableEq V] (Q : Rooting E V)

/-- A fork tests the root block in the projected graph. An ordinary
conflict tests whether both endpoints have the same block signature. -/
def separated (S : Finset E) (w : Conflict V) : Prop :=
  if w.fork then Q.signature S w.left ≠ ∅ ∨ Q.signature S w.right ≠ ∅
  else Q.signature S w.left ≠ Q.signature S w.right

theorem hit (S : Finset E) (hs : S ⊆ Q.edges) (w : Conflict V) :
    (∃ e ∈ S, e ∈ Q.region w) ↔ Q.separated S w := by
  classical
  constructor
  · rintro ⟨e,he,hw⟩
    obtain ⟨hl|hr,h⟩ := (region_mem.mp hw).2
    · have ha : e ∈ Q.signature S w.left := mem_filter.mpr ⟨he,hl⟩
      unfold separated
      split
      · exact Or.inl (nonempty_iff_ne_empty.mp ⟨e,ha⟩)
      next hn =>
        intro eq
        rw [eq] at ha
        exact (h.resolve_left hn) ⟨hl,(mem_filter.mp ha).2⟩
    · have ha : e ∈ Q.signature S w.right := mem_filter.mpr ⟨he,hr⟩
      unfold separated
      split
      · exact Or.inr (nonempty_iff_ne_empty.mp ⟨e,ha⟩)
      next hn =>
        intro eq
        rw [← eq] at ha
        exact (h.resolve_left hn) ⟨(mem_filter.mp ha).2,hr⟩
  · intro h
    by_contra bad
    have no (e : E) (he : e ∈ S) : ¬Q.crosses e w :=
      fun hc => bad ⟨e,he,region_mem.mpr ⟨hs he,hc⟩⟩
    unfold separated at h
    split at h
    next hf =>
      rcases h with h|h
      · obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr h
        exact no e (mem_filter.mp he).1 ⟨Or.inl (mem_filter.mp he).2,Or.inl hf⟩
      · obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr h
        exact no e (mem_filter.mp he).1 ⟨Or.inr (mem_filter.mp he).2,Or.inl hf⟩
    next =>
      apply h
      ext e
      simp only [signature,mem_filter]
      specialize no e
      unfold crosses at no
      tauto

theorem cut_test (S : Finset E) (hs : S ⊆ Q.edges) (C : Finset (Conflict V)) :
    S ∈ cuts Q.edges (C.image Q.region) ↔ ∀ w ∈ C, Q.separated S w := by
  classical
  rw [cuts,mem_filter,and_iff_right (mem_powerset.mpr hs)]
  simp only [Hits,forall_mem_image,Q.hit S hs]

end AKSChecks.Geometry.Rooting
end
