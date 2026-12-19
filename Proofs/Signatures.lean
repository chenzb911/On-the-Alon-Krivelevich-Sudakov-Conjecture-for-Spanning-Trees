import ForestTerms

/- From the ordered children of a finite tree to the finite families
of subtree descriptions used by the coefficient recursion. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Messages
open Data Eliminate
inductive Signature where
  | node (lo : ℤ) (width : ℕ) (mark : Bool) (children : ℕ → List (Σ _ : ℕ, Signature))

namespace Signature
def lo : Signature → ℤ | .node x _ _ _ => x
def width : Signature → ℕ | .node _ x _ _ => x
def mark : Signature → Bool | .node _ _ x _ => x
def kids : Signature → ℕ → List (Child Signature) | .node _ _ _ x => x

theorem ext {t u : Signature} (hl : t.lo = u.lo) (hw : t.width = u.width)
    (hm : t.mark = u.mark) (hc : ∀ i, t.kids i = u.kids i) : t = u := by
  cases t
  cases u
  simp only [lo,width,mark,kids] at *
  congr
  exact funext hc
end Signature

variable {V E : Type} [Fintype V] [DecidableEq V]
  {q : Eliminate.Tree V} {l : Layout V E}

abbrev Places (l : Layout V E) (len : V → ℕ → ℕ) (u : V) :=
  Σ i : Fin (l.width u + 1), Fin (len u i)

/-- Ordered incidence lists with their ordinary height labels. No family
of subtree types, evaluation variables or message estimates is required. -/
structure OrderedTree (q : Eliminate.Tree V) (l : Layout V E) where
  inc : V → ℤ
  ht : V → ℕ
  pos : V → ℕ
  vertex : E → V
  incoming : ∀ u, l.lo u ≤ inc u ∧ inc u ≤ l.lo u + l.width u
  nonroot : ∀ e, vertex e ≠ q.root
  inj : Function.Injective vertex
  onto : ∀ u, u ≠ q.root → ∃ e, vertex e = u
  par : ∀ e, q.parent (vertex e) = l.parent e
  layer : ∀ e, inc (vertex e) = l.layer e
  height : ∀ e, ht (vertex e) = l.height e
  position : ∀ e, pos (vertex e) = l.pos e
  len : V → ℕ → ℕ
  order : ∀ u, Places l len u ≃ ↥(q.kids u)
  indexed : ∀ u s, let v := (order u s).val
    inc v = l.lo u + s.1.val ∧ pos v = s.2.val ∧ ht v < ht u
  longest : ∀ u r, ht u = r+1 → ∃ s, ht (order u s).val = r

namespace OrderedTree
variable (a : OrderedTree q l)

def child (u : V) (i : ℕ) (hi : i ≤ l.width u) (j : Fin (a.len u i)) : V :=
  (a.order u ⟨⟨i,Nat.lt_succ_of_le hi⟩,j⟩).val

theorem shorter (u : V) (i : ℕ) (hi : i ≤ l.width u) (j : Fin (a.len u i)) :
    a.ht (a.child u i hi j) < a.ht u := (a.indexed u ⟨⟨i,Nat.lt_succ_of_le hi⟩,j⟩).2.2

def code (u : V) : Signature :=
  .node (l.lo u) (l.width u) (l.mark u) fun i =>
    if hi : i ≤ l.width u then List.ofFn fun j : Fin (a.len u i) =>
      ⟨a.ht (a.child u i hi j), code (a.child u i hi j)⟩
    else []
termination_by a.ht u
decreasing_by exact a.shorter _ _ _ _

theorem spec (u : V) : (a.code u).lo = l.lo u ∧ (a.code u).width = l.width u ∧
    (a.code u).mark = l.mark u := by
  rw [code]
  exact ⟨rfl,rfl,rfl⟩

theorem list_eq (u : V) (i : ℕ) (hi : i ≤ l.width u) :
    (a.code u).kids i = List.ofFn fun j : Fin (a.len u i) =>
      (⟨a.ht (a.child u i hi j),a.code (a.child u i hi j)⟩ : Child Signature) := by
  rw [code,Signature.kids,dif_pos hi]

theorem out (u : V) (i : ℕ) (hi : ¬i ≤ (a.code u).width) : (a.code u).kids i = [] := by
  rw [(a.spec u).2.1] at hi
  rw [code,Signature.kids,dif_neg hi]

theorem count_bound (u : V) (i : ℕ) (hi : i ≤ l.width u) : a.len u i ≤ Fintype.card V := by
  have hin : Function.Injective (a.child u i hi) := by
    intro j k he
    have hh : (⟨⟨i,Nat.lt_succ_of_le hi⟩,j⟩ : Places l a.len u) = ⟨⟨i,Nat.lt_succ_of_le hi⟩,k⟩ :=
      (a.order u).injective (Subtype.ext he)
    exact eq_of_heq (Sigma.mk.inj hh).2
  simpa using Fintype.card_le_of_injective _ hin

end OrderedTree
end AKSChecks.Messages
end
