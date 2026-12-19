import ForestEstimate
import Mathlib.Combinatorics.Hall.Finite

/- Appendix A. A finite Hall proof of the unit-capacity flow criterion.
An arc is either rejected at its row or retained at its column. Each
arc occurs exactly once on the left side of the matching problem. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs
open Sampling
variable {n : ℕ} {A : Edges n} {r b : Fin n → ℕ}

def row (A : Edges n) (x : Fin n) := A.filter fun e => e.1 = x
def col (A : Edges n) (y : Fin n) := A.filter fun e => e.2 = y
def block (A : Edges n) (X Y : Finset (Fin n)) := A.filter fun e => e.1 ∈ X ∧ e.2 ∈ Y
def Cut (A : Edges n) (r b : Fin n → ℕ) : Prop :=
  ∀ X Y, ∑ i ∈ X, r i ≤ (block A X Yᶜ).card + ∑ j ∈ Y, b j

def slack (A : Edges n) (r : Fin n → ℕ) (i : Fin n) := (row A i).card - r i

theorem row_sum (A : Edges n) (X : Finset (Fin n)) :
    ∑ i ∈ X, (row A i).card = (A.filter fun e => e.1 ∈ X).card := by
  let s := A.filter fun e => e.1 ∈ X
  have hf := sum_fiberwise_of_maps_to (s := s) (t := X) (g := Prod.fst)
    (fun _ h => (mem_filter.mp h).2) (fun _ => (1:ℕ))
  simp only [sum_const_nat,mul_one] at hf
  apply Eq.trans _ hf
  apply sum_congr rfl
  intro i hi
  have he : s.filter (fun e => e.1 = i) = row A i := by
    ext e
    simp only [s,row,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hi⟩,h.2⟩⟩
  simp [he]

theorem row_block (A : Edges n) (X Y : Finset (Fin n)) :
    (block A X Y).card + (block A X Yᶜ).card = ∑ i ∈ X, (row A i).card := by
  rw [row_sum]
  simpa only [block,filter_filter,mem_compl] using
    filter_card_add_filter_neg_card_eq_card (s := A.filter fun e => e.1 ∈ X) (fun e => e.2 ∈ Y)

theorem reject_room (cut : Cut A r b) (X Y : Finset (Fin n)) :
    (block A X Y).card ≤ ∑ i ∈ X, slack A r i + ∑ j ∈ Y, b j := by
  have hs : ∑ i ∈ X, (row A i).card ≤ (∑ i ∈ X, slack A r i) + ∑ i ∈ X, r i := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => by unfold slack; omega
  have := cut X Y
  have := row_block A X Y
  omega

abbrev Ticket (n : ℕ) := (Σ _ : Fin n, ℕ) ⊕ (Σ _ : Fin n, ℕ)

def room (a : Fin n → ℕ) (X : Finset (Fin n)) : Finset (Σ _ : Fin n, ℕ) :=
  X.sigma fun i => range (a i)

def tickets (a b : Fin n → ℕ) (e : Fin n × Fin n) :=
  (room a {e.1}).disjSum (room b {e.2})

theorem room_card (a : Fin n → ℕ) (X : Finset (Fin n)) :
    (room a X).card = ∑ i ∈ X, a i := by simp [room,card_sigma]

theorem assignment (cut : Cut A r b) :
    ∃ f : Fin n × Fin n → Ticket n, Set.InjOn f ↑A ∧
      ∀ e ∈ A, f e ∈ tickets (slack A r) b e := by
  let a := slack A r
  let t := fun e : ↥A => tickets a b e.val
  have hall (s : Finset ↥A) : s.card ≤ (s.biUnion t).card := by
    let X := s.image fun e => e.val.1
    let Y := s.image fun e => e.val.2
    have hs : s.card ≤ (block A X Y).card :=
      card_le_card_of_injOn Subtype.val (fun e he => mem_filter.mpr
        ⟨e.property,mem_image_of_mem _ he,mem_image_of_mem _ he⟩) Subtype.val_injective.injOn
    apply (hs.trans (reject_room cut X Y)).trans
    rw [← room_card,← room_card,← card_disjSum]
    apply card_le_card
    intro u hu
    rcases mem_disjSum.mp hu with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
    · obtain ⟨hx,hk⟩ := mem_sigma.mp hv
      obtain ⟨e,he,heq⟩ := mem_image.mp hx
      exact mem_biUnion.mpr ⟨e,he,inl_mem_disjSum.mpr
        (mem_sigma.mpr ⟨mem_singleton.mpr heq.symm,hk⟩)⟩
    · obtain ⟨hy,hk⟩ := mem_sigma.mp hv
      obtain ⟨e,he,heq⟩ := mem_image.mp hy
      exact mem_biUnion.mpr ⟨e,he,inr_mem_disjSum.mpr
        (mem_sigma.mpr ⟨mem_singleton.mpr heq.symm,hk⟩)⟩
  obtain ⟨f,hf,ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let g := fun e : Fin n × Fin n => if h : e ∈ A then f ⟨e,h⟩ else Sum.inl ⟨e.1,0⟩
  refine ⟨g,?_,fun e he => by simpa only [g,dif_pos he] using ht ⟨e,he⟩⟩
  intro e he p hp eq
  simp only [g,dif_pos (show e ∈ A from he),dif_pos (show p ∈ A from hp)] at eq
  exact congrArg Subtype.val (hf eq)

end AKSChecks.Arcs
end
