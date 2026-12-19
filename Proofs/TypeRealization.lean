import FiniteTypes

/- Identify the positions in the constructed descriptions with the
original children. The position and layer indices are preserved. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Messages.OrderedTree
open Data Eliminate
variable {V E : Type} [Fintype V] [DecidableEq V] {q : Eliminate.Tree V} {l : Layout V E}
  (a : OrderedTree q l) {n : ℕ} (W : Fin n → Fin n → ℂ) (ρ : ℝ)

abbrev locations (t : Signature) := Σ i : Fin (t.width + 1), Fin (t.kids i).length

def castPos (u : V) : locations (a.code u) ≃ Places l a.len u :=
  Equiv.sigmaCongr (finCongr (congrArg (· + 1) (a.spec u).2.1)) fun i =>
    finCongr (by
      have hi : i.val ≤ l.width u := by rw [← (a.spec u).2.1]; exact Nat.le_of_lt_succ i.isLt
      rw [a.list_eq u i hi,List.length_ofFn]
      rfl)

theorem at_position (u : V) (s : locations (a.code u)) :
    ((a.code u).kids s.1).get s.2 =
      ⟨a.ht (a.order u (a.castPos u s)).val,a.code (a.order u (a.castPos u s)).val⟩ := by
  obtain ⟨i,j⟩ := s
  have hi : i.val ≤ l.width u := by rw [← (a.spec u).2.1]; exact Nat.le_of_lt_succ i.isLt
  let b : Fin (a.len u i) := ⟨j.val,by
    have h := j.isLt
    simpa only [a.list_eq u i hi,List.length_ofFn] using h⟩
  have hh : ((a.code u).kids i).get j = ⟨a.ht (a.child u i hi b),a.code (a.child u i hi b)⟩ := by
    rw [List.get_eq_getElem]
    simp only [a.list_eq u i hi,List.getElem_ofFn]
    rfl
  exact hh

def realize : Realizes q l (a.types W ρ) where
  kind := a.code
  inc := a.inc
  ht := a.ht
  pos := a.pos
  vertex := a.vertex
  eligible := a.belongs W ρ
  sites := by
    intro u
    change l.sites u = doubled (a.code u).lo (a.code u).width (a.code u).mark
    rw [(a.spec u).1,(a.spec u).2.1,(a.spec u).2.2]
    rfl
  nonroot := a.nonroot
  inj := a.inj
  onto := a.onto
  par := a.par
  layer := a.layer
  height := a.height
  position := a.position
  slot := fun u => (a.castPos u).trans (a.order u)
  indexed := by
    intro u s
    have h := a.indexed u (a.castPos u s)
    refine ⟨?_,h.2.1,a.at_position u s⟩
    change a.inc (a.order u (a.castPos u s)).val = (a.code u).lo + s.1.val
    rw [(a.spec u).1]
    exact h.1

theorem same_mass : (a.realize W ρ).mass = ∑ u, (l.width u + 1) :=
  sum_congr rfl fun u _ => congrArg (· + 1) (a.spec u).2.1

theorem same_layers : (a.realize W ρ).layers = intervals l := by
  funext u
  change Icc (a.code u).lo ((a.code u).lo + (a.code u).width) = _
  rw [(a.spec u).1,(a.spec u).2.1]
  rfl

theorem same_density (j : ℤ) : (a.data W ρ).u j =
    Profile.smooth (a.realize W ρ).support (a.realize W ρ).count j / n := by
  unfold Realizes.support Realizes.count
  rw [a.same_layers W ρ]
  rfl

end AKSChecks.Messages.OrderedTree
end
