import SpliceIntervals

/- The admissible original assignments descend uniquely to the quotient.
The only marks are at first occurrences; a forbidden predecessor either
has an overlapping interval or ends immediately before that mark. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest.Splices
open Messages
variable {n : ℕ} {F : Edges n} (a : Splices F)

def pull (g : ↥a.bases → Fin n) (x : ↥(vertices F)) := g (a.point x)

def descend (f : ↥(vertices F) → Fin n) (v : ↥a.bases) := f ⟨v.val,a.first_mem v⟩

theorem recover (g : ↥a.bases → Fin n) : a.descend (a.pull g) = g := by
  funext v
  exact congrArg g (Subtype.ext (a.fixed v))

theorem along {f : Fin n → Fin n} (h : a.Valid f) (x : Fin n) : f (a.rep x) = f x := by
  by_cases hx : x ∈ a.chosen
  · rw [a.linked hx]
    exact (along h (a.partner x)).trans (h.1 x hx).symm
  · rw [a.free hx]
termination_by a.level x
decreasing_by exact a.down hx

theorem extend_at {f : ↥(vertices F) → Fin n} (x : ↥(vertices F)) :
    extendLabel f x.val = f x := by simp [extendLabel,x.property]

theorem inverse {f : ↥(vertices F) → Fin n} (h : a.Valid (extendLabel f)) :
    a.pull (a.descend f) = f := by
  funext x
  let y : ↥(vertices F) := ⟨(a.point x).val,a.first_mem (a.point x)⟩
  change f y = f x
  rw [← extend_at (f:=f) y,← extend_at (f:=f) x]
  exact a.along h x.val

theorem pull_eq (g : ↥a.bases → Fin n) {x : Fin n} (hx : x ∈ vertices F) :
    extendLabel (a.pull g) x = g (a.point ⟨x,hx⟩) := extend_at ⟨x,hx⟩

theorem pull_rep (g : ↥a.bases → Fin n) {x : Fin n} (hx : x ∈ vertices F)
    {u : ↥a.bases} (he : a.rep x = u.val) : extendLabel (a.pull g) x = g u := by
  rw [a.pull_eq g hx]
  exact congrArg g (Subtype.ext he)

namespace Frame
variable {a} (z : a.Frame)

theorem conflict (u v : ↥a.bases) :
    z.intervals.layout.forbidden u v ↔
      (a.level u.val ≤ a.high v ∧ a.level v.val ≤ a.high u) ∨
      (a.high u + 1 = a.level v.val ∧ a.mark v.val = true) ∨
      (a.high v + 1 = a.level u.val ∧ a.mark u.val = true) := by
  unfold Layout.forbidden
  simp only [IntervalTree.layout,intervals]
  have ht (x : ↥a.bases) : (a.level x.val:ℤ) + (↑(a.high x - a.level x.val) : ℤ) = a.high x := by
    have := a.range_nonempty x
    omega
  rw [ht,ht]
  simp only [Int.ofNat_le]
  have add (x y : ℕ) : ((x : ℤ) + 1 = ↑y) ↔ x+1 = y := by omega
  rw [add,add]

theorem valid_of_legal {g : ↥a.bases → Fin n} (h : z.intervals.layout.Legal g) :
    a.Valid (extendLabel (a.pull g)) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rw [a.pull_eq g (a.source hx),a.pull_eq g (a.target x hx)]
    exact congrArg g (Subtype.ext (a.linked hx))
  · intro x hx y hy hl he
    let u := a.point ⟨x,hx⟩
    let v := a.point ⟨y,hy⟩
    rw [a.pull_eq g hx,a.pull_eq g hy] at he
    have hu : a.level u.val ≤ a.level x := a.earlier x
    have hv : a.level v.val ≤ a.level y := a.earlier y
    have hu' := a.high_le u x hx rfl
    have hv' := a.high_le v y hy rfl
    have hf := (z.conflict u v).mpr (.inl (by omega))
    exact a.layer_inj x y (congrArg (fun z : ↥a.bases => z.val) (h u v hf he)) hl
  · intro x hx y hy hl hm he
    let u := a.point ⟨x,hx⟩
    let v := a.point ⟨y,hy⟩
    rw [a.pull_eq g hx,a.pull_eq g hy] at he
    have hu : a.level u.val ≤ a.level x := a.earlier x
    have hu' := a.high_le u x hx rfl
    have hv : v.val = y := a.free (fun hch => Bool.false_ne_true ((a.unmarked y hch).symm.trans hm))
    have hv' := a.range_nonempty v
    rw [hv] at hv'
    have hf : z.intervals.layout.forbidden u v := by
      rw [z.conflict,hv]
      by_cases hl' : a.high u + 1 = a.level y
      · exact .inr (.inl ⟨hl',hm⟩)
      · exact .inl (by omega)
    have heq := h u v hf he
    rw [heq,hv] at hu
    omega

theorem overlap {g : ↥a.bases → Fin n} (h : a.Valid (extendLabel (a.pull g)))
    (u v : ↥a.bases) (he : g u = g v) (hu : a.level u.val ≤ a.high v)
    (hv : a.level v.val ≤ a.high u) : u = v := by
  let i : ℤ := max (a.level u.val) (a.level v.val)
  have hx := a.range_nonempty u
  have hy := a.range_nonempty v
  obtain ⟨x,hx',hr,hi⟩ := (a.occurs_iff u i).mpr (by dsimp [i]; omega)
  obtain ⟨y,hy',hr',hj⟩ := (a.occurs_iff v i).mpr (by dsimp [i]; omega)
  have eq : x = y := h.2.1 x hx' y hy' (by omega)
    (by rw [a.pull_rep g hx' hr,a.pull_rep g hy' hr']; exact he)
  exact Subtype.ext (hr.symm.trans ((congrArg a.rep eq).trans hr'))

theorem consecutive {g : ↥a.bases → Fin n} (h : a.Valid (extendLabel (a.pull g)))
    (u v : ↥a.bases) (he : g u = g v) (hl : a.high u + 1 = a.level v.val)
    (hm : a.mark v.val = true) : False := by
  obtain ⟨x,hx,hr,hi⟩ := a.top u
  apply h.2.2 x hx v.val (a.first_mem v) (by omega) hm
  rw [a.pull_rep g hx hr,a.pull_rep g (a.first_mem v) (a.fixed v)]
  exact he

theorem legal_of_valid {g : ↥a.bases → Fin n} (h : a.Valid (extendLabel (a.pull g))) :
    z.intervals.layout.Legal g := by
  intro u v hf he
  rcases (z.conflict u v).mp hf with hh|hh|hh
  · exact overlap h u v he hh.1 hh.2
  · exact (consecutive h u v he hh.1 hh.2).elim
  · exact (consecutive h v u he.symm hh.1 hh.2).elim

end Frame
end AKSChecks.Sampling.Forest.Splices
end
