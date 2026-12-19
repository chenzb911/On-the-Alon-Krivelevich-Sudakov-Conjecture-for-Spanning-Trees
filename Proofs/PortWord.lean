import Radial

/- Edge colours on the regular tree. The same colour at the two ends
of an edge traverses it in opposite directions. A common initial lift
does not affect equality of two terminal lifts. -/
open Finset
noncomputable section
namespace AKSChecks.Ports
variable {A : Type*} [DecidableEq A]

def clean : List A → Prop
  | [] => True
  | a::w => w.head? ≠ some a ∧ clean w

def hop (c : A) (w : List A) := if w.head? = some c then w.tail else c::w

omit [DecidableEq A] in
theorem decons {w : List A} {c : A} (h : w.head? = some c) : w = c :: w.tail := by
  cases w <;> simp_all

theorem hop_clean (c : A) (w : List A) (h : clean w) : clean (hop c w) := by
  unfold hop
  split
  next he => exact ((show clean (c::w.tail) from (decons he) ▸ h)).2
  next he => exact ⟨he,h⟩

theorem twice (c : A) (w : List A) (h : clean w) : hop c (hop c w) = w := by
  by_cases he : w.head? = some c
  · have hm := decons he
    have hk : clean (c::w.tail) := by rw [← hm]; exact h
    rw [hop.eq_def c w,if_pos he,hop,if_neg hk.1,← hm]
  simp [hop,he]

def run : List A → List A → List A
  | [], w => w
  | c::l, w => hop c (run l w)

theorem run_clean (a w : List A) (h : clean w) : clean (run a w) := by
  induction a with
  | nil => exact h
  | cons c a ih => exact hop_clean _ _ ih

theorem normal (w : List A) (h : clean w) : run w [] = w := by
  induction w with
  | nil => rfl
  | cons c a ih => rw [run,ih h.2,hop,if_neg h.1]

theorem right_hop (a : List A) (c : A) (w : List A) (h : clean w) :
    run (hop c a) w = hop c (run a w) := by
  by_cases he : a.head? = some c
  · have hm := decons he
    rw [hop.eq_def c a,if_pos he]
    conv_rhs => rw [hm,run,twice _ _ (run_clean _ _ h)]
  rw [hop.eq_def c a,if_neg he,run]

theorem run_append (x y z : List A) : run (x++y) z = run x (run y z) := by
  induction x with
  | nil => rfl
  | cons c x ih => rw [List.cons_append,run,ih,run]

theorem inverse_run (w : List A) : run w (run w.reverse []) = [] := by
  have aux (v y : List A) (hy : clean y) : run v (run v.reverse y) = y := by
    induction v generalizing y with
    | nil => rfl
    | cons c v ih =>
      rw [List.reverse_cons,run_append,run,ih _ (run_clean _ _ hy)]
      exact twice _ _ hy
  exact aux w [] trivial

theorem right_cancel (w : List A) {l m : List A} (hl : clean l) (hm : clean m)
    (h : run l w = run m w) : l = m := by
  have assoc (x y z : List A) (hz : clean z) : run (run x y) z = run x (run y z) := by
    induction x with
    | nil => rfl
    | cons c x ih => rw [run,right_hop _ _ _ hz,ih,run]
  have he := congrArg (fun u => run u (run w.reverse [])) h
  have hv : clean (run w.reverse []) := run_clean _ _ trivial
  simpa only [assoc _ _ _ hv,inverse_run,normal _ hl,normal _ hm] using he

def move : Option A → List A → List A
  | none, w => w
  | some c, w => hop c w

theorem move_clean (c : Option A) (w : List A) (h : clean w) : clean (move c w) := by
  cases c with
  | none => exact h
  | some => exact hop_clean _ _ h

theorem move_run (c : Option A) (v w : List A) (h : clean w) :
    run (move c v) w = move c (run v w) := by
  cases c with
  | none => rfl
  | some => exact right_hop _ _ _ h

end AKSChecks.Ports
end
