import SwitchLaw

/- Recenter a lifted walk at an arbitrary (random) lift. The reduced
sequence of ports gives a state in the finite ball used for the return
estimate. -/
open Finset
noncomputable section
namespace AKSChecks.Ports
open Routes Paired Paired.Fork Kernels
variable {n d T : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
 
structure Cover (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) where
  read : Lift n d → Fin n
  inj : ∀ z, Function.Injective (fun c => read (jump z c))
  adj : ∀ z c, G.Adj (read (jump z (some c))) (read z)
  transition : ∀ z x, (∑ b : Seed n d, if read (jump z b.2) = x then weight b else 0) =
    prob G d (read z) x

def cover (reg : G.IsRegularOfDegree d) (hn : 0 < n) : Cover G d where
  read := proj reg
  inj := unique_colour reg
  adj := by
    intro z c
    rw [hop_proj]
    exact ((G.mem_neighborFinset _ _).mp ((chart reg z.1 z.2).port c).property).symm
  transition := step_mass reg hn

variable (reg : Cover G d) (z : Lift n d)

def route : List (Fin d) → List (Fin n)
  | [] => []
  | i :: l => reg.read (shift (i :: l) z) :: route l

theorem route_tip (l : List (Fin d)) :
    tip (reg.read z) (route reg z l) = reg.read (shift l z) := by cases l <;> rfl

theorem route_length (l : List (Fin d)) : (route reg z l).length = l.length := by
  induction l <;> simp_all [route]

theorem forward (l : List (Fin d)) (c : Fin d) :
    shift (c::l) z = jump (shift l z) (some c) := rfl

theorem return_port (hz : clean z.2) (l : List (Fin d)) (c : Fin d) :
    jump (shift (c::l) z) (some c) = shift l z := by
  simp only [shift,run,jump,move,twice c _ (run_clean l _ hz)]

theorem route_adj (l : List (Fin d)) (c : Fin d) :
    G.Adj (reg.read (shift (c::l) z)) (reg.read (shift l z)) := by
  exact reg.adj (shift l z) c

theorem avoids (hz : clean z.2) (l : List (Fin d)) (c : Fin d)
    (hc : l.head? ≠ some c) :
    route reg z l = [] ∨ reg.read (shift (c::l) z) ≠ tip (reg.read z) (route reg z l).tail := by
  cases l with
  | nil => exact .inl rfl
  | cons i l =>
    right
    simp only [route,List.tail_cons,route_tip]
    intro he
    apply hc
    apply reg.inj (shift (i::l) z)
    simp only [List.head?_cons,return_port z hz]
    exact he.symm

theorem route_valid (hz : clean z.2) (l : List (Fin d)) (hl : clean l) :
    trace G (reg.read z) (route reg z l) ∧ straight (reg.read z) (route reg z l) := by
  induction l with
  | nil => exact ⟨trivial,trivial⟩
  | cons i l ih =>
    obtain ⟨ht,hs⟩ := ih hl.2
    rw [route,trace,straight,route_tip]
    exact ⟨⟨route_adj reg z l i,ht⟩,avoids reg z hz l i hl.1,hs⟩

theorem route_inj {l m : List (Fin d)} (h : route reg z l = route reg z m) : l = m := by
  induction l generalizing m with
  | nil => cases m <;> simp_all [route]
  | cons i l ih =>
    cases m with
    | nil => simp [route] at h
    | cons j m =>
      obtain ⟨he,ht⟩ := List.cons.inj h
      obtain rfl := ih ht
      have eq : some i = some j := reg.inj (shift l z) he
      rw [Option.some.inj eq]

theorem route_move (hz : clean z.2) (l : List (Fin d)) (c : Option (Fin d)) :
    route reg z (move c l) =
      advance (reg.read z) (route reg z l) (reg.read (jump (shift l z) c)) := by
  cases c with
  | none => simp only [advance,route_tip,jump,move,Prod.mk.eta,if_true]
  | some c =>
    simp only [move,hop]
    split
    next hh =>
      obtain h := decons hh
      generalize l.tail = m at h ⊢
      rw [h,return_port z hz m c,route,advance,tip,if_neg (route_adj reg z m c).ne.symm]
      rw [if_pos ⟨List.cons_ne_nil _ _,(route_tip reg z m).symm⟩]
      rfl
    next hh =>
      have hb := avoids reg z hz l c hh
      rw [route,advance,route_tip,← forward,if_neg (route_adj reg z l c).ne]
      exact (if_neg (fun p => (hb.resolve_left p.1) p.2)).symm

theorem jump_route (hz : clean z.2) (l : List (Fin d))
    (x : State (reg.read z) G T) :
    (∑ b : Seed n d, if route reg z (move b.2 l) = x.val then weight b else 0) =
      if advance (reg.read z) (route reg z l) (π x) = x.val
      then prob G d (π x) (reg.read (shift l z)) else 0 := by
  have hh (c : Option (Fin d)) : route reg z (move c l) = x.val ↔
      advance (reg.read z) (route reg z l) (π x) = x.val ∧ reg.read (jump (shift l z) c) = π x := by
    rw [route_move reg z hz]
    constructor
    · intro h
      have he := (step_tip _ _ _).symm.trans (congrArg (tip (reg.read z)) h)
      exact ⟨by rw [← show _ = π x from he]; exact h,he⟩
    · rintro ⟨h,he⟩; rw [he,h]
  simp only [hh]
  split
  next h => simp only [h,true_and,reg.transition,symmetry_prob d (π x)]
  next h => simp [h]

end AKSChecks.Ports
end
