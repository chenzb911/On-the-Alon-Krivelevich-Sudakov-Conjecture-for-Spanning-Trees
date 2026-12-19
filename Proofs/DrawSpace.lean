import LocalAvoid
import ArcGraph

/- Each undirected edge receives either a discard symbol or one of the
four possible colour and direction pairs. Unused coordinates are harmless. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw
open Sampling Paired.Seeds ProductLaw
variable {n : ℕ}

abbrev Ω (n : ℕ) := Sym2 (Fin n) → Fin 5

def dist (p : ℝ) (_ : Sym2 (Fin n)) (b : Fin 5) : ℝ := if b = 0 then 1 - 4*p else p
def prob (p : ℝ) (E : Ω n → Prop) := mass (dist p) E
def survive (S : Finset (Sym2 (Fin n))) (w : Ω n) := ∀ e ∈ S, w e ≠ 0

def code (red forward : Bool) : Fin 5 :=
  if red then if forward then 1 else 2 else if forward then 3 else 4

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def arcs (red : Bool) (w : Ω n) : Edges n :=
  univ.filter fun e => G.Adj e.1 e.2 ∧ w s(e.1,e.2) = code red (decide (e.1 < e.2))

def unionGraph (w : Ω n) : SimpleGraph (Fin n) where
  Adj i j := G.Adj i j ∧ w s(i,j) ≠ 0
  symm i j h := ⟨h.1.symm,by rw [Sym2.eq_swap]; exact h.2⟩
  loopless i h := h.1.ne rfl

theorem total_dist (p : ℝ) (i : Sym2 (Fin n)) : ∑ b, dist p i b = 1 := by
  simp [dist,Fin.sum_univ_succ]

theorem pos_dist {p : ℝ} (hp : 0 ≤ p) (hu : 4*p ≤ 1) (i : Sym2 (Fin n)) (b : Fin 5) :
    0 ≤ dist p i b := by unfold dist; split <;> linarith

theorem code_ne_zero (b d : Bool) : code b d ≠ 0 := by cases b <;> cases d <;> decide

theorem survive_reads (S : Finset (Sym2 (Fin n))) : Reads S (survive S) := by
  intro u v h
  apply propext
  exact forall_congr' fun e => forall_congr' fun he => by rw [h e he]

end AKSChecks.Arcs.Draw
end
