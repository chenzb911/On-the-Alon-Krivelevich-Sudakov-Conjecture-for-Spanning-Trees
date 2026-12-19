import DrawEvents
import DyadicBlocks
import CycleMoments

/- The two directional discrepancy events are tested on the same draw. -/
noncomputable section
namespace AKSChecks.Arcs.Draw
open Rings

def BothCuts {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (D C : ℝ) (w : Ω n) :=
  ∀ red, Cut (mat (arcs F red w)) D C ∧
    Cut (fun i j => mat (arcs F red w) j i) D C

def CutLaw : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (q D : ℝ),
    Prepared F q D → 100*D ≤ q → q ≤ 2*D^12 → 10^60 ≤ D →
    Included (D/q) (good F D) →
    prob (D/q) (fun w => good F D w ∧ ¬ BothCuts F D C w) ≤ prob (D/q) (good F D) / 8

end AKSChecks.Arcs.Draw
end
