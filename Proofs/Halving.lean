import CycleKernels
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- Interface for a single sparsification step, in unnormalised scale. -/
noncomputable section
namespace AKSChecks.Arcs.Thin
open Paired

def Halving (C q₀ : ℝ) : Prop :=
  ∀ q : ℝ, q₀ ≤ q → ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
    (∀ v, (F.degree v:ℝ) ≤ 2*q) →
    ∃ H : SimpleGraph (Fin n), ∃ _ : DecidableRel H.Adj, H ≤ F ∧
      (∀ v, |(H.degree v:ℝ) - (F.degree v:ℝ)/2| ≤ q^(2/3:ℝ)) ∧
      ∀ f, sqMass (op (fun i j => H.adjMatrix ℝ i j - F.adjMatrix ℝ i j /2) f) ≤
        (C*q^(5/6:ℝ))^2 * sqMass f

end AKSChecks.Arcs.Thin
end
