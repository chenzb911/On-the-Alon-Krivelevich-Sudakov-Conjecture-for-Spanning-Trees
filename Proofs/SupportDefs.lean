import Routes

/- Connectivity is expressed by the cuts of the induced subgraph. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Support
variable {n : ℕ} (G : SimpleGraph (Fin n))

def Joined (S : Finset (Fin n)) : Prop :=
  ∀ T ⊆ S, T.Nonempty → T ≠ S → ∃ i ∈ T, ∃ j ∈ S \ T, G.Adj i j

def sets (v : Fin n) (m : ℕ) :=
  ((univ : Finset (Fin n)).powersetCard m).filter fun S => v ∈ S ∧ Joined G S

end AKSChecks.Arcs.Support
end
