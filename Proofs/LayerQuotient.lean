import StagedSum
import SpliceTerms

/- Reindex the signed layer coefficient by its canonical quotients.
The indexing set consists of actual witnesses, with no multiplicity. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest
open Trees
variable {n : ℕ} {F R : Edges n} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]

theorem expansion_of_layers (tree : T.IsTree) (hF : F ⊆ edges T) (hr : R ∈ pieces F)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    GeometricExpansion G k F
      ((-1:ℂ)^((pieces F).card-1) / (n:ℂ)^(pieces F).card *
        (∑ f : ↥(vertices F) → Fin n,
          if ∀ A ∈ pieces F, Set.InjOn (extendLabel f) ↑(vertices A) then
            (Layers.count (Layers.clash (fun A => (vertices A).image (extendLabel f))) {R}
              ((pieces F).erase R) : ℂ) *
            ∏ e : ↥F, W G k (f (fstV e)) (f (sndV e)) else 0)) := by
  obtain ⟨s,z,hz,he⟩ := Staging.staged_sum hr G k
  refine ⟨R,hr,s,z,?_,congrArg (_ * ·) he⟩
  intro i hi
  obtain ⟨a,ha⟩ := hz i hi
  rw [ha]
  exact a.geometric tree hF G k

end AKSChecks.Sampling.Forest
end
