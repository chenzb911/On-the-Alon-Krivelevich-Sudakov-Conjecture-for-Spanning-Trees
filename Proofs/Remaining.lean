import OneWitness

/- Reduction to the multiblock identity proved in ManyWitnesses.lean
and the sampling assertion proved in SpanningTrees.lean. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Reduction
open Trees Arcs Sampling Sampling.Forest

def MultipleBlocks : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    H.IsRegularOfDegree k → ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], T.IsTree →
    ∀ F ⊆ edges T, 2 ≤ (pieces F).card →
      GeometricExpansion H k F (cumulant (edges T) (moment H k) F)

theorem connected_or_many {n : ℕ} {F : Edges n} (hf : F.Nonempty) :
    full F ∨ 2 ≤ (pieces F).card := by
  have hp := count_pos hf
  by_cases h : 2 ≤ (pieces F).card
  · exact .inr h
  obtain ⟨A,ha⟩ := card_eq_one.mp (show (pieces F).card = 1 by omega)
  have hi := join F
  rw [ha,singleton_biUnion,id] at hi
  subst A
  have hm : F ∈ pieces F := by rw [ha]; exact mem_singleton_self _
  obtain ⟨x,hx,he⟩ := mem_image.mp hm
  exact .inl (he ▸ part_full hx)

theorem all_witnesses (h : MultipleBlocks) : WitnessExpansion := by
  intro n k hn hk H hdec reg T tdec tree ρ _ _ F hF hf
  obtain hconn|hm := connected_or_many hf
  · exact Forest.specialize (one_witness tree (mem_powerset.mp hF) hconn H k _) ρ
  · exact Forest.specialize (h n k hn hk H reg T tree F (mem_powerset.mp hF) hm) ρ

theorem connected_estimate {n k : ℕ} {G T : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [DecidableRel T.Adj] {δ C D : ℝ} {F : Edges n} (host : Routes.Host G k δ C D)
    (h1 : 3*δ ≤ 1) (tree : T.IsTree) (hF : F ⊆ edges T) (hf : full F) :
    ‖moment G k F‖ ≤ (Forest.factor C * Real.sqrt (3*δ))^F.card * weight F := by
  have h := estimate host h1 hf.1 (Forest.specialize (one_witness tree hF hf G k (edges T)) (3*δ))
  simpa [full_cumulant _ _ hf,single hf] using h

theorem from_sampling_and_multiple_blocks
    (sample : SamplingLemma) (blocks : MultipleBlocks) : MainStatement :=
  from_sampling_and_witnesses sample (all_witnesses blocks)

end AKSChecks.Reduction
end
