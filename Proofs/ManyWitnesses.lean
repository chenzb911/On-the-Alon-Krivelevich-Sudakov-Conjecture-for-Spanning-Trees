import ActualCumulant
import LayerQuotient
import Remaining

/- The actual cumulant of a nonempty subforest. The formula uses neither
a putative estimate nor an assumed decomposition into quotient terms. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest
open Trees Blocks
variable {n : ℕ} {F R : Edges n} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]

theorem layer_formula (tree : T.IsTree) (hF : F ⊆ edges T) (hr : R ∈ pieces F)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    cumulant (edges T) (moment G k) F =
      (-1:ℂ)^((pieces F).card-1) / (n:ℂ)^(pieces F).card *
        (∑ f : ↥(vertices F) → Fin n,
          if ∀ A ∈ pieces F, Set.InjOn (extendLabel f) ↑(vertices A) then
            (Layers.count (Layers.clash (fun A => (vertices A).image (extendLabel f))) {R}
              ((pieces F).erase R) : ℂ) *
            ∏ e : ↥F, W G k (f (fstV e)) (f (sndV e)) else 0) := by
  have hn : 0 < n := by
    obtain ⟨x⟩ := tree.isConnected.nonempty
    exact Nat.zero_lt_of_lt x.isLt
  have hn' : (n:ℂ)^F.card ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne')
  have hscale : (n:ℂ)^F.card / (n:ℂ)^(vertices F).card = 1/(n:ℂ)^(pieces F).card := by
    rw [forest_size tree hF,pow_add]
    rw [← div_div,div_self hn']
  rw [layer_integral G k hF hr,integral,hscale,mul_sum,mul_sum]
  apply sum_congr rfl
  intro f _
  rw [linked,gate,insert_erase hr,Layers.weight,card_erase_of_mem hr,raw_eq]
  unfold each maps
  split_ifs <;> ring

theorem actual_expansion (tree : T.IsTree) (hF : F ⊆ edges T) (hf : F.Nonempty)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    GeometricExpansion G k F (cumulant (edges T) (moment G k) F) := by
  obtain ⟨R,hr⟩ := card_pos.mp (count_pos hf)
  rw [layer_formula tree hF hr G k]
  exact expansion_of_layers tree hF hr G k

end AKSChecks.Sampling.Forest

namespace AKSChecks.Reduction
open Trees Arcs Sampling Sampling.Forest

theorem multiple_blocks : MultipleBlocks := by
  intro n k _ _ H _ _ T _ tree F hF hs
  have hf : F.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hs
    simp [pieces,vertices] at hs
  exact actual_expansion tree hF hf H k

theorem witness_expansion : WitnessExpansion := all_witnesses multiple_blocks

theorem from_sampling (sample : SamplingLemma) : MainStatement :=
  from_sampling_and_multiple_blocks sample multiple_blocks

end AKSChecks.Reduction
end
