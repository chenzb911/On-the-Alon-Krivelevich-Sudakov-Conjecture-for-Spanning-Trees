import PreRegular
import ConditionedGrid
import ManyWitnesses

/- This reduction isolates precisely the one-step halving theorem and
the simultaneous cut estimate. All scale choices are absolute. -/
noncomputable section
namespace AKSChecks.Arcs
open Thin Draw

theorem pair_sampling (half : ∃ C q₀ : ℝ, 1 ≤ C ∧ Halving C q₀) (cuts : CutLaw) :
    PairSamplingLemma := by
  obtain ⟨C,q₀,hc,hh⟩ := half
  obtain ⟨B,hb,hcut⟩ := cuts
  let t := max (max (3200*C) q₀) (10^60:ℝ)
  refine ⟨sampleConstant B,⌈t⌉₊,sampleConstant_ge hb,?_⟩
  intro n D d hn h₀ h4 hdeg G _ hr hs
  have ht : t ≤ (D:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr h₀)
  obtain ⟨hD,hd⟩ := max_le_iff.mp ht
  have h3 : 3 ≤ n := by
    have hlt := G.degree_lt_card_verts ⟨0,hn⟩
    rw [hr _,Fintype.card_fin] at hlt
    omega
  have hdeg' : 100*(D:ℝ) ≤ d := by exact_mod_cast hdeg
  obtain ⟨F,q,_,hsub,a,hq,hu,hg⟩ := prepare_regular G hc hh hD hn hr hdeg' hs
  exact draw_success hsub a h3 hq hu hd hg hb (hcut n F q D a hq hu hd)

theorem sampling_of_halving_and_cuts (half : ∃ C q₀ : ℝ, 1 ≤ C ∧ Halving C q₀)
    (cuts : CutLaw) : SamplingLemma := sampling_of_pair (pair_sampling half cuts)

end AKSChecks.Arcs

namespace AKSChecks.Reduction
open Arcs Arcs.Thin Arcs.Draw Trees

theorem from_halving_and_cuts (half : ∃ C q₀ : ℝ, 1 ≤ C ∧ Halving C q₀)
    (cuts : CutLaw) : MainStatement := from_sampling (sampling_of_halving_and_cuts half cuts)

end AKSChecks.Reduction
end
