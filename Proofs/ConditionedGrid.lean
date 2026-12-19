import LightHeavyGrid
import CycleRootBound
import Conditioning

/- The exceptional sets for the two colours have already been combined.
Intersect the two matrix bounds with all rooted cycle bounds. -/
noncomputable section
namespace AKSChecks.Arcs.Draw
open Rings
variable {n : ℕ} {q D C : ℝ} {F G : SimpleGraph (Fin n)} [DecidableRel F.Adj]

theorem norm_estimates (a : Prepared F q D) (hd : 1 ≤ D) (hc : 1 ≤ C)
    (hu : 4*(D/q) ≤ 1) (hg : Real.exp (-(n:ℝ)/50) ≤ prob (D/q) (good F D))
    (hcut : prob (D/q) (fun w => good F D w ∧ ¬ BothCuts F D C w) ≤ prob (D/q) (good F D) / 8) :
    prob (D/q) (fun w => good F D w ∧ ¬ NormEstimates F D (normConstant C) w) ≤
      prob (D/q) (good F D) / 4 := by
  have hp := div_nonneg a.dpos.le a.qpos.le
  have hl := (grid_tail a hd hu).trans (div_le_div_of_nonneg_right hg (by norm_num : (0:ℝ) ≤ 8))
  apply le_trans _ ((add_le_add hcut hl).trans (by linarith))
  apply Light.union_bound hp hu
  intro w hw
  by_cases h : BothCuts F D C w
  · exact .inr (fun e => hw.2 (grid_estimates a hd hc hw.1 h e))
  · exact .inl ⟨hw.1,h⟩

def sampleConstant (C : ℝ) := max cycleConstant (normConstant C)

theorem sampleConstant_ge (hc : 1 ≤ C) : 1 ≤ sampleConstant C := by
  apply le_trans _ (le_max_right _ _)
  unfold normConstant
  linarith

theorem draw_success (hsub : F ≤ G) (a : Prepared F q D) (hn : 3 ≤ n)
    (hq : 100*D ≤ q) (hu : q ≤ 2*D^12) (hd : 10^60 ≤ D)
    (hg : ∀ v, 31*q/32 ≤ (F.degree v:ℝ) ∧ (F.degree v:ℝ) ≤ 33*q/32)
    (hc : 1 ≤ C) (hcut : Included (D/q) (good F D) →
      prob (D/q) (fun w => good F D w ∧ ¬ BothCuts F D C w) ≤ prob (D/q) (good F D) / 8) :
    ∃ J R, PairSample G J R D (sampleConstant C) := by
  obtain ⟨hm,hi⟩ := conditioning F a hq hu hd hg
  have hpos := (Real.exp_pos _).trans_le hm
  have hp := div_nonneg a.dpos.le a.qpos.le
  have hD : 240 ≤ D := by linarith
  have h1 : 1 ≤ D := by linarith
  have hu' : 4*(D/q) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ a.qpos]
    linarith
  have hcm : 0 ≤ cycleConstant := by unfold cycleConstant; positivity
  have hnm : 0 ≤ normConstant C := by unfold normConstant; linarith
  exact pair_exists hsub h1 hcm hnm (le_max_left _ _) (le_max_right _ _) hp hu' hpos
    (fun _ h => good_degrees F h) (fun _ h => good_cycles F h)
    (rootcycles F a hn hD hu' _ hpos hi).le (norm_estimates a h1 hc hu' hm (hcut hi))

end AKSChecks.Arcs.Draw
end
