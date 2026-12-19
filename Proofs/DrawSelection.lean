import ColourSample
import DrawDegrees
import CycleEvents

/- Combining cycle counts and the two operator estimates on the same
outcome of the conditioned product measure. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs
open Sampling Paired Kernels
variable {n D : ℕ} {c : ℝ} {A J R : Edges n} {r : Fin n → ℕ}

namespace Draw
open Routes
variable {F G : SimpleGraph (Fin n)} [DecidableRel F.Adj]
variable {p d a b : ℝ} {good : Ω n → Prop}

def NormEstimates (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (D c : ℝ) (w : Ω n) :=
  ∀ red, Close (arcs F red w) D (c*Real.sqrt D)

omit [DecidableRel F.Adj] in
theorem simultaneous {P Q : Ω n → Prop}
    (hp : 0 ≤ p) (hu : 4*p ≤ 1) (hg : 0 < prob p good)
    (hP : prob p (fun w => good w ∧ ¬ P w) ≤ prob p good / 4)
    (hQ : prob p (fun w => good w ∧ ¬ Q w) ≤ prob p good / 4) :
    ∃ w, good w ∧ P w ∧ Q w := by
  by_contra! h
  have hle : prob p (fun w => good w ∧ P w) ≤ prob p (fun w => good w ∧ ¬ Q w) :=
    ProductLaw.mono _ (pos_dist hp hu) (fun w hw => ⟨hw.1,h w hw.1 hw.2⟩)
  have hsplit : prob p good = prob p (fun w => good w ∧ P w) +
      prob p (fun w => good w ∧ ¬ P w) := ProductLaw.split _ _ _
  linarith only [hP,hQ,hle,hsplit,hg]

theorem choice_disjoint (w : Ω n) : Disjoint (arcs F true w) (arcs F false w) := by
  apply disjoint_left.mpr
  intro e he he'
  have hh := (mem_filter.mp he).2.2.symm.trans (mem_filter.mp he').2.2
  unfold code at hh
  split_ifs at hh <;> contradiction

theorem draw_pair (hsub : F ≤ G) (hd : 1 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hac : a ≤ c) (hbc : b ≤ c) {w : Ω n}
    (hdeg : ∀ v red out, 7*d/8 ≤ deg F w v red out ∧ deg F w v red out ≤ 9*d/8)
    (hgirth : ∀ y s, (cycles (unionGraph F w) y s).Nonempty → (n:ℝ) < (240*d)^s)
    (hcyc : CycleCounts F d a w) (hclose : NormEstimates F d b w) :
    PairSample G (arcs F true w) (arcs F false w) d c := by
  have hcolour (red : Bool) : Colour (arcs F red w) d c := by
    refine ⟨?_,?_,⟨?_,?_⟩,?_⟩
    · intro v
      rw [← deg_row]
      exact (hdeg v red true).1
    · intro v
      rw [← deg_col]
      exact (hdeg v red false).1
    · intro v
      rw [← deg_row]
      exact (hdeg v red true).2
    · intro v
      rw [← deg_col]
      exact (hdeg v red false).2
    · intro f
      exact (hclose red f).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hbc
          (Real.sqrt_nonneg d)) _) (sum_nonneg fun _ _ => sq_nonneg _))
  have hs := arcs_sub F w
  refine ⟨?_,arcs_oriented F w,choice_disjoint w,hcolour true,hcolour false,?_,?_⟩
  · intro e he
    exact hsub (hs (show (graph _ (arcs_oriented F w)).Adj e.1 e.2 from Or.inl he)).1
  · exact fun y s hy => hgirth y s (hy.mono (cycles_mono hs y s))
  · intro y s hy hn
    have hlog := Real.log_nonneg hd
    have hd' : 0 < d := by linarith
    exact (Nat.cast_le.mpr (card_le_card (cycles_mono hs y s))).trans
      ((hcyc y s hy hn).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ ha hac _) (by positivity)))

theorem pair_exists (hsub : F ≤ G) (hd : 1 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hac : a ≤ c) (hbc : b ≤ c)
    (hp : 0 ≤ p) (hu : 4*p ≤ 1) (hg : 0 < prob p good)
    (hdeg : ∀ w, good w → ∀ v red out, 7*d/8 ≤ deg F w v red out ∧ deg F w v red out ≤ 9*d/8)
    (hgirth : ∀ w, good w → ∀ y s, (cycles (unionGraph F w) y s).Nonempty → (n:ℝ) < (240*d)^s)
    (hcyc : prob p (fun w => good w ∧ ¬ CycleCounts F d a w) ≤ prob p good / 4)
    (hclose : prob p (fun w => good w ∧ ¬ NormEstimates F d b w) ≤ prob p good / 4) :
    ∃ J R : Edges n, PairSample G J R d c := by
  obtain ⟨w,hw,h₁,h₂⟩ := simultaneous hp hu hg hcyc hclose
  exact ⟨_,_,draw_pair hsub hd ha hb hac hbc (hdeg w hw) (hgirth w hw) h₁ h₂⟩

end Draw

end AKSChecks.Arcs
end

