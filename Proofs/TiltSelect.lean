import TiltRoot
import TiltAllCuts
import LightHeavyGrid

/- Select one outcome satisfying all three tests under the same law.
The light-pair estimate alone is transferred from the product measure. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Tilt
open Draw Paired.Seeds
variable {n : ℕ}

open Rings
variable {F : SimpleGraph (Fin n)} [DecidableRel F.Adj] {q D : ℝ} {μ : Measure n}

theorem union_two (hn : ∀ w, 0 ≤ μ w) (A B E : Ω n → Prop)
    (h : ∀ w, E w → A w ∨ B w) : mass μ E ≤ mass μ A + mass μ B := by
  simp only [mass,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have hw := hn w
  by_cases he : E w
  · rcases h w he with ha|hb
    · rw [if_pos he,if_pos ha]
      split <;> linarith
    · rw [if_pos he,if_pos hb]
      split <;> linarith
  rw [if_neg he]
  exact add_nonneg (by split <;> linarith) (by split <;> linarith)

theorem select_three (hn : ∀ w, 0 ≤ μ w) (hp : 0 < mass μ (live μ))
    (A B C : Ω n → Prop)
    (ha : mass μ (fun w => live μ w ∧ ¬ A w) ≤ mass μ (live μ) / 4)
    (hb : mass μ (fun w => live μ w ∧ ¬ B w) ≤ mass μ (live μ) / 8)
    (hc : mass μ (fun w => ¬ C w) ≤ mass μ (live μ) / 8) :
    ∃ w, live μ w ∧ A w ∧ B w ∧ C w := by
  by_contra! h
  have h₁ := union_two hn (fun w => live μ w ∧ ¬ A w)
    (fun w => live μ w ∧ ¬ B w) (fun w => live μ w ∧ ¬ (A w ∧ B w)) (by tauto)
  have h₂ := union_two hn (fun w => live μ w ∧ ¬ (A w ∧ B w)) (fun w => ¬ C w)
    (live μ) (by
      intro w hw
      by_cases hab : A w ∧ B w
      · exact Or.inr (h w hw hab.1 hab.2)
      · exact Or.inl ⟨hw,hab⟩)
  linarith

theorem light_cost (a : Setup F q D) (hd : 1 ≤ D) :
    mass (law F (D/q) D) (fun w => ¬ LightTests F (D/q) D w) ≤
      mass (law F (D/q) D) (live (law F (D/q) D)) / 8 := by
  rw [a.law_mass]
  apply le_trans _ ((grid_tail_strong a.prep hd a.rate.hi).trans
    (div_le_div_of_nonneg_right (a.mass univ (Subset.refl _)) (by norm_num)))
  simp only [mass,prob,ProductLaw.mass,sum_filter]
  apply sum_le_sum
  intro w _
  split
  · exact mul_le_of_le_one_right (prod_nonneg fun i _ => pos_dist a.rate.lo a.rate.hi i (w i))
      (weight_le _ _ _ _ _)
  · exact le_rfl

theorem select (a : Setup F q D) (hn : 3 ≤ n) (hd : 240 ≤ D) (hq : 4 ≤ q) :
    ∃ w, live (law F (D/q) D) w ∧ CycleCounts F D cycleConstant (trim w) ∧
      BothCuts F D cutConstant (trim w) ∧ LightTests F (D/q) D w := by
  have hd' : 1 ≤ D := by linarith
  exact select_three a.law_nn a.bound.pos
    (fun w => CycleCounts F D cycleConstant (trim w)) (fun w => BothCuts F D cutConstant (trim w))
    (LightTests F (D/q) D) (Tilt.rootcycles F a.prep hn hd a.bound).le
    (cuts a hd' hq) (light_cost a hd')

theorem deg_close (a : Setup F q D) {w : Ω n} (hw : live (law F (D/q) D) w)
    (v : Fin n) (out : Bool) : |deg F w v true out - D| ≤ 100 * Real.sqrt D := by
  have hf : 0 < factor F D v w := by
    by_contra! h
    have he := le_antisymm h (factor_nn F D v w)
    unfold live law at hw
    rw [weight_split F D univ _ v,selected,if_pos (mem_univ _),he,zero_mul,mul_zero] at hw
    exact (lt_irrefl _ hw)
  have hd := a.prep.dpos
  have hl : loss F D v w < 1 := by
    unfold factor at hf
    exact sub_pos.mp ((lt_max_iff.mp hf).resolve_left (lt_irrefl _))
  unfold loss at hl
  rw [div_lt_iff₀ (by positivity),one_mul] at hl
  cases out
  · exact (le_add_of_nonneg_left (abs_nonneg _)).trans hl.le
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans hl.le

end AKSChecks.Arcs.Tilt
end
