import TiltMass
import CycleRootBound

/- The cycle moment argument under a finite measure on the trials.
Only the joint inclusion estimate is used. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Tilt
open Draw Paired.Seeds
variable {n : ℕ}

open Routes Rings
abbrev Measure (n : ℕ) := Ω n → ℝ
def mass (μ : Measure n) (E : Ω n → Prop) := ∑ w ∈ univ.filter E, μ w
def live (μ : Measure n) (w : Ω n) := 0 < μ w

structure Bound (p : ℝ) (μ : Measure n) : Prop where
  nn : ∀ w, 0 ≤ μ w
  pos : 0 < mass μ (live μ)
  includeEdges : ∀ S : Finset (Edge n), mass μ (fun w => live μ w ∧ kept S w) ≤
    (8*p)^S.card * mass μ (live μ)

variable {p q D : ℝ} {μ : Measure n}

theorem union_mass {I : Type*} (hw : ∀ w, 0 ≤ μ w) (S : Finset I)
    (A : Ω n → Prop) (E : I → Ω n → Prop)
    (hs : ∀ w, A w → ∃ i ∈ S, E i w) :
    mass μ A ≤ ∑ i ∈ S, mass μ (E i) := by
  simp only [mass,sum_filter]
  rw [sum_comm (s := S)]
  apply sum_le_sum
  intro w _
  have he (i : I) (_ : i ∈ S) : 0 ≤ if E i w then μ w else 0 := by
    split
    · exact hw w
    · exact le_rfl
  split
  next h =>
    obtain ⟨i,hi,h'⟩ := hs w h
    exact (if_pos h').symm.le.trans (single_le_sum he hi)
  next => exact sum_nonneg he


def law (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p D : ℝ) (w : Ω n) :=
  wt (Draw.dist p) w * weight G D univ (cyclesAt G D) w

theorem restrict_live (hw : ∀ w, 0 ≤ μ w) (E : Ω n → Prop) :
    mass μ (fun w => live μ w ∧ E w) = mass μ E := by
  simp only [mass,sum_filter]
  apply sum_congr rfl
  intro w _
  by_cases h : live μ w
  · simp [h]
  · have hz : μ w = 0 := le_antisymm (le_of_not_gt h) (hw w)
    simp [hz]

theorem Setup.law_nn {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (a : Setup G q D)
    (w : Ω n) : 0 ≤ law G (D/q) D w :=
  mul_nonneg (prod_nonneg fun i _ => pos_dist a.rate.lo a.rate.hi i (w i)) (weight_nn _ _ _ _ _)

theorem Setup.law_mass {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (a : Setup G q D) :
    Tilt.mass (law G (D/q) D) (live (law G (D/q) D)) = Z G D (D/q) univ (cyclesAt G D) := by
  simpa [Tilt.mass,law,Z,avg] using restrict_live a.law_nn (fun _ => True)

theorem Setup.bound {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (a : Setup G q D) :
    Bound (D/q) (law G (D/q) D) := by
  refine ⟨a.law_nn,?_,?_⟩
  · rw [a.law_mass]
    exact (Real.exp_pos _).trans_le (a.mass univ (Subset.refl _))
  intro S
  rw [a.law_mass,restrict_live a.law_nn (kept S)]
  apply le_trans _ (edges a.rate (a.stable univ) (Subset.refl _) S)
  simp only [Tilt.mass,avg,law,sum_filter]
  apply sum_le_sum
  intro w _
  by_cases h : kept S w <;> simp [mark,h]

variable (G : SimpleGraph (Fin n))
def moment (μ : Measure n) (good : Ω n → Prop) (Q : Edges n) (r : Fin n) (s l : ℕ) :=
  ∑ w ∈ univ.filter (fun w => good w ∧ survive Q (trim w)),
    μ w * ((cycles (unionGraph G (trim w)) r s).card:ℝ)^l

theorem next_moment (μ : Measure n) (good : Ω n → Prop) (Q : Edges n) (r : Fin n) (s l : ℕ) :
    moment G μ good Q r s (l+1) =
    ∑ v ∈ cycles G r s, moment G μ good (Q ∪ edgeSet r v) r s l := by
  unfold moment
  simp_rw [sum_filter]
  rw [sum_comm (s := cycles G r s)]
  apply sum_congr rfl
  intro w _
  rw [pow_succ,← mul_assoc]
  by_cases hw : good w ∧ survive Q (trim w)
  · rw [if_pos hw]
    have he (v : List (Fin n)) :
        (good w ∧ survive (Q ∪ edgeSet r v) (trim w)) ↔ survive (edgeSet r v) (trim w) := by
      simp [survive_union,hw.1,hw.2]
    simp_rw [he]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,cycles_sample]
  · have he (v : List (Fin n)) : ¬ (good w ∧ survive (Q ∪ edgeSet r v) (trim w)) :=
      fun h => hw ⟨h.1,((survive_union _ _ _).mp h.2).1⟩
    simp [hw,he]

variable [DecidableRel G.Adj]

theorem moment_bound (h : Prepared G q D) (good : Ω n → Prop)
    (hg : 0 ≤ mass μ good) (hi : ∀ S : Edges n, mass μ (fun w => good w ∧ survive S (trim w)) ≤ (8*(D/q))^S.card * mass μ good)
    (k : ℕ) (hk : 1 ≤ (k:ℝ)) (hD : (k:ℝ) ≤ D)
    (r : Fin n) (s l : ℕ) (hl : l ≤ k) (Q : Edges n)
    (hr : ∀ i, ∑ j, hit Q i j ≤ 2*((k:ℝ)-l)) :
    moment G μ good Q r s l ≤ (8*(D/q))^Q.card * mass μ good *
      ((26*D)^s / n + (3*(k:ℝ))^s)^l := by
  induction l generalizing Q with
  | zero =>
    simp only [moment,pow_zero,mul_one]
    apply le_trans _ (hi Q)
    unfold mass
    apply le_of_eq
    apply sum_congr _ (fun _ _ => rfl)
    ext w
    simp
  | succ l ih =>
    have hd := h.dpos
    have hq := h.qpos
    have hr' (i : Fin n) : ∑ j, hit Q i j ≤ 2*(k:ℝ) := by
      have := hr i
      linarith [Nat.cast_nonneg (α := ℝ) (l+1)]
    rw [next_moment,pow_succ,← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (extension_bound G h hk hD Q hr' r s)
      (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro v hv
    have hh (i : Fin n) : ∑ j, hit (Q ∪ edgeSet r v) i j ≤ 2*((k:ℝ)-l) := by
      apply (hit_union _ _ _).trans
      have he := hr i
      rw [Nat.cast_succ] at he
      linarith [hit_cycle hv i]
    apply (ih (by omega) _ hh).trans
    rw [union_comm Q,← card_sdiff_add_card,pow_add]
    exact le_of_eq (by ring)

theorem kth_moment (h : Prepared G q D) (good : Ω n → Prop)
    (hg : 0 ≤ mass μ good) (hi : ∀ S : Edges n, mass μ (fun w => good w ∧ survive S (trim w)) ≤ (8*(D/q))^S.card * mass μ good)
    (k : ℕ) (hk : 1 ≤ (k:ℝ)) (hD : (k:ℝ) ≤ D)
    (r : Fin n) (s : ℕ) :
    ∑ w ∈ univ.filter good, μ w * ((cycles (unionGraph G (trim w)) r s).card:ℝ)^k ≤
      mass μ good * ((26*D)^s / n + (3*(k:ℝ))^s)^k := by
  have hh := moment_bound G h good hg hi k hk hD r s k le_rfl ∅ (by simp [hit])
  simpa [moment,survive] using hh

end AKSChecks.Arcs.Tilt
end