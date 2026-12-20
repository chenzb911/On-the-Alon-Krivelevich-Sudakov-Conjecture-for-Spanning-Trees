import TiltCycles

/- Markov and the union bound under the tilted measure. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Tilt
open Draw Paired.Seeds
variable {n : ℕ}

open Routes Rings
variable {p q D : ℝ} {μ : Measure n}

theorem markov (a : Bound p μ)
    (X : Ω n → ℝ) (hX : ∀ w, 0 ≤ X w) (k : ℕ) (B T : ℝ) (ht : 0 < T)
    (hB : (n:ℝ)^5 * B^k ≤ T^k)
    (h : ∑ w ∈ univ.filter (live μ), μ w * X w ^ k ≤ mass μ (live μ) * B^k)
    (hn : 0 < n) :
    mass μ (fun w => (live μ) w ∧ T < X w) ≤ mass μ (live μ) / (n:ℝ)^5 := by
  have hw := a.nn
  have hg : 0 ≤ mass μ (live μ) := a.pos.le
  apply le_of_mul_le_mul_right _ (show 0 < T^k by positivity)
  set E : Ω n → Prop := fun w => (live μ) w ∧ T < X w
  unfold mass
  rw [sum_mul]
  calc
    _ ≤ ∑ w ∈ univ.filter E, μ w * X w ^ k := by
      simp only [sum_filter]
      apply sum_le_sum
      intro w _
      by_cases hh : E w
      · rw [if_pos hh,if_pos hh]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hh.2.le _) (hw w)
      · simp [hh]
    _ ≤ ∑ w ∈ univ.filter (live μ), μ w * X w ^ k := by
      exact sum_le_sum_of_subset_of_nonneg
        (fun w hw => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2.1⟩)
        (fun w _ _ => mul_nonneg (hw w) (pow_nonneg (hX w) _))
    _ ≤ mass μ (live μ) * B^k := h
    _ ≤ mass μ (live μ) / (n:ℝ)^5 * T^k := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc,mul_comm (B^k)]
      exact mul_le_mul_of_nonneg_left hB hg

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem cycle_tail (h : Prepared G q D) (hD : 240 ≤ D) (a : Bound (D/q) μ)
    (r : Fin n) (s : ℕ) (hs : (n:ℝ) < (240*D)^s) :
    mass μ (fun w => (live μ) w ∧
      cycleConstant^s * (D^s / n + (Real.log D)^s) < ((cycles (unionGraph G (trim w)) r s).card:ℝ)) ≤
      mass μ (live μ) / (n:ℝ)^5 := by
  have hd := h.dpos
  have hn := h.npos
  have hl : 0 < Real.log D := lt_of_lt_of_le zero_lt_one (log_one hD)
  obtain ⟨hk,ha,hb⟩ := order_bounds hD
  exact Tilt.markov a _ (fun w => Nat.cast_nonneg _) _ _ _
    (by unfold cycleConstant; positivity)
    (large_threshold hD hs (Nat.le_ceil _) hb)
    (Tilt.kth_moment G h (live μ) a.pos.le a.includeEdges _ hk ha r s) hn

theorem rootcycles (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : Prepared G q D) (hn : 3 ≤ n) (hD : 240 ≤ D) (a : Bound (D/q) μ) :
    mass μ (fun w => (live μ) w ∧ ¬ CycleCounts G D cycleConstant (trim w)) < mass μ (live μ) / 4 := by
  have hg := a.pos
  let S := (range (n+1)).filter (fun s => (n:ℝ) < (240*D)^s)
  let E (r : Fin n) (s : ℕ) (w : Ω n) := (live μ) w ∧
    cycleConstant^s * (D^s / n + (Real.log D)^s) < ((cycles (unionGraph G (trim w)) r s).card:ℝ)
  let F (r : Fin n) (w : Ω n) := ∃ s ∈ S, E r s w
  have hh (w : Ω n) (hw : (live μ) w ∧ ¬ CycleCounts G D cycleConstant (trim w)) :
      ∃ r ∈ univ, F r w := by
    have he := hw.2
    unfold CycleCounts at he
    push_neg at he
    obtain ⟨y,s,h1,h2,h3⟩ := he
    exact ⟨y,mem_univ _,s,mem_filter.mpr ⟨mem_range.mpr (by omega),h1⟩,hw.1,h3⟩
  apply lt_of_le_of_lt (Tilt.union_mass a.nn univ _ F hh)
  apply lt_of_le_of_lt _ (union_loss hn hg)
  have he (b : ℝ) : (n:ℝ) * b = ∑ _ : Fin n, b := by simp
  rw [he _]
  apply sum_le_sum
  intro r _
  apply (Tilt.union_mass a.nn S (F r) (E r) (fun _ h' => h')).trans
  apply (sum_le_card_nsmul S _ (mass μ (live μ) / (n:ℝ)^5)
    (fun s hs => Tilt.cycle_tail G h hD a r s (mem_filter.mp hs).2)).trans
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hs : S.card ≤ n+1 := (card_le_card (filter_subset _ _)).trans (card_range _).le
  exact_mod_cast hs

end AKSChecks.Arcs.Tilt
end