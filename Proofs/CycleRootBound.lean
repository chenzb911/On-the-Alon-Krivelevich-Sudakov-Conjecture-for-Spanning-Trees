import CycleMarkov

/- The simultaneous rooted-cycle conclusion in Appendix A. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Rings
open Routes Draw
variable {n : ℕ} {q D : ℝ}

theorem union_loss (hn : 3 ≤ n) {a : ℝ} (ha : 0 < a) :
    (n:ℝ) * ((n+1:ℝ) * (a / (n:ℝ)^5)) < a / 4 := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by linarith
  have he : (8:ℝ) < (n:ℝ)^3 := lt_of_lt_of_le (by norm_num : (8:ℝ) < 3^3)
    (pow_le_pow_left₀ (by norm_num) h _)
  have hh : 4*((n:ℝ)*(n+1)) < (n:ℝ)^5 := by
    apply lt_of_le_of_lt (b := 8*(n:ℝ)^2) (by nlinarith)
    rw [show (n:ℝ)^5 = (n:ℝ)^3 * (n:ℝ)^2 by ring]
    exact mul_lt_mul_of_pos_right he (by positivity)
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_lt_mul_of_pos_right hh ha]

theorem rootcycles (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : Prepared G q D) (hn : 3 ≤ n) (hD : 240 ≤ D) (hu : 4*(D/q) ≤ 1)
    (good : Ω n → Prop) (hg : 0 < prob (D/q) good) (hi : Included (D/q) good) :
    prob (D/q) (fun w => good w ∧ ¬ CycleCounts G D cycleConstant w) < prob (D/q) good / 4 := by
  have hp : 0 ≤ D/q := div_nonneg h.dpos.le h.qpos.le
  let S := (range (n+1)).filter (fun s => (n:ℝ) < (240*D)^s)
  let E (r : Fin n) (s : ℕ) (w : Ω n) := good w ∧
    cycleConstant^s * (D^s / n + (Real.log D)^s) < ((cycles (unionGraph G w) r s).card:ℝ)
  let F (r : Fin n) (w : Ω n) := ∃ s ∈ S, E r s w
  have hh (w : Ω n) (hw : good w ∧ ¬ CycleCounts G D cycleConstant w) :
      ∃ r ∈ univ, F r w := by
    have he := hw.2
    unfold CycleCounts at he
    push_neg at he
    obtain ⟨y,s,h1,h2,h3⟩ := he
    exact ⟨y,mem_univ _,s,mem_filter.mpr ⟨mem_range.mpr (by omega),h1⟩,hw.1,h3⟩
  apply lt_of_le_of_lt (union_mass hp hu univ _ F hh)
  apply lt_of_le_of_lt _ (union_loss hn hg)
  have he (b : ℝ) : (n:ℝ) * b = ∑ _ : Fin n, b := by simp
  rw [he _]
  apply sum_le_sum
  intro r _
  apply (union_mass hp hu S (F r) (E r) (fun _ h' => h')).trans
  apply (sum_le_card_nsmul S _ (prob (D/q) good / (n:ℝ)^5)
    (fun s hs => cycle_tail G h hD hu good hg.le hi r s (mem_filter.mp hs).2)).trans
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hs : S.card ≤ n+1 := (card_le_card (filter_subset _ _)).trans (card_range _).le
  exact_mod_cast hs

end AKSChecks.Arcs.Rings
end
