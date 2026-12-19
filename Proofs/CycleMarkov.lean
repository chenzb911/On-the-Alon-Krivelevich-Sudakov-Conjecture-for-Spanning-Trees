import CycleThreshold

/- Finite Markov inequality and a union estimate, all in unnormalised
mass. No independence is invoked after conditioning. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Rings
open Routes Draw Paired.Seeds
variable {n : ℕ} {p q D : ℝ}

theorem markov (hp : 0 ≤ p) (hu : 4*p ≤ 1) (good : Ω n → Prop)
    (X : Ω n → ℝ) (hX : ∀ w, 0 ≤ X w) (k : ℕ) (B T : ℝ) (ht : 0 < T)
    (hB : (n:ℝ)^5 * B^k ≤ T^k)
    (h : ∑ w ∈ univ.filter good, wt (dist p) w * X w ^ k ≤ prob p good * B^k)
    (hn : 0 < n) :
    prob p (fun w => good w ∧ T < X w) ≤ prob p good / (n:ℝ)^5 := by
  have hw (w : Ω n) : 0 ≤ wt (dist p) w := prod_nonneg fun _ _ => pos_dist hp hu _ _
  have hg : 0 ≤ prob p good := ProductLaw.nonneg _ (pos_dist hp hu) _
  apply le_of_mul_le_mul_right _ (show 0 < T^k by positivity)
  set E : Ω n → Prop := fun w => good w ∧ T < X w
  unfold prob ProductLaw.mass
  rw [sum_mul]
  calc
    _ ≤ ∑ w ∈ univ.filter E, wt (dist p) w * X w ^ k := by
      simp only [sum_filter]
      apply sum_le_sum
      intro w _
      by_cases hh : E w
      · rw [if_pos hh,if_pos hh]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hh.2.le _) (hw w)
      · simp [hh]
    _ ≤ ∑ w ∈ univ.filter good, wt (dist p) w * X w ^ k := by
      exact sum_le_sum_of_subset_of_nonneg
        (fun w hw => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2.1⟩)
        (fun w _ _ => mul_nonneg (hw w) (pow_nonneg (hX w) _))
    _ ≤ prob p good * B^k := h
    _ ≤ prob p good / (n:ℝ)^5 * T^k := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc,mul_comm (B^k)]
      exact mul_le_mul_of_nonneg_left hB hg

theorem union_mass {I : Type*} (hp : 0 ≤ p) (hu : 4*p ≤ 1) (S : Finset I)
    (A : Ω n → Prop) (E : I → Ω n → Prop)
    (hs : ∀ w, A w → ∃ i ∈ S, E i w) :
    prob p A ≤ ∑ i ∈ S, prob p (E i) := by
  have hw (w : Ω n) : 0 ≤ wt (dist p) w := prod_nonneg fun _ _ => pos_dist hp hu _ _
  simp only [prob,ProductLaw.mass,sum_filter]
  rw [sum_comm (s := S)]
  apply sum_le_sum
  intro w _
  have he (i : I) (_ : i ∈ S) : 0 ≤ if E i w then wt (dist p) w else 0 := by
    split
    · exact hw w
    · exact le_rfl
  split
  next h =>
    obtain ⟨i,hi,h'⟩ := hs w h
    exact (if_pos h').symm.le.trans (single_le_sum he hi)
  next => exact sum_nonneg he

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem cycle_tail (h : Prepared G q D) (hD : 240 ≤ D) (hu : 4*(D/q) ≤ 1)
    (good : Ω n → Prop) (hg : 0 ≤ prob (D/q) good) (hi : Included (D/q) good)
    (r : Fin n) (s : ℕ) (hs : (n:ℝ) < (240*D)^s) :
    prob (D/q) (fun w => good w ∧
      cycleConstant^s * (D^s / n + (Real.log D)^s) < ((cycles (unionGraph G w) r s).card:ℝ)) ≤
      prob (D/q) good / (n:ℝ)^5 := by
  have hd := h.dpos
  have hq := h.qpos
  have hn := h.npos
  have hl : 0 < Real.log D := lt_of_lt_of_le zero_lt_one (log_one hD)
  obtain ⟨hk,ha,hb⟩ := order_bounds hD
  exact markov (by positivity) hu good _ (fun w => Nat.cast_nonneg _) _ _ _
    (by unfold cycleConstant; positivity)
    (large_threshold hD hs (Nat.le_ceil _) hb)
    (kth_moment G h good hg hi _ hk ha r s) hn

end AKSChecks.Arcs.Rings
end
