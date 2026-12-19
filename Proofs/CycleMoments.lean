import CycleEvents

/- Induction on the number of remaining factors in the moment, keeping
the union of the already chosen edge sets as an extra survival event. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Rings
open Routes Draw Paired.Seeds
variable {n : ℕ} (G : SimpleGraph (Fin n)) {q D : ℝ}

def moment (p : ℝ) (good : Ω n → Prop) (Q : Edges n) (r : Fin n) (s l : ℕ) :=
  ∑ w ∈ univ.filter (fun w => good w ∧ survive Q w),
    wt (dist p) w * ((cycles (unionGraph G w) r s).card:ℝ)^l

theorem next_moment (p : ℝ) (good : Ω n → Prop) (Q : Edges n) (r : Fin n) (s l : ℕ) :
    moment G p good Q r s (l+1) =
    ∑ v ∈ cycles G r s, moment G p good (Q ∪ edgeSet r v) r s l := by
  unfold moment
  simp_rw [sum_filter]
  rw [sum_comm (s := cycles G r s)]
  apply sum_congr rfl
  intro w _
  rw [pow_succ,← mul_assoc]
  by_cases hw : good w ∧ survive Q w
  · rw [if_pos hw]
    have he (v : List (Fin n)) :
        (good w ∧ survive (Q ∪ edgeSet r v) w) ↔ survive (edgeSet r v) w := by
      simp [survive_union,hw.1,hw.2]
    simp_rw [he]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,cycles_sample]
  · have he (v : List (Fin n)) : ¬ (good w ∧ survive (Q ∪ edgeSet r v) w) :=
      fun h => hw ⟨h.1,((survive_union _ _ _).mp h.2).1⟩
    simp [hw,he]

def Included (p : ℝ) (good : Ω n → Prop) :=
  ∀ S : Edges n, prob p (fun w => good w ∧ survive S w) ≤ (8*p)^S.card * prob p good

variable [DecidableRel G.Adj]

theorem moment_bound (h : Prepared G q D) (good : Ω n → Prop)
    (hg : 0 ≤ prob (D/q) good) (hi : Included (D/q) good)
    (k : ℕ) (hk : 1 ≤ (k:ℝ)) (hD : (k:ℝ) ≤ D)
    (r : Fin n) (s l : ℕ) (hl : l ≤ k) (Q : Edges n)
    (hr : ∀ i, ∑ j, hit Q i j ≤ 2*((k:ℝ)-l)) :
    moment G (D/q) good Q r s l ≤ (8*(D/q))^Q.card * prob (D/q) good *
      ((26*D)^s / n + (3*(k:ℝ))^s)^l := by
  induction l generalizing Q with
  | zero =>
    simp only [moment,pow_zero,mul_one]
    apply le_trans _ (hi Q)
    unfold prob ProductLaw.mass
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
    (hg : 0 ≤ prob (D/q) good) (hi : Included (D/q) good)
    (k : ℕ) (hk : 1 ≤ (k:ℝ)) (hD : (k:ℝ) ≤ D)
    (r : Fin n) (s : ℕ) :
    ∑ w ∈ univ.filter good, wt (dist (D/q)) w * ((cycles (unionGraph G w) r s).card:ℝ)^k ≤
      prob (D/q) good * ((26*D)^s / n + (3*(k:ℝ))^s)^k := by
  have hh := moment_bound G h good hg hi k hk hD r s k le_rfl ∅ (by simp [hit])
  simpa [moment,survive] using hh

end AKSChecks.Arcs.Rings
end
