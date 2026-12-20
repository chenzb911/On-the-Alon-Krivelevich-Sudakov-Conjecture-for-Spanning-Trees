import TiltInduction

/- Excluding the cycles one by one and then adding vertex factors.
We retain the uniform 8p bound even for the empty vertex set. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Tilt
open Draw Paired.Seeds
variable {n : ℕ}

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D q : ℝ}
    {U : Finset (Fin n)} {A : Family n}

theorem exp_small {u : ℝ} (hu : 0 ≤ u) (hl : u ≤ 1/2) :
    Real.exp (-(2*u)) ≤ 1-u := by
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  rw [mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by linarith : 0 ≤ 1-u))
  nlinarith

theorem Setup.initial (a : Setup G q D) (ha : A ⊆ cyclesAt G D) :
    Real.exp (-(2 * ∑ S ∈ A, (8*(D/q))^S.card)) ≤ Z G D (D/q) ∅ A := by
  induction A using Finset.induction_on with
  | empty =>
    simpa [Z,weight,clear,avg] using (total (Draw.dist (n := n) (D/q)) (total_dist _)).symm.le
  | @insert S A hs ih =>
    obtain ⟨hS,hA⟩ := insert_subset_iff.mp ha
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hS
    have hp := a.rate.lo
    have hu : (8*(D/q))^S.card ≤ 1/2 := by
      apply (single_le_sum (f := fun T : Finset (Edge n) => (8*(D/q))^T.card)
        (fun T _ => by positivity) hv).trans
      exact (shortAt_bound G a.prep v).trans (by norm_num)
    have hr := restore a.rate (a.stable ∅) hA
      (show insert S A ⊆ A ∪ {S} by intro T ht; simp only [mem_union,mem_singleton]; exact (mem_insert.mp ht).symm)
    rw [sum_singleton,← one_sub_mul] at hr
    rw [sum_insert hs,mul_add,neg_add,Real.exp_add]
    exact (mul_le_mul (exp_small (by positivity) hu) (ih hA) (Real.exp_pos _).le
      (by linarith)).trans hr

theorem Setup.initial_lower (a : Setup G q D) (ha : A ⊆ cyclesAt G D) :
    Real.exp (-(n:ℝ)) ≤ Z G D (D/q) ∅ A := by
  have hp := a.rate.lo
  have hb : (∑ S ∈ A, (8*(D/q))^S.card) ≤ (n:ℝ)*(7/1000) := by
    apply (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => by positivity)).trans
    unfold cyclesAt
    apply (charge_cover _ _ _ (fun _ => by positivity)).trans
    apply (sum_le_sum fun v _ => shortAt_bound G a.prep v).trans
    simp
  apply le_trans _ (a.initial ha)
  rw [Real.exp_le_exp]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem Setup.mass (a : Setup G q D) (U : Finset (Fin n)) (ha : A ⊆ cyclesAt G D) :
    Real.exp (-2*(n:ℝ)) ≤ Z G D (D/q) U A := by
  have h : Real.exp (-(U.card:ℝ) - (n:ℝ)) ≤ Z G D (D/q) U A := by
    induction U using Finset.induction_on with
    | empty => simpa using a.initial_lower ha
    | @insert v U hv ih =>
      have hs := a.step (a.stable U) ha hv
      rw [card_insert_of_not_mem hv,Nat.cast_succ,
        show -((U.card:ℝ)+1) - n = -1 + (-(U.card:ℝ)-n) by ring,Real.exp_add]
      have he : Real.exp (-1) ≤ 1/2 := by
        rw [Real.exp_neg,inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
      apply (mul_le_mul he ih (Real.exp_pos _).le (by norm_num)).trans
      linarith
  apply le_trans _ h
  rw [Real.exp_le_exp]
  have hc : (U.card:ℝ) ≤ n := by exact_mod_cast (show U.card ≤ n by simpa using card_le_univ U)
  linarith

theorem Setup.inclusion (a : Setup G q D) (U : Finset (Fin n)) (ha : A ⊆ cyclesAt G D)
    (S : Finset (Edge n)) :
    avg (D/q) (fun w => mark S w * weight G D U A w) / Z G D (D/q) U A ≤
      (8*(D/q))^S.card :=
  (div_le_iff₀ ((Real.exp_pos _).trans_le (a.mass U ha))).mpr
    (edges a.rate (a.stable U) ha S)

end AKSChecks.Arcs.Tilt
end
