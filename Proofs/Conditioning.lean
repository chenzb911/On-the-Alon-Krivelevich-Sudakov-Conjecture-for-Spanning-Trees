import DrawEvents

/- The graph version of the conditional local lemma. Logarithmic costs
are charged at a single endpoint of each prescribed edge. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw
open Sampling Paired.Seeds ProductLaw Routes Rings
variable {n : ℕ} {q D p : ℝ}

theorem exp_small : Real.exp (1/50) ≤ 2 :=
  (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

theorem half_cost {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : x/2 ≤ 1 - Real.exp (-x) := by
  rw [Real.exp_neg]
  have he : (Real.exp x)⁻¹ ≤ 1 - x/2 := by
    rw [← one_div,div_le_iff₀ (Real.exp_pos _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (by linarith))
    nlinarith
  linarith

theorem tilted {x : ℝ} {k : ℕ} (hp : 0 ≤ p) (hx : x ≤ (k:ℝ)/50) :
    (4*p)^k * Real.exp x ≤ (8*p)^k := by
  apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (by positivity : 0 ≤ (4*p)^k)).trans
  rw [div_eq_mul_one_div,Real.exp_nat_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [exp_small]

theorem exponential_budget (hd : 10^60 ≤ D) (hq : q ≤ 2*D^12) {d : ℝ} (hd' : d ≤ 33*q/32) :
    (d+1)*32*Real.exp (-D/1000) ≤ 3/500 := by
  have h₁ : 1 ≤ D := by linarith
  have h₂ := one_le_pow₀ h₁ (n := 12)
  rw [neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have hl := Real.pow_div_factorial_le_exp (D/1000) (by linarith) 13
  norm_num [Nat.factorial] at hl
  linarith [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ D^12)]

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem conditioning_budget (a : Prepared G q D) (hq : 100*D ≤ q)
    (hg : ∀ v, 31*q/32 ≤ (G.degree v:ℝ) ∧ (G.degree v:ℝ) ≤ 33*q/32)
    (hb : ∀ v, ((G.degree v:ℝ)+1)*32*Real.exp (-D/1000) ≤ 3/500) :
    Real.exp (-(n:ℝ)/50) ≤ prob (D/q) (good G D) ∧
    ∀ S, prob (D/q) (fun w => good G D w ∧ survive S w) ≤
      (8*(D/q))^S.card * prob (D/q) (good G D) := by
  have hd := a.dpos
  have hq' := a.qpos
  have hp : 0 ≤ D/q := by positivity
  have hu : 4*(D/q) ≤ 1 := by rw [← mul_div_assoc,div_le_iff₀ hq']; linarith
  have hc := cost_nonneg (n := n) hp D
  have ha := around_bound G a hb
  have ht (x : Test n) (hx : x ∈ tests G D) :
      mass (dist (D/q)) (bad G D x) *
          Real.exp (∑ y ∈ near (scope G) (tests G D) (scope G x), cost (D/q) D y) ≤
        1 - Real.exp (-cost (D/q) D x) := by
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hx
    have hc' : cost (D/q) D x ≤ 1 := (single_le_sum (fun y _ => hc y) hv).trans
      ((ha v).trans (by norm_num))
    apply le_trans _ (half_cost (hc x) hc')
    rcases x with ⟨u,b,d⟩|S
    · have hg' := hg u
      have hm : 31*D/32 ≤ (G.degree u:ℝ)*(D/q) := by
        rw [← mul_div_assoc,le_div_iff₀ hq']
        nlinarith [hg'.1]
      have hM : (G.degree u:ℝ)*(D/q) ≤ 33*D/32 := by
        rw [← mul_div_assoc,div_le_iff₀ hq']
        nlinarith [hg'.2]
      have he := (Real.exp_le_exp.mpr (near_star G hp ha u)).trans exp_small
      apply (mul_le_mul (deg_tail G hp hu u b d hm hM) he (Real.exp_pos _).le
        (by positivity)).trans
      simp only [cost]
      linarith
    · change prob (D/q) (survive S) *
        Real.exp (∑ y ∈ near (scope G) (tests G D) S, cost (D/q) D y) ≤ _
      rw [survive_prob,cost]
      exact (tilted hp (near_size G hp ha S)).trans (by linarith)
  obtain ⟨lower,upper⟩ := local_lemma (dist (D/q)) (bad G D) (scope G) (cost (D/q) D)
    (total_dist _) (pos_dist hp hu) (bad_reads G D) (tests G D) (fun x _ => hc x) ht
  constructor
  · apply le_trans _ lower
    apply Real.exp_le_exp.mpr
    have h := cover_bound G hp ha univ (U := tests G D) Subset.rfl
    rw [card_univ,Fintype.card_fin] at h
    linarith
  · intro S
    apply (upper S _ (survive_reads S)).trans
    apply mul_le_mul_of_nonneg_right _ (ProductLaw.nonneg _ (pos_dist hp hu) _)
    change prob (D/q) (survive S) * _ ≤ _
    rw [survive_prob]
    exact tilted hp (near_size G hp ha S)

theorem conditioning (a : Prepared G q D) (hq : 100*D ≤ q) (hu : q ≤ 2*D^12)
    (hd : 10^60 ≤ D) (hg : ∀ v, 31*q/32 ≤ (G.degree v:ℝ) ∧ (G.degree v:ℝ) ≤ 33*q/32) :
    Real.exp (-(n:ℝ)/50) ≤ prob (D/q) (good G D) ∧
    ∀ S, prob (D/q) (fun w => good G D w ∧ survive S w) ≤
      (8*(D/q))^S.card * prob (D/q) (good G D) :=
  conditioning_budget G a hq hg (fun v => exponential_budget hd hu (hg v).2)

end AKSChecks.Arcs.Draw
end
