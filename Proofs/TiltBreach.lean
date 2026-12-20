import TiltSupport
import TiltCount

/- For large supports use the binomial bound. For small supports sum
first over the spanning trees, each charged at its own survival cost. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Tilt
open Draw Paired.Seeds
variable {n : ℕ}

open Support Rings Halving
variable {m : ℕ} {q D : ℝ} {μ : Measure n}
    {F : SimpleGraph (Fin n)} [DecidableRel F.Adj]

def lossAt (n m : ℕ) (D : ℝ) := (1 / (100 * min D ((n:ℝ)/m))^100)^m
def choices (F : SimpleGraph (Fin n)) (D : ℝ) (m : ℕ) (t : Tree n) :=
  (eligible F D m).filter fun z => support z = t.1

def violation (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (D : ℝ) (μ : Measure n)
    (t : Tree n) (z : Pair n) (w : Ω n) := hasTree μ t.2 w ∧ fails F D z.1 z.2 (trim w)

theorem one_tree (a : Prepared F q D) (hd : 1 ≤ D) (b : Bound (D/q) μ)
    (hm : 0 < m) {t : Tree n} (ht : t ∈ trees F m) :
    mass μ (fun w => ∃ z ∈ choices F D m t, violation F D μ t z w) ≤
      (8*(D/q))^t.2.card * (4^m * (lossAt n m D * mass μ (live μ))) := by
  obtain ⟨hs,hs'⟩ := (mem_filter.mp ht).2
  have hp := div_nonneg a.dpos.le a.qpos.le
  have hg := b.pos.le
  have hc : ((choices F D m t).card:ℝ) ≤ 4^m := by
    simpa using pair_count (choices F D m t) {t.1} m
      (fun z hz => mem_singleton.mpr (mem_filter.mp hz).2)
      (fun S h => (mem_singleton.mp h).symm ▸ hs)
  apply (Tilt.union_mass b.nn (choices F D m t) _ (violation F D μ t) (fun _ h => h)).trans
  apply le_trans (b := ∑ _ ∈ choices F D m t, lossAt n m D *
    ((8*(D/q))^t.2.card * mass μ (live μ)))
  · apply sum_le_sum
    intro z hz
    have he : (z.1 ∪ z.2).card = m := congrArg Finset.card (mem_filter.mp hz).2 |>.trans hs
    have h := Tilt.cut_tail F a hd b z.1 z.2 (by rw [he]; exact hm) t.2
      (by rw [he]; have := hs'.size; omega)
    rw [he] at h
    exact h
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hc (by unfold lossAt; positivity :
    0 ≤ lossAt n m D * ((8*(D/q))^t.2.card * mass μ (live μ)))).trans
  exact le_of_eq (by ring)

theorem small_supports (a : Prepared F q D) (hd : 1 ≤ D) (hq : 4 ≤ q)
    (b : Bound (D/q) μ) (hm : 0 < m) :
    mass μ (fun w => live μ w ∧ breachAt F D m w) ≤
      ((100*D)^25)^m * (lossAt n m D * mass μ (live μ)) := by
  by_cases hh : (n:ℝ) < (240*D)^m
  · have he (w : Ω n) (hw : live μ w ∧ breachAt F D m w) :
        ∃ t ∈ trees F m, ∃ z ∈ choices F D m t, violation F D μ t z w := by
      obtain ⟨hl,z,hz,hj,hf⟩ := hw
      obtain ⟨hz',hs,_⟩ := mem_filter.mp hz
      obtain ⟨J,ht,hk⟩ := sampled_tree F w hj (mem_filter.mp hz').2.1
      exact ⟨(support z,J),mem_filter.mpr ⟨mem_univ _,hs,ht⟩,z,mem_filter.mpr ⟨hz,rfl⟩,
        ⟨hl,hk⟩,hf⟩
    apply (Tilt.union_mass b.nn (trees F m) _
      (fun t w => ∃ z ∈ choices F D m t, violation F D μ t z w) he).trans
    apply (sum_le_sum (fun _ ht => one_tree a hd b hm ht)).trans
    rw [← sum_mul,← mul_assoc]
    have hg := b.pos
    apply mul_le_mul_of_nonneg_right _ (by unfold lossAt; positivity)
    apply (mul_le_mul_of_nonneg_right (trees_sum a hd hq m) (by positivity : 0 ≤ (4:ℝ)^m)).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh.le
      (by positivity : 0 ≤ (2048*D)^m)) (by positivity : 0 ≤ (4:ℝ)^m)).trans
    rw [← mul_pow,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    apply le_trans _ (pow_le_pow_right₀ (by linarith : 1 ≤ 100*D) (by decide : 4 ≤ 25))
    nlinarith [show D^2 ≤ D^4 from pow_le_pow_right₀ hd (by decide : 2 ≤ 4)]
  have he (w : Ω n) : ¬ (live μ w ∧ breachAt F D m w) := by
    rintro ⟨_,z,hz,_⟩
    exact hh (mem_filter.mp hz).2.2
  rw [show mass μ (fun w => live μ w ∧ breachAt F D m w) = 0 by simp [mass,he]]
  have hg := b.pos
  unfold lossAt
  positivity

theorem large_supports (a : Prepared F q D) (hd : 1 ≤ D) (b : Bound (D/q) μ)
    (hm : 0 < m) (hmn : m ≤ n) :
    mass μ (fun w => live μ w ∧ breachAt F D m w) ≤
      ((100*((n:ℝ)/m))^25)^m * (lossAt n m D * mass μ (live μ)) := by
  let E := fun z : Pair n => fun w => hasTree μ ∅ w ∧ fails F D z.1 z.2 (trim w)
  apply (Tilt.union_mass b.nn (eligible F D m) _ E ?_).trans
  · apply le_trans (b := ∑ _ ∈ eligible F D m, lossAt n m D * mass μ (live μ))
    · apply sum_le_sum
      intro z hz
      have he : (z.1 ∪ z.2).card = m := (mem_filter.mp hz).2.1
      have h := Tilt.cut_tail F a hd b z.1 z.2 (by rw [he]; exact hm) ∅ (by simp)
      rw [he,card_empty,pow_zero,one_mul] at h
      exact h
    rw [sum_const,nsmul_eq_mul]
    have hg := b.pos
    apply mul_le_mul_of_nonneg_right _ (by unfold lossAt; positivity)
    apply (large_count F D hm hmn).trans
    have hz : 1 ≤ (n:ℝ)/m := (one_le_div (by positivity : 0 < (m:ℝ))).mpr (by exact_mod_cast hmn)
    apply pow_le_pow_left₀ (by positivity)
    apply le_trans _ (pow_le_pow_right₀ (by linarith : 1 ≤ 100*((n:ℝ)/m)) (by decide : 1 ≤ 25))
    rw [pow_one]
    linarith
  rintro w ⟨hl,z,hz,_,hf⟩
  exact ⟨z,hz,⟨hl,by simp [kept,survive]⟩,hf⟩

end AKSChecks.Arcs.Tilt
end
