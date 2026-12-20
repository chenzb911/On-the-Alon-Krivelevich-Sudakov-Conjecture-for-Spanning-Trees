import TiltComponent

/- Sum the joint-inclusion cost of the witnesses. The auxiliary
probability 1/q cancels the q in the denominator of D/q. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Tilt
open Draw Paired.Seeds
variable {n : ℕ}

open Rings
variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {m : ℕ} {q D : ℝ}

theorem spare_edges (a : Prepared G q D) (h : 4 ≤ q) (S : Finset (Fin n))
    (T : Finset (Edge n)) :
    1 ≤ (Real.exp 4)^S.card * (1-1/q)^(incident G S \ T).card := by
  have hp := a.qpos
  have hd : ((incident G S \ T).card:ℝ) ≤ S.card * (2*q) := by
    apply (Nat.cast_le.mpr (card_le_card (sdiff_subset : incident G S \ T ⊆ incident G S))).trans
    apply (Nat.cast_le.mpr card_biUnion_le).trans
    rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i _
    rw [card_star]
    exact Support.degree_upper G a i
  have he := exp_small (by positivity : 0 ≤ 1/q)
    (by rw [div_le_iff₀ hp]; linarith)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le he _) (by positivity))
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Real.one_le_exp_iff]
  field_simp
  apply div_nonneg _ hp.le
  linarith

def isolated (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : Tree n) (w : Ω n) : ℝ :=
  if exactTree G t w then 1 else 0

theorem tree_charge (a : Prepared G q D) (hd : 1 ≤ D) (hq : 4 ≤ q) {t : Tree n}
    (ht : Spans G t.1 t.2) :
    (8*(D/q))^t.2.card ≤ (2048*D)^t.1.card * avg (1/q) (isolated G t) := by
  have hp := a.qpos
  have he : Real.exp 4 ≤ 256 := by
    have hb : Real.exp (1/2) ≤ 2 :=
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    rw [show (4:ℝ) = ((8:ℕ):ℝ)*(1/2) by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hb 8).trans (by norm_num)
  have hs := spare_edges a hq t.1 t.2
  have hn : 0 ≤ 1-1/q := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  unfold isolated
  rw [exact_mass ht,show 8*(D/q) = 8*D*(1/q) by ring,mul_pow]
  apply le_trans _ (le_of_eq (show (2048*D)^t.1.card *
    (1-1/q)^(incident G t.1 \ t.2).card * (1/q)^t.2.card = _ by ring))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (8*D)^t.1.card * ((Real.exp 4)^t.1.card * (1-1/q)^(incident G t.1 \ t.2).card) :=
      (pow_le_pow_right₀ (by linarith : 1 ≤ 8*D) (by have := ht.size; omega)).trans
        (le_mul_of_one_le_right (by positivity) hs)
    _ ≤ _ := by
      rw [← mul_assoc,← mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (by nlinarith) _) (by positivity)

theorem isolated_sum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (m : ℕ)
    (w : Ω n) : ∑ t ∈ trees G m, isolated G t w ≤ (n:ℝ) := by
  let B := (trees G m).filter fun t => exactTree G t w
  have hn (t : Tree n) (ht : t ∈ B) : t.1.Nonempty :=
    card_pos.mp (by rw [← (mem_filter.mp (mem_filter.mp ht).1).2.2.size]; omega)
  let f := fun t : B => (hn t.1 t.2).choose
  have hf : Function.Injective f := by
    rintro ⟨t,ht⟩ ⟨u,hu⟩ he
    have hx : (hn t ht).choose = (hn u hu).choose := he
    apply Subtype.ext
    exact unique_tree (mem_filter.mp (mem_filter.mp ht).1).2.2
      (mem_filter.mp (mem_filter.mp hu).1).2.2 (mem_filter.mp ht).2
      (mem_filter.mp hu).2 (hn t ht).choose_spec (by rw [hx]; exact (hn u hu).choose_spec)
  have hh : B.card ≤ n := by simpa using Fintype.card_le_of_injective f hf
  unfold isolated
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr hh

theorem trees_sum (a : Prepared G q D) (hd : 1 ≤ D) (hq : 4 ≤ q) (m : ℕ) :
    (∑ t ∈ trees G m, (8*(D/q))^t.2.card) ≤ (2048*D)^m * n := by
  have hp := a.qpos
  have r : Rate (1/q) := ⟨by positivity,by rw [← mul_div_assoc,div_le_iff₀ hp]; linarith⟩
  apply le_trans (b := ∑ t ∈ trees G m, (2048*D)^m * avg (1/q) (isolated G t))
  · apply sum_le_sum
    intro t ht
    obtain ⟨hm,hs⟩ := (mem_filter.mp ht).2
    rw [← hm]
    exact tree_charge a hd hq hs
  rw [← mul_sum,← avg_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (avg_mono r (isolated_sum G m)).trans
  unfold avg
  rw [← sum_mul,total _ (total_dist _),one_mul]

end AKSChecks.Arcs.Tilt
end
