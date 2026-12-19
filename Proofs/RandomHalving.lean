import HalvingCharges

/- The local lemma supplies one outcome meeting every degree test
and every cut test in the prescribed family. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Halving
open Paired.Seeds ProductLaw Draw
variable {n : ℕ} {q : ℝ}

variable (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] {U : Finset (Pair n)}

theorem exists_draw (hq : threshold ≤ q) (hd : ∀ v, (F.degree v:ℝ) ≤ 2*q)
    (hne : ∀ z ∈ U, (support z).Nonempty) (hc : Counts U q) :
    ∃ w : Ω n, avoid (bad F q) (tests U) w := by
  have hp := threshold_one.trans hq
  have hm (x : Event n) (hx : x ∈ tests U) :
      prob (1/8) (bad F q x) *
        Real.exp (∑ y ∈ near (scope F) (tests U) (scope F x), charge q y) ≤
      1 - Real.exp (-charge q x) := by
    have hx' := size_pos hne hx
    apply le_trans _ (bad_budget hq hx')
    exact mul_le_mul (event_tail F hp hd x hx') (Real.exp_le_exp.mpr (near_bound F hp hd hc x))
      (Real.exp_pos _).le (by positivity)
  have h := (ProductLaw.local_lemma (Draw.dist (1/8)) (bad F q) (scope F) (charge q)
    (total_dist _) (pos_dist (by norm_num) (by norm_num)) (reads F q) (tests U)
    (fun x _ => charge_nonneg hp x) hm).1
  have he := (Real.exp_pos _).trans_le h
  unfold mass at he
  by_contra! h'
  have hempty : (univ.filter (avoid (bad F q) (tests U))) = ∅ := by
    ext w
    simp [h' w]
  rw [hempty,sum_empty] at he
  exact (lt_irrefl _ he)

theorem halve (hq : threshold ≤ q) (hd : ∀ v, (F.degree v:ℝ) ≤ 2*q)
    (hne : ∀ z ∈ U, (support z).Nonempty) (hc : Counts U q) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj), H ≤ F ∧
      (∀ v, |(H.degree v:ℝ) - (F.degree v:ℝ)/2| ≤ q^(2/3:ℝ)) ∧
      ∀ z ∈ U, |∑ i ∈ z.1, ∑ j ∈ z.2, (H.adjMatrix ℝ i j - F.adjMatrix ℝ i j /2)| ≤
        q^(2/3:ℝ) * ((z.1.card:ℝ)+z.2.card) := by
  obtain ⟨w,hw⟩ := exists_draw F hq hd hne hc
  have hg (x : Event n) (hx : x ∈ tests U) :
      |∑ i ∈ (sides x).1, ∑ j ∈ (sides x).2,
        ((unionGraph F w).adjMatrix ℝ i j - F.adjMatrix ℝ i j/2)| ≤
      radius q * (vertices x).card := by
    rw [← total_eq F x w]
    exact (lt_of_not_ge (hw x hx)).le
  refine ⟨unionGraph F w,inferInstance,fun _ _ h => h.1,?_,?_⟩
  · intro v
    have hh := hg (.inl v) (by simp [tests])
    simpa only [sides,vertices,sum_singleton,card_singleton,Nat.cast_one,mul_one,
      sum_sub_distrib,← sum_div,row_sum_eq,radius] using hh
  · intro z hz
    have hh := hg (.inr z) (by simp [tests,hz])
    have hq' : 1 ≤ q := threshold_one.trans hq
    apply hh.trans
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_union_le z.1 z.2)
      (by unfold radius; positivity)

end AKSChecks.Arcs.Halving
end

