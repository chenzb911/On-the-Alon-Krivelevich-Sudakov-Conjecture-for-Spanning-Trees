import SupportPairs
import CycleKernels

/- Only sizes compatible with a cycle will have to be counted. At a
large size we forget connectivity and choose the support directly. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Support
open Halving Rings
variable {n m : ℕ} {D q : ℝ}

theorem choose_estimate (hm : 0 < m) (hmn : m ≤ n) :
    (n.choose m:ℝ) ≤ (4*((n:ℝ)/m))^m := by
  have hm' : (0:ℝ) < m := by positivity
  have hn : (0:ℝ) < n := by exact_mod_cast hm.trans_le hmn
  let x := (m:ℝ)/n
  have hx : 0 < x := by unfold x; positivity
  have he : Real.exp 1 ≤ 4 := by
    have h : Real.exp (1/2) ≤ 2 :=
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    rw [show (1:ℝ) = 1/2+1/2 by norm_num,Real.exp_add,← sq]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h 2).trans (by norm_num)
  apply le_of_mul_le_mul_right _ (show 0 < x^m by positivity)
  rw [← mul_pow,show 4*((n:ℝ)/m)*x = 4 by unfold x; field_simp]
  calc
    _ ≤ (x+1)^n := by
      rw [add_pow]
      apply le_trans _ (single_le_sum (f := fun i => x^i * (1:ℝ)^(n-i) * n.choose i)
        (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hmn)))
      simp [mul_comm]
    _ ≤ (Real.exp x)^n := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    _ = (Real.exp 1)^m := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
      congr 1
      unfold x
      field_simp
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le he _

variable (F : SimpleGraph (Fin n))

def eligible (D : ℝ) (m : ℕ) := (pairs F).filter fun z =>
  (support z).card = m ∧ (n:ℝ) < (240*D)^m

theorem large_count (D : ℝ) (hm : 0 < m) (hmn : m ≤ n) :
    ((eligible F D m).card:ℝ) ≤ (16*((n:ℝ)/m))^m := by
  let V := (univ : Finset (Fin n)).powersetCard m
  have hs : ∀ z ∈ eligible F D m, support z ∈ V :=
    fun z hz => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hz).2.1⟩
  apply (pair_count _ V m hs (fun _ h => (mem_powersetCard.mp h).2)).trans
  simp only [V,card_powersetCard,card_univ,Fintype.card_fin]
  apply (mul_le_mul_of_nonneg_right (choose_estimate hm hmn) (by positivity : 0 ≤ (4:ℝ)^m)).trans
  rw [← mul_pow,show 4*((n:ℝ)/m)*4 = 16*((n:ℝ)/m) by ring]

variable [DecidableRel F.Adj]

theorem degree_upper (a : Prepared F q D) (v : Fin n) : (F.degree v:ℝ) ≤ 2*q := by
  have h := a.row v
  simp only [basis,← sum_div] at h
  have he : ∑ j, F.adjMatrix ℝ v j = (F.degree v:ℝ) := by
    simpa [dotProduct] using F.adjMatrix_dotProduct v (fun _ => (1:ℝ))
  rw [he] at h
  exact (div_le_iff₀ a.qpos).mp h

theorem small_count (a : Prepared F q D) (hD : 1 ≤ D) (hq : 1 ≤ q)
    (hu : q ≤ 2*D^12) (m : ℕ) :
    ((eligible F D m).card:ℝ) ≤ ((100*D)^25)^m := by
  rcases (eligible F D m).eq_empty_or_nonempty with h|⟨z,hz⟩
  · rw [h,card_empty,Nat.cast_zero]; positivity
  have hn := (mem_filter.mp hz).2.2
  have hs : eligible F D m ⊆ univ.biUnion (fun v => rooted F v m) := by
    intro y hy
    obtain ⟨h',hm,_⟩ := mem_filter.mp hy
    obtain ⟨v,hv⟩ := (mem_filter.mp h').2.1
    exact mem_biUnion.mpr ⟨v,mem_univ _,mem_filter.mpr ⟨h',hv,hm⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  apply le_trans (b := ∑ _ : Fin n, ((2*q)^2*4)^m)
  · exact sum_le_sum fun v _ => root_bound F hq (degree_upper F a) v m
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  apply (mul_le_mul_of_nonneg_right hn.le (by positivity : 0 ≤ ((2*q)^2*4)^m)).trans
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have he := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)) 2
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
    (by norm_num : (0:ℝ) ≤ 4)) (by positivity : 0 ≤ 240*D)).trans
  ring_nf
  gcongr
  norm_num

theorem number (a : Prepared F q D) (hD : 1 ≤ D) (hq : 1 ≤ q)
    (hu : q ≤ 2*D^12) (hm : 0 < m) (hmn : m ≤ n) :
    ((eligible F D m).card:ℝ) ≤ ((100 * min D ((n:ℝ)/m))^25)^m := by
  rcases le_total D ((n:ℝ)/m) with h|h
  · rw [min_eq_left h]
    exact small_count F a hD hq hu m
  rw [min_eq_right h]
  apply (large_count F D hm hmn).trans
  have h1 : 1 ≤ (n:ℝ)/m := (one_le_div (by positivity : 0 < (m:ℝ))).mpr (by exact_mod_cast hmn)
  apply pow_le_pow_left₀ (by positivity)
  exact (show 16*((n:ℝ)/m) ≤ 100*((n:ℝ)/m) by linarith).trans
    (le_self_pow₀ (by linarith) (by decide))

end AKSChecks.Arcs.Support
end
