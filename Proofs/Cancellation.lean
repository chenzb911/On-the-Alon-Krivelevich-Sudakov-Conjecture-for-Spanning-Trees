import Bridge

/- Section 3. Exact finite summation over all choices of uniform edges,
then over the multicut. A local resampling identity is needed only for
one edge per nonempty cut. -/
open Finset
noncomputable section
namespace AKSChecks.Multicut
variable {E Ω : Type*} [DecidableEq E]

theorem switch_cancel (s : Finset E) (f : Finset E → ℝ) (e : E) (he : e ∈ s)
    (h : ∀ U ∈ s.powerset, f (toggle e U) = f U) :
    ∑ U ∈ s.powerset, (-1:ℝ)^U.card * f U = 0 := by
  have hclosed (U : Finset E) (hu : U ∈ s.powerset) : toggle e U ∈ s.powerset := by
    apply mem_powerset.mpr
    have hin := mem_powerset.mp hu
    unfold toggle
    split
    · exact (erase_subset _ _).trans hin
    · exact insert_subset he hin
  apply sum_involution (fun U _ => toggle e U) _ _ hclosed
  · intro U _
    by_cases ha : e ∈ U
    · simp [toggle,ha,insert_erase ha]
    · simp [toggle,ha,erase_insert ha]
  · intro U hu
    change (-1:ℝ)^U.card * f U + (-1:ℝ)^(toggle e U).card * f (toggle e U) = 0
    rw [h U hu]
    by_cases ha : e ∈ U
    · rw [toggle, if_pos ha, ← card_erase_add_one ha, pow_succ]
      ring
    · rw [toggle, if_neg ha, card_insert_of_not_mem ha, pow_succ]
      ring
  · intro U _ _ hh
    change toggle e U = U at hh
    by_cases ha : e ∈ U
    · have hb : e ∉ toggle e U := by simp [toggle,ha]
      rw [hh] at hb
      exact hb ha
    · have hb : e ∈ toggle e U := by simp [toggle,ha]
      rw [hh] at hb
      exact ha hb

/-- Fibrewise criterion for switching a cut edge. The test below the cut
has constant conditional probability, and each law of the initial label
has total mass one. The constant may vary with the outside state. -/
theorem switch_fibres {O X Y : Type*} [Fintype O] [Fintype X] [Fintype Y]
    (b : O → ℝ) (p q : O → X → ℝ) (g : O → X → Y → ℝ) (c : O → ℝ)
    (hp : ∀ z, ∑ x, p z x = 1) (hq : ∀ z, ∑ x, q z x = 1)
    (hg : ∀ z x, ∑ y, g z x y = c z) :
    ∑ z, ∑ x, ∑ y, b z * p z x * g z x y = ∑ z, ∑ x, ∑ y, b z * q z x * g z x y := by
  simp only [← mul_sum, hg, ← sum_mul, hp, hq]

structure Model (E Ω : Type*) where
  edges : Finset E
  space : Finset Ω
  legal : Finset Ω
  step : Ω → E → ℝ
  uniform : Ω → E → ℝ
  regions : Finset E → Ω → Finset (Finset E)

namespace Model
variable (a : Model E Ω)
def wt (U : Finset E) (x : Ω) :=
  (∏ i ∈ a.edges \ U, a.step x i) * ∏ i ∈ U, a.uniform x i

def test (S U : Finset E) :=
  ∑ x ∈ a.space, if S ∈ cuts a.edges (a.regions U x) then a.wt U x else 0

def value (U : Finset E) (x : Ω) : ℤ :=
  ∑ S ∈ cuts a.edges (a.regions U x), (-1:ℤ)^S.card

def expectation (U : Finset E) := ∑ x ∈ a.space, (a.value U x : ℝ) * a.wt U x

def legalSum := ∑ x ∈ a.legal, ∏ e ∈ a.edges, (a.step x e - a.uniform x e)

theorem signed (U : Finset E) :
    a.expectation U = ∑ S ∈ a.edges.powerset, (-1:ℝ)^S.card * a.test S U := by
  unfold expectation value test
  simp only [Int.cast_sum,Int.cast_pow,Int.cast_neg,Int.cast_one,sum_mul,mul_sum]
  rw [sum_comm (s := a.edges.powerset)]
  apply sum_congr rfl
  intro x _
  have he : (a.edges.powerset.filter fun S => S ∈ cuts a.edges (a.regions U x)) =
      cuts a.edges (a.regions U x) := by
    ext S
    simp [cuts]
  simp only [mul_ite_zero]
  rw [← sum_filter,he]

theorem expansion (hzero : ∀ U ∈ a.edges.powerset,
      (a.space.filter fun x => ∅ ∈ cuts a.edges (a.regions U x)) = a.legal)
    (hswitch : ∀ S ∈ a.edges.powerset, S ≠ ∅ →
      ∃ e ∈ S, ∀ U ∈ a.edges.powerset, a.test S (toggle e U) = a.test S U) :
    a.legalSum = ∑ U ∈ a.edges.powerset, (-1:ℝ)^U.card * a.expectation U := by
  simp_rw [signed, mul_sum]
  rw [sum_comm, sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp only [card_empty,pow_zero,one_mul]
    unfold legalSum
    simp_rw [prod_sub]
    rw [sum_comm]
    apply sum_congr rfl
    intro U hu
    rw [test,← sum_filter,hzero U hu,mul_sum]
    simp only [wt,mul_assoc]
  · intro S hs hn
    obtain ⟨e,he,h⟩ := hswitch S hs hn
    exact switch_cancel _ (fun U => (-1:ℝ)^S.card * a.test S U) e
      (mem_powerset.mp hs he) (fun U hu => congrArg (fun z => (-1:ℝ)^S.card * z) (h U hu))

omit [DecidableEq E] in
theorem value_bound (U : Finset E) (x : Ω) : |(a.value U x : ℝ)| ≤ 2^a.edges.card := by
  classical
  have hs : cuts a.edges (a.regions U x) ⊆ a.edges.powerset := filter_subset _ _
  unfold value
  simp only [Int.cast_sum,Int.cast_pow,Int.cast_neg,Int.cast_one]
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_pow,abs_neg,abs_one,one_pow,sum_const,nsmul_eq_mul,mul_one]
  have h := card_le_card hs
  rw [card_powerset] at h
  exact_mod_cast h

def event (U : Finset E) := a.space.filter fun x => a.value U x ≠ 0

theorem expectation_bound (U : Finset E) (hwt : ∀ x ∈ a.space, 0 ≤ a.wt U x) :
    |a.expectation U| ≤ 2^a.edges.card * ∑ x ∈ a.event U, a.wt U x := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [event,sum_filter,mul_sum]
  apply sum_le_sum
  intro x hx
  by_cases he : a.value U x = 0
  · simp [he]
  rw [if_pos he,abs_mul,abs_of_nonneg (hwt x hx)]
  exact mul_le_mul_of_nonneg_right (a.value_bound U x) (hwt x hx)

theorem first_estimate (hzero : ∀ U ∈ a.edges.powerset,
      (a.space.filter fun x => ∅ ∈ cuts a.edges (a.regions U x)) = a.legal)
    (hswitch : ∀ S ∈ a.edges.powerset, S ≠ ∅ →
      ∃ e ∈ S, ∀ U ∈ a.edges.powerset, a.test S (toggle e U) = a.test S U)
    (hwt : ∀ U ∈ a.edges.powerset, ∀ x ∈ a.space, 0 ≤ a.wt U x)
    {B D G : ℝ}
    (prob : ∀ U ∈ a.edges.powerset, (∑ x ∈ a.event U, a.wt U x) ≤ B^a.edges.card * (D*G)) :
    |a.legalSum| ≤ (4*B)^a.edges.card * D * G := by
  rw [a.expansion hzero hswitch]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ a.edges.powerset, (2:ℝ)^a.edges.card * (B^a.edges.card * (D*G)) := by
      apply sum_le_sum
      intro U hu
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      exact (a.expectation_bound U (hwt U hu)).trans
        (mul_le_mul_of_nonneg_left (prob U hu) (by positivity))
    _ = _ := by
      rw [sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
        ← mul_assoc,← mul_pow,show (2:ℝ)*2=4 by norm_num,mul_pow]
      ring

end Model
end AKSChecks.Multicut
end
