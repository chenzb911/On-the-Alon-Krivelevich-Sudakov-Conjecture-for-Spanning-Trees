import Walk

/- Section 3. The two terminal positions of a fork are sampled
independently conditional on the end of their common stem. Distinct
lifts are imposed by subtracting exactly the diagonal on the cover. -/
open Finset
noncomputable section
namespace AKSChecks.Paired.Fork
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def point (x : X) (z : X) : ℝ := if z = x then 1 else 0
def push (π : X → Y) (f : X → ℝ) (y : Y) :=
  ∑ z, if π z = y then f z else 0

omit [DecidableEq X] in
theorem push_pair (π : X → Y) (f : X → ℝ) (g : Y → ℝ) :
    ∑ y, push π f y * g y = ∑ x, f x * g (π x) := by
  simp only [push,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

omit [DecidableEq X] in
theorem propagate (π : X → Y) (K : X → X → ℝ) (f : X → ℝ)
    (P : Y → Y → ℝ)
    (law : ∀ x, f x ≠ 0 → ∀ y, push π (fun z => K z x) y = P y (π x)) :
    push π (op K f) = op P (push π f) := by
  funext y
  have h := push_pair π f (P y)
  simp only [op, mul_comm (P y _) (push π f _)]
  rw [h]
  unfold push op
  simp_rw [ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases hx : f x = 0
  · simp [hx]
  rw [← law x hx y,push,mul_sum]
  apply sum_congr rfl
  intro z _
  split <;> ring

theorem project (π : X → Y) (K : X → X → ℝ) (P : Y → Y → ℝ)
    (x : X) (N : ℕ)
    (law : ∀ k < N, ∀ z, iter K (point x) k z ≠ 0 →
      ∀ y, push π (fun w => K w z) y = P y (π z)) :
    ∀ k ≤ N, push π (iter K (point x) k) = iter P (point (π x)) k := by
  intro k
  induction k with
  | zero =>
    intro _
    funext y
    simp only [iter,push,point]
    rw [sum_eq_single_of_mem x (mem_univ _)]
    · simp [eq_comm]
    · intro z _ hz
      simp [hz]
  | succ k ih =>
    intro hk
    rw [iter,iter,propagate π K _ P (law k hk),ih (by omega)]

def fork (π : X → Y) (f g : X → ℝ) :=
  ∑ x, ∑ z, if π z = π x ∧ z ≠ x then f x*g z else 0

theorem split_diag (π : X → Y) (f g : X → ℝ) :
    fork π f g = ∑ y, push π f y * push π g y - ∑ x, f x * g x := by
  rw [push_pair,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [push,mul_sum,eq_sub_iff_add_eq]
  conv_lhs =>
    rhs
    rw [← show (∑ z, if z = x then f x * g z else 0) = f x * g x by simp]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  by_cases h : z = x
  · subst z
    simp
  simp [h,mul_ite_zero]

theorem return_eq (π : X → Y) (K : X → X → ℝ) (P : Y → Y → ℝ)
    (ks : ∀ x z, K x z = K z x) (ps : ∀ x z, P x z = P z x)
    (x : X) (a b : ℕ)
    (law : ∀ k < a+b, ∀ z, iter K (point x) k z ≠ 0 →
      ∀ y, push π (fun w => K w z) y = P y (π z)) :
    fork π (iter K (point x) a) (iter K (point x) b) =
      iter P (point (π x)) (a+b) (π x) - iter K (point x) (a+b) x := by
  have h := project π K P x (a+b) law
  rw [split_diag,h a (by omega),h b (by omega),collision P ps,collision K ks]
  simp [point]


/-- With a and b the arm lengths, this treats unequal lengths and empty
arms. The square root is taken after the integer power. -/
theorem budget {δ u μ stem left right : ℝ} {a b : ℕ}
    (hd : 0 < δ) (h1 : δ ≤ 1) (hm : 0 ≤ μ) (hu : μ ≤ u)
    (hs : 0 < stem) (hs1 : stem ≤ 1)
    (hl : δ^a ≤ left) (hr : δ^b ≤ right)
    (hl' : Real.sqrt u ≤ stem * left) (hr' : Real.sqrt u ≤ stem * right) :
    μ ≤ stem * left * right ∧ Real.sqrt (μ * δ^(a+b)) ≤ stem * left * right := by
  have hl0 : 0 < left := (pow_pos hd _).trans_le hl
  have hr0 : 0 < right := (pow_pos hd _).trans_le hr
  have hh := mul_le_mul hl' hr' (Real.sqrt_nonneg _) (mul_pos hs hl0).le
  rw [Real.mul_self_sqrt (hm.trans hu)] at hh
  have he : μ ≤ stem * left * right := by
    apply (hu.trans hh).trans
    rw [show stem * left * (stem * right) = stem * (stem * left * right) by ring]
    exact mul_le_of_le_one_left (by positivity) hs1
  have hv : Real.sqrt u * δ^(min a b) ≤ stem * left * right := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab,mul_right_comm stem]
      exact mul_le_mul hr' hl (by positivity) (by positivity)
    · rw [min_eq_right hba]
      exact mul_le_mul hl' hr (by positivity) (by positivity)
  refine ⟨he,le_trans ?_ hv⟩
  apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  rw [mul_pow,Real.sq_sqrt (hm.trans hu),← pow_mul]
  exact mul_le_mul hu (pow_le_pow_of_le_one hd.le h1 (by omega)) (by positivity) (hm.trans hu)

theorem bound (π : X → Y) (K : X → X → ℝ) (P : Y → Y → ℝ)
    (ks : ∀ x z, K x z = K z x) (ps : ∀ x z, P x z = P z x)
    (x : X) (a b : ℕ)
    (law : ∀ k < a+b, ∀ z, iter K (point x) k z ≠ 0 →
      ∀ y, push π (fun w => K w z) y = P y (π z))
    {δ μ u stem left right C : ℝ}
    (hd : 0 < δ) (h1 : δ ≤ 1) (hm : 0 ≤ μ) (hu : μ ≤ u)
    (hs : 0 < stem) (hs1 : stem ≤ 1)
    (hl : δ^a ≤ left) (hr : δ^b ≤ right)
    (hl' : Real.sqrt u ≤ stem * left) (hr' : Real.sqrt u ≤ stem * right)
    (hC : 1 ≤ C) (k : ℕ) (hk : 0 < k)
    (ret : 0 < a+b → iter P (point (π x)) (a+b) (π x) - iter K (point x) (a+b) x ≤
      C^(a+b) * (μ + Real.sqrt (μ * δ^(a+b)))) :
    fork π (iter K (point x) a) (iter K (point x) b) ≤
      (2*C)^(k+(a+b)) * (stem * left * right) := by
  rw [return_eq π K P ks ps x a b law]
  obtain ⟨h₁,h₂⟩ := budget hd h1 hm hu hs hs1 hl hr hl' hr'
  have h0 := hm.trans h₁
  have hc : 0 < C := by linarith
  by_cases hab : a+b = 0
  · rw [hab,iter,iter,point,point,if_pos rfl,if_pos rfl,sub_self]
    exact mul_nonneg (by positivity) h0
  apply (ret (by omega)).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : (0:ℝ) ≤ C^(a+b))).trans
  rw [← two_mul,← mul_assoc,mul_comm _ (2:ℝ),mul_pow]
  apply mul_le_mul_of_nonneg_right _ h0
  have he : (2:ℝ) ≤ 2^(k+(a+b)) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ k+(a+b) by omega)
  exact mul_le_mul he (pow_le_pow_right₀ hC (by omega)) (by positivity) (by positivity)

end AKSChecks.Paired.Fork
end
