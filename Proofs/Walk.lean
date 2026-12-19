import Paired

/- Transition identities used in Section 3. For a finite time horizon
a killed symmetric kernel can describe walks before they leave a ball.
No stochasticity is needed for the zero-background case. -/
open Finset
noncomputable section
namespace AKSChecks.Paired
variable {X : Type*} [Fintype X]

def op (K : X → X → ℝ) (f : X → ℝ) (x : X) := ∑ y, K x y * f y
def iter (K : X → X → ℝ) (f : X → ℝ) : ℕ → X → ℝ
  | 0 => f
  | n+1 => op K (iter K f n)

def stepPower (K : X → X → ℝ) : ℕ → X → X → ℝ
  | 0 => K
  | n+1 => fun x y => ∑ z, K x z * stepPower K n z y

theorem power_nonneg {K : X → X → ℝ} (hk : ∀ x y, 0 ≤ K x y) (l : ℕ) (x y : X) :
    0 ≤ stepPower K l x y := by
  induction l generalizing x with
  | zero => exact hk _ _
  | succ l ih => exact sum_nonneg fun z _ => mul_nonneg (hk x z) (ih z)

theorem power_action (K : X → X → ℝ) (f : X → ℝ) (l : ℕ) :
    op (stepPower K l) f = iter K f (l+1) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [iter, ← ih]
    funext x
    simp only [op, stepPower, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]

theorem collision (K : X → X → ℝ) (symm : ∀ x y, K x y = K y x)
    (a b : X → ℝ) (k l : ℕ) :
    ∑ x, iter K a k x * iter K b l x =
    ∑ x, a x * iter K b (k+l) x := by
  induction k generalizing l with
  | zero => simp [iter]
  | succ k ih =>
    rw [show k+1+l = k+(l+1) by omega, ← ih (l+1)]
    simp only [iter, op, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [symm y x]
    ring

theorem collision_pair (K : X → X → ℝ) (symm : ∀ x y, K x y = K y x)
    (a b : X → ℝ) {k l m : ℕ} (heq : k+l=m+1) :
    ∑ x, iter K a k x * iter K b l x = pair (stepPower K m) a b := by
  rw [collision K symm, heq, ← power_action]
  rfl

theorem contraction_iter (D : X → X → ℝ) {δ : ℝ}
    (hd : ∀ f, sqMass (op D f) ≤ δ^2 * sqMass f) (U : X → ℝ) (r : ℕ) :
    sqMass (iter D U r) ≤ (δ^r)^2 * sqMass U := by
  induction r with
  | zero => simp [iter]
  | succ r ih =>
    rw [iter, pow_succ δ r, mul_pow, mul_comm _ (δ^2), mul_assoc]
    exact (hd _).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _))

/-- The row/column identities are automatic when μ=0. With μ=1/n
they state stationarity of the uniform measure. -/
theorem power_center (K : X → X → ℝ) (μ : ℝ)
    (row : ∀ x, ∑ z, K x z * μ = μ)
    (col : ∀ y, ∑ z, μ * K z y = μ)
    (idem : (∑ _ : X, μ * μ) = μ) (r : ℕ) :
    stepPower (fun x y => K x y - μ) r = fun x y => stepPower K r x y - μ := by
  have hcol (l : ℕ) (y : X) : ∑ z, μ * stepPower K l z y = μ := by
    induction l with
    | zero => exact col y
    | succ l ih =>
      simp only [stepPower, mul_sum, ← mul_assoc]
      rw [sum_comm]
      simp only [← sum_mul, col]
      exact ih
  induction r with
  | zero => rfl
  | succ r ih =>
    funext x y
    simp only [stepPower, ih, sub_mul, mul_sub, sum_sub_distrib, row, hcol, idem]
    ring

theorem spectral_powers (K : X → X → ℝ) (μ : ℝ) {δ : ℝ}
    (row : ∀ x, ∑ z, K x z * μ = μ)
    (col : ∀ y, ∑ z, μ * K z y = μ)
    (idem : (∑ _ : X, μ * μ) = μ)
    (hd : ∀ f, sqMass (op (fun x y => K x y - μ) f) ≤ δ^2 * sqMass f)
    (U : X → ℝ) (l : ℕ) :
    ∑ x, (∑ y, (stepPower K l x y - μ) * U y)^2 ≤
      (δ^(l+1))^2 * sqMass U := by
  have h := contraction_iter _ hd U (l+1)
  rw [← power_action, power_center K μ row col idem l] at h
  exact h

theorem uniform_iter (K : X → X → ℝ) (μ : ℝ)
    (row : ∀ x, ∑ z, K x z * μ = μ) (l : ℕ) :
    iter K (fun _ => μ) l = fun _ => μ := by
  induction l with
  | zero => rfl
  | succ l ih => rw [iter, ih]; exact funext row

end AKSChecks.Paired
end
