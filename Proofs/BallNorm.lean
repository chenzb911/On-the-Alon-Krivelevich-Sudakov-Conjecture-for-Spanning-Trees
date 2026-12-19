import FirstBound

/- Weighted Schur test on the same killed ball used for the return
probability. This supplies a uniform operator bound independently
of the horizon and the choice of the centre. -/
open Finset
noncomputable section
namespace AKSChecks.Routes
open Paired Kernels
variable {X : Type*} [Fintype X]

theorem weighted_schur (L : X → X → ℝ) (v : X → ℝ) {a : ℝ}
    (hn : ∀ x y, 0 ≤ L x y) (hs : ∀ x y, L x y = L y x)
    (hv : ∀ x, 0 < v x) (ha : 0 ≤ a) (h : ∀ x, ∑ y, L x y * v y ≤ a * v x)
    (f : X → ℝ) : sqMass (op L f) ≤ a^2 * sqMass f := by
  let M := fun x y => L x y * v y / v x
  have row (x : X) : ∑ y, M x y ≤ a := by
    simp only [M,← sum_div]
    exact (div_le_iff₀ (hv x)).mpr (h x)
  have nonneg (x y : X) : 0 ≤ M x y := div_nonneg (mul_nonneg (hn _ _) (hv _).le) (hv _).le
  have hv' (x y : X) : Real.sqrt (M x y) * Real.sqrt (M y x) = L x y := by
    rw [← Real.sqrt_mul (nonneg _ _)]
    have he : M x y * M y x = (L x y)^2 := by
      simp only [M,hs y x]
      field_simp [ne_of_gt (hv x),ne_of_gt (hv y)]
      ring
    rw [he,Real.sqrt_sq (hn _ _)]
  have h1 (x : X) : (op L f x)^2 ≤ a * ∑ y, M y x * (f y)^2 := by
    have c := sum_mul_sq_le_sq_mul_sq (univ : Finset X)
      (fun y => Real.sqrt (M x y)) (fun y => Real.sqrt (M y x) * f y)
    simp only [← mul_assoc,hv',mul_pow,Real.sq_sqrt (nonneg _ _)] at c
    exact c.trans (mul_le_mul_of_nonneg_right (row x)
      (sum_nonneg fun i _ => mul_nonneg (nonneg _ _) (sq_nonneg _)))
  apply (sum_le_sum (fun x _ => h1 x)).trans
  rw [← mul_sum,sq,mul_assoc,sum_comm]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [sqMass,mul_sum]
  exact sum_le_sum fun y _ => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (row y) (sq_nonneg _)

variable {n d T : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {o : Fin n}
variable {δ C D : ℝ} (h : Host G d δ C D)
include h

theorem ball_norm (f : State o G T → ℝ) :
    sqMass (op (K d) f) ≤ (3*δ)^2 * sqMass f := by
  have hd := h.deg
  have hδ := h.pos
  exact weighted_schur _ (fun x => ((1/(d:ℝ))/δ)^(level x)) (nonneg h.npos d)
    (symmetric d) (fun _ => by positivity) (by positivity) (majorant h) _

theorem base_norm (f : Fin n → ℝ) :
    sqMass (op (centered G d) f) ≤ (3*δ)^2 * sqMass f := by
  have hd := h.deg
  have hδ := h.pos
  apply centered_bound G h.npos hd h.reg h.spec
  rw [mul_div_cancel_right₀ _ (by positivity : (d:ℝ) ≠ 0)]
  have hle := pow_le_pow_left₀ (constant_bounds h.npos).1 (holding h ⟨0,h.npos⟩) 2
  nlinarith

end AKSChecks.Routes
end
