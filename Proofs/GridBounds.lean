import GridRounding

/- The finite grid tests imply the squared operator bound without any
loss in the constant. -/
open Finset
noncomputable section
namespace AKSChecks.Arcs.Grid
open Paired
variable {n : ℕ}

theorem scale_sq (u : Fin n → ℝ) (hu : 0 < sqMass u) :
    sqMass (fun i => Real.sqrt (n / sqMass u) * u i) ≤ n := by
  rw [Kernels.scale_mass,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hu.ne']

theorem scale_pair (B : Fin n → Fin n → ℝ) (u : Fin n → ℝ) (a b : ℝ) :
    pair B (fun i => a * op B u i) (fun i => b * u i) = a*b*sqMass (op B u) := by
  rw [pair,sqMass,mul_sum]
  apply sum_congr rfl
  intro i _
  have he : ∑ j, B i j * (b * u j) = b * op B u i := by
    rw [op,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  ring

theorem norm_bound (B : Fin n → Fin n → ℝ) {C : ℝ}
    (h : ∀ f ∈ ball n, ∀ g ∈ ball n,
      |∑ i, (f i:ℝ) * op B (fun j => (g j:ℝ)) i| ≤ C*n)
    (u : Fin n → ℝ) : sqMass (op B u) ≤ C^2 * sqMass u := by
  have hu : 0 ≤ sqMass u := sum_nonneg fun _ _ => sq_nonneg _
  by_cases hv : 0 < sqMass (op B u)
  · have hn : 0 < n := by
      by_contra! hz
      obtain rfl : n = 0 := by omega
      simp [sqMass] at hv
    have hu' : 0 < sqMass u := by
      by_contra! hz
      have he (i : Fin n) : u i = 0 := by
        have hi : u i ^2 ≤ sqMass u :=
          single_le_sum (f := fun j => u j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
        nlinarith
      simp [sqMass,op,he] at hv
    have he := ball_bound B h _ _ (scale_sq (op B u) hv) (scale_sq u hu')
    rw [scale_pair] at he
    have hs := pow_le_pow_left₀ (by positivity) he 2
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),mul_pow] at hs
    field_simp at hs
    rw [div_le_iff₀ (by positivity)] at hs
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2 * sqMass (op B u) by positivity)
    linarith
  · exact (le_of_not_gt hv).trans (mul_nonneg (sq_nonneg _) hu)

end AKSChecks.Arcs.Grid
end
