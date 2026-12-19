import PreSparse

/- Subtract the constant component before invoking the spectral hypothesis
of the original graph. -/
open Finset
noncomputable section
namespace AKSChecks.Arcs.Thin
open Paired Rings Trees
variable {n d : ℕ} {D : ℝ}
  (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem normalize (hd : 0 < d) (hr : G.IsRegularOfDegree d) (f : Fin n → ℝ) :
    op (fun i j => basis G d i j - 1/(n:ℝ)) f =
      fun i => 1/(d:ℝ) * op (G.adjMatrix ℝ) (Kernels.deviation f) i := by
  funext i
  have he : op (G.adjMatrix ℝ) (Kernels.deviation f) i =
      op (G.adjMatrix ℝ) f i - (d:ℝ) * ((∑ j, f j) / n) := by
    simp only [op,Kernels.deviation,mul_sub,sum_sub_distrib,← sum_mul,Kernels.row_adj G hr i]
  rw [he]
  have hs (j : Fin n) : (basis G d i j - 1/(n:ℝ)) * f j =
      1/(d:ℝ) * (G.adjMatrix ℝ i j * f j) - 1/(n:ℝ)*f j := by unfold basis; ring
  simp only [op,hs,sum_sub_distrib,← mul_sum]
  rw [mul_sub,← mul_assoc (1/(d:ℝ)) (d:ℝ),one_div,inv_mul_cancel₀ (by positivity),one_mul]
  ring

theorem normalized_spec (hn : 0 < n) (hd : 0 < d) (hr : G.IsRegularOfDegree d)
    (hs : spectral G ((d:ℝ)/(100*D))) (f : Fin n → ℝ) :
    sqMass (op (fun i j => basis G d i j - 1/(n:ℝ)) f) ≤ (1/(100*D))^2 * sqMass f := by
  have he : sqMass (op (G.adjMatrix ℝ) (Kernels.deviation f)) ≤
      ((d:ℝ)/(100*D))^2 * sqMass (Kernels.deviation f) :=
    hs _ (Kernels.dev_sum hn f)
  rw [normalize G hd hr,Kernels.scale_mass]
  apply (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans
  rw [← mul_assoc,← mul_pow,← mul_div_assoc,one_div,inv_mul_cancel₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (Kernels.dev_bound hn f) (sq_nonneg _)

theorem prepare_regular {C q₀ : ℝ} (hc : 1 ≤ C) (hh : Halving C q₀)
    (hD : max (3200*C) q₀ ≤ D) (hn : 0 < n)
    (hr : G.IsRegularOfDegree d) (hd : 100*D ≤ d)
    (hs : spectral G ((d:ℝ)/(100*D))) : Obtained G D := by
  have hd' : 0 < (d:ℝ) := by linarith [(max_le_iff.mp hD).1]
  exact prepare hc hh hD hn G hr hd (normalized_spec G hn (by exact_mod_cast hd') hr hs)

end AKSChecks.Arcs.Thin
end
