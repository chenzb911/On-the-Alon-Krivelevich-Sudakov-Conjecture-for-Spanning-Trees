import CycleRouteSum

/- The conditional extension of one cycle costs at most the stated
diagonal estimate when at most k preceding supports are present. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Rings
open Routes Paired Paired.Fork
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
  {q D k : ℝ}

theorem step_spec (h : Prepared G q D) (hk : 1 ≤ k) (Q : Edges n)
    (hr : ∀ i, ∑ j, hit Q i j ≤ 2*k) (f : Fin n → ℝ) :
    sqMass (op (centered (step G q D Q) (8*D)) f) ≤ (3*k)^2 * sqMass f := by
  have hc (j : Fin n) : ∑ i, hit Q i j ≤ 2*k := by
    simp_rw [fun i => hit_symm Q i j]
    exact hr j
  have he := Kernels.schur (hit Q) f (hit_pos Q) (by linarith) hr hc
  let A := fun i j => basis G q i j - 1/(n:ℝ)
  have hg : op (centered (step G q D Q) (8*D)) f =
      fun i => 8*D * op A f i + op (hit Q) f i := by
    funext i
    rw [op,op,op,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold centered step A
    ring
  rw [hg]
  apply (Kernels.add_mass (fun i => 8*D * op A f i) (op (hit Q) f)).trans
  rw [Kernels.scale_mass]
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (h.spec f) (sq_nonneg (8*D))) he) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [← mul_assoc,← mul_pow,show 8*D * (1/(50*D)) = 8/50 by
    have hd := h.dpos
    field_simp
    ring,← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sum_nonneg fun _ _ => sq_nonneg _)

theorem extension_bound (h : Prepared G q D) (hk : 1 ≤ k) (hD : k ≤ D) (Q : Edges n)
    (hr : ∀ i, ∑ j, hit Q i j ≤ 2*k) (r : Fin n) (s : ℕ) :
    ∑ w ∈ cycles G r s, (8*(D/q))^(edgeSet r w \ Q).card ≤ (26*D)^s / n + (3*k)^s := by
  have hs (i j : Fin n) : step G q D Q i j = step G q D Q j i := by
    rw [step,step,basis_symm G q i j,hit_symm Q i j]
  have hd := h.dpos
  have hrow (i : Fin n) : ∑ j, step G q D Q i j ≤ 18*D := by
    unfold step
    rw [sum_add_distrib,← mul_sum]
    nlinarith [h.row i,hr i]
  apply (fresh_cycle_sum G h Q r s).trans
  rw [show 26*D = 18*D + 8*D by ring]
  exact diagonal h.npos (by positivity) (by positivity) (by linarith)
    (step_pos G h Q) hs hrow (step_spec G h hk Q hr) r s

end AKSChecks.Arcs.Rings
end
