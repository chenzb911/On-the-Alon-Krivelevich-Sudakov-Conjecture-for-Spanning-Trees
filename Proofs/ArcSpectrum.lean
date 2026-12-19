import ArcGraph

/- The deleted arcs cost at most 5E in operator norm. For zero-mean
test functions the rank-one centering term drops out exactly. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs
open Sampling Routes Paired Kernels
variable {n : ℕ} {A S : Edges n} {D E : ℝ}

theorem small_op (h : Small A E) (hp : 0 ≤ E) (f : Fin n → ℝ) :
    sqMass (op (mat A) f) ≤ E^2 * sqMass f := by
  rw [sq]
  exact schur _ _ (fun i j => by unfold mat; split <;> norm_num) hp
    (fun i => (entry_row A i).trans_le (h.1 i))
    (fun j => (entry_col A j).trans_le (h.2 j))

theorem retained (hs : S ⊆ A) (hp : 0 ≤ E) (hu : Small (A \ S) (5*E))
    (hm : Close A D E) : Close S D (8*E) := by
  intro f
  have he : op (centeredMat S D) f =
      fun i => op (centeredMat A D) f i + (-1)*op (mat (A \ S)) f i := by
    funext i
    rw [op,op,op,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [deleted hs,centeredMat,centeredMat]
    ring
  rw [he]
  apply (add_mass _ (fun i => (-1)*op (mat (A \ S)) f i)).trans
  rw [scale_mass]
  have hq : 0 ≤ sqMass f := sum_nonneg fun _ _ => sq_nonneg _
  have hl := small_op hu (by positivity) f
  linarith only [hl,hm f,mul_nonneg (sq_nonneg E) hq]

theorem symmetrize (ho : Oriented S) [DecidableRel (graph S ho).Adj] (hm : Close S D E) :
    Trees.spectral (graph S ho) (2*E) := by
  intro f hf
  let K := centeredMat S D
  let L := fun i j => K j i
  have he : op ((graph S ho).adjMatrix ℝ) f = fun i => op K f i + op L f i := by
    funext i
    change ∑ j, (graph S ho).adjMatrix ℝ i j * f j =
      (∑ j, (mat S i j - D/n) * f j) + ∑ j, (mat S j i - D/n) * f j
    simp_rw [graph_matrix ho,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,← mul_sum,hf,mul_zero,sub_zero]
  change sqMass (op ((graph S ho).adjMatrix ℝ) f) ≤ (2*E)^2 * sqMass f
  rw [he]
  apply (add_mass _ _).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add (hm f) (transpose K hm f)) (by norm_num : (0:ℝ) ≤ 2)).trans
  exact le_of_eq (by ring)

theorem factor_spectrum (ho : Oriented S) [DecidableRel (graph S ho).Adj]
    (hs : S ⊆ A) (hp : 0 ≤ E) (hm : Close A D E)
    (hu : Small (A \ S) (5*E)) : Trees.spectral (graph S ho) (16*E) := by
  rw [show 16*E = 2*(8*E) by ring]
  exact symmetrize ho (retained hs hp hu hm)

end AKSChecks.Arcs
end
