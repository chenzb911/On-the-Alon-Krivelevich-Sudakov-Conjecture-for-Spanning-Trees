import HeavySum
import GridTail

/- The scaled mean matrix satisfies the same cut and degree controls as
the samples. Its rank-one centring contributes at most eight n on the grid. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw.Light
open Paired Rings
variable {n : ℕ} {q D : ℝ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj]

theorem mean_symm (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (q D : ℝ) (i j : Fin n) :
    mean F q D i j = mean F q D j i := by
  simp only [mean,SimpleGraph.adjMatrix_apply,F.adj_comm i j]

theorem mean_row (a : Prepared F q D) (i : Fin n) : ∑ j, mean F q D i j ≤ 2*D := by
  rw [mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (a.row i) a.dpos.le)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  unfold mean basis
  exact le_of_eq (by ring)

theorem mean_pair (a : Prepared F q D) (u v : Fin n → ℝ) :
    |∑ i, ∑ j, (mean F q D i j - D/n)*(u i*v j)| ≤ sqMass u + sqMass v := by
  let w := op (fun i j => mean F q D i j - D/n) v
  have hz : 0 ≤ sqMass v := sum_nonneg fun _ _ => sq_nonneg _
  have hu : 0 ≤ sqMass u := sum_nonneg fun _ _ => sq_nonneg _
  have hw : sqMass w ≤ sqMass v := (scaled_norm a v).trans (by linarith)
  have he : (∑ i, ∑ j, (mean F q D i j - D/n)*(u i*v j)) = ∑ i, u i*w i := by
    apply sum_congr rfl
    intro i _
    unfold w op
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply (sum_mul_sq_le_sq_mul_sq univ u w).trans
  change sqMass u * sqMass w ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hw hu]

theorem mean_block (a : Prepared F q D) (X Y : Finset (Fin n)) :
    ∑ i ∈ X, ∑ j ∈ Y, mean F q D i j ≤ D*X.card*Y.card/n + X.card + Y.card := by
  let u := fun i => if i ∈ X then (1:ℝ) else 0
  let v := fun i => if i ∈ Y then (1:ℝ) else 0
  have hu : sqMass u = (X.card:ℝ) := by simp [sqMass,u,ite_pow,← sum_filter]
  have hv : sqMass v = (Y.card:ℝ) := by simp [sqMass,v,ite_pow,← sum_filter]
  have he := (le_abs_self _).trans (mean_pair a u v)
  rw [hu,hv] at he
  have h1 : (∑ i, ∑ j, (mean F q D i j - D/n)*(u i*v j)) =
      ∑ i ∈ X, ∑ j ∈ Y, (mean F q D i j - D/n) := by
    simp only [u,v,mul_ite,mul_one,mul_zero,ite_mul,sum_ite_mem,univ_inter]
    rw [sum_comm]
    simp only [sum_ite_mem,univ_inter]
    rw [sum_comm]
  rw [h1] at he
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at he
  rw [show D*X.card*Y.card/n = (X.card:ℝ)*(Y.card*(D/n)) by ring]
  linarith

theorem mean_cut (a : Prepared F q D) : Cut (mean F q D) D 1 := by
  intro X Y r hr _
  have hd := a.dpos
  have hp : 0 < r := by linarith
  rw [one_mul]
  apply (mean_block a X Y).trans
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem heavy_mean (a : Prepared F q D)
    (f g : Fin n → ℤ) (hf : f ∈ Grid.ball n) (hg : g ∈ Grid.ball n) :
    (∑ i, ∑ j, mean F q D i j * |(f i:ℝ)*(g j:ℝ) - light D f g i j|) ≤
      3000*1*Real.sqrt D*n := by
  have hs : (fun i j => mean F q D j i) = mean F q D := by
    funext i j
    exact mean_symm _ _ _ _ _
  have hcol (j : Fin n) : ∑ i, mean F q D i j ≤ 2*D := by
    simp_rw [fun i => mean_symm F q D i j]
    exact mean_row a _
  exact heavy_sum a.npos a.dpos le_rfl (mean_nonneg a) (mean_row a) hcol
    (mean_cut a) (by rw [hs]; exact mean_cut a) f g ((Grid.mem_ball _).mp hf)
      ((Grid.mem_ball _).mp hg)

end AKSChecks.Arcs.Draw.Light
end
