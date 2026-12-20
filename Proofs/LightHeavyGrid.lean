import MeanGrid
import CutLaw
import DrawSelection

/- Light and heavy estimates are combined on the original probability
space. The two colours use the same integer grid. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw
open Rings Grid Paired
variable {n : ℕ} {q D C : ℝ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj]

theorem heavy_sample (a : Prepared F q D) (hc : 1 ≤ C) {w : Ω n}
    (red : Bool) (hw : ∀ v out, deg F w v red out ≤ 2*D) (hcut : BothCuts F D C w)
    (f g : Fin n → ℤ) (hf : f ∈ ball n) (hg : g ∈ ball n) :
    (∑ i, ∑ j, mat (arcs F red w) i j * |(f i:ℝ)*(g j:ℝ) - light D f g i j|) ≤
      3000*C*Real.sqrt D*n := by
  have hd := a.dpos
  have hr (i : Fin n) : ∑ j, mat (arcs F red w) i j ≤ 2*D := by
    rw [entry_row,← deg_row]
    exact hw i true
  have hs (j : Fin n) : ∑ i, mat (arcs F red w) i j ≤ 2*D := by
    rw [entry_col,← deg_col]
    exact hw j false
  exact heavy_sum a.npos hd hc (by intro i j; unfold mat; split <;> norm_num) hr hs
    (hcut red).1 (hcut red).2 f g ((mem_ball _).mp hf) ((mem_ball _).mp hg)

theorem abs_weighted {M : Fin n → Fin n → ℝ} (hm : ∀ i j, 0 ≤ M i j)
    (R : Fin n → Fin n → ℝ) :
    |∑ i, ∑ j, M i j * R i j| ≤ ∑ i, ∑ j, M i j * |R i j| := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [abs_mul,abs_of_nonneg (hm i j)]

def normConstant (C : ℝ) := 13008 + 3000*C

theorem grid_close (a : Prepared F q D) (hd : 1 ≤ D) (hc : 1 ≤ C) {w : Ω n}
    (red : Bool) (hw : ∀ v out, deg F w v red out ≤ 2*D) (hcut : BothCuts F D C w)
    (hl : ∀ f ∈ ball n, ∀ g ∈ ball n,
      |fluctuation F (D/q) red (light D f g) w| ≤ 10000*Real.sqrt D*n)
    (f : Fin n → ℤ) (hf : f ∈ ball n) (g : Fin n → ℤ) (hg : g ∈ ball n) :
    |∑ i, (f i:ℝ) * op (centeredMat (arcs F red w) D) (fun j => (g j:ℝ)) i| ≤
      normConstant C * Real.sqrt D*n := by
  let M := mat (arcs F red w)
  let P := Light.mean F q D
  let T := fun i j => (f i:ℝ)*(g j:ℝ)
  let R := fun i j => T i j - light D f g i j
  have h₁ := hl f hf g hg
  have h₂ : |∑ i, ∑ j, M i j*R i j| ≤ 3000*C*Real.sqrt D*n :=
    (abs_weighted (M := M) (by intro i j; unfold M mat; split <;> norm_num) R).trans
      (heavy_sample a hc red hw hcut f g hf hg)
  have h₃ : |∑ i, ∑ j, P i j*R i j| ≤ 3000*1*Real.sqrt D*n :=
    (abs_weighted (Light.mean_nonneg a) R).trans (Light.heavy_mean a f g hf hg)
  have h₄ : |∑ i, ∑ j, (P i j - D/n)*T i j| ≤ 4*(n:ℝ) + 4*n :=
    (Light.mean_pair a (fun i => (f i:ℝ)) (fun j => (g j:ℝ))).trans
      (add_le_add ((mem_ball _).mp hf) ((mem_ball _).mp hg))
  have he : (∑ i, (f i:ℝ) * op (centeredMat (arcs F red w) D) (fun j => (g j:ℝ)) i) =
      (fluctuation F (D/q) red (light D f g) w + (∑ i, ∑ j, M i j*R i j)) -
      (∑ i, ∑ j, P i j*R i j) + (∑ i, ∑ j, (P i j - D/n)*T i j) := by
    simp only [op,centeredMat,fluctuation,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    unfold M P R T Light.mean
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄).trans
  have hs : 1 ≤ Real.sqrt D := by simpa using Real.sqrt_le_sqrt hd
  unfold normConstant
  linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)]

theorem grid_estimates (a : Prepared F q D) (hd : 1 ≤ D) (hc : 1 ≤ C) {w : Ω n}
    (hw : good F D w) (hcut : BothCuts F D C w) (hl : LightTests F (D/q) D w) :
    NormEstimates F D (normConstant C) w :=
  fun red => norm_bound _ (grid_close a hd hc red
    (fun v out => by linarith [(good_degrees F hw v red out).2]) hcut (hl red))

end AKSChecks.Arcs.Draw
end
