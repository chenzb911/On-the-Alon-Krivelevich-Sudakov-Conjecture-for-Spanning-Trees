import LightSum
import GridBounds
import CycleMarkov

/- Union bound over the two colours and the two integer grids. The
unconditional exceptional mass is small even after conditioning. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw
open Rings Grid
variable {n : ℕ} {p q D : ℝ}

def LightTests (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (p D : ℝ) (w : Ω n) :=
  ∀ red, ∀ f ∈ ball n, ∀ h ∈ ball n,
    |fluctuation F p red (light D f h) w| ≤ 10000*Real.sqrt D*n

theorem grid_budget (hn : 0 < n) :
    ((ball n).card:ℝ) * ((ball n).card * 2) * Real.exp (-100*(n:ℝ)) ≤
      Real.exp (-2*(n:ℝ)) / 8 := by
  have hh := card_bound n
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : 16 ≤ Real.exp (80*(n:ℝ) - 2*n) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul hh
    (mul_le_mul_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 2)) (by positivity)
    (by positivity)) (Real.exp_pos _).le).trans
  have hz : Real.exp (10*(n:ℝ)) * (Real.exp (10*n) * 2) * Real.exp (-100*n) =
      2 * Real.exp (-80*(n:ℝ)) := by
    rw [show -80*(n:ℝ) = (10*n + 10*n) + -100*n by ring,Real.exp_add,Real.exp_add]
    ring
  rw [hz,show -2*(n:ℝ) = 80*n-2*n + -80*n by ring,Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_right he (Real.exp_pos (-80*(n:ℝ))).le]

theorem grid_tail_strong {F : SimpleGraph (Fin n)} [DecidableRel F.Adj] (a : Prepared F q D)
    (hd : 1 ≤ D) (hu : 4*(D/q) ≤ 1) :
    prob (D/q) (fun w => ¬ LightTests F (D/q) D w) ≤ Real.exp (-2*(n:ℝ)) / 8 := by
  have hp := div_nonneg a.dpos.le a.qpos.le
  let S := ball n ×ˢ (ball n ×ˢ (univ : Finset Bool))
  let E (i : (Fin n → ℤ) × (Fin n → ℤ) × Bool) (w : Ω n) :=
    10000*Real.sqrt D*n ≤ |fluctuation F (D/q) i.2.2 (light D i.1 i.2.1) w|
  have hs (w : Ω n) (hw : ¬ LightTests F (D/q) D w) : ∃ i ∈ S, E i w := by
    unfold LightTests at hw
    push_neg at hw
    obtain ⟨red,f,hf,g,hg,he⟩ := hw
    exact ⟨(f,g,red),mem_product.mpr ⟨hf,mem_product.mpr ⟨hg,mem_univ _⟩⟩,he.le⟩
  apply (union_mass hp hu S _ E hs).trans
  have he (i : (Fin n → ℤ) × (Fin n → ℤ) × Bool) (hi : i ∈ S) :
      prob (D/q) (E i) ≤ Real.exp (-100*(n:ℝ)) := by
    obtain ⟨hf,hh⟩ := mem_product.mp hi
    apply light_tail F hp hu a.dpos a.npos
    · intro x y
      unfold light
      split
      next ht => linarith [Real.sqrt_nonneg D]
      next => rw [abs_zero]; positivity
    exact light_sum a hd _ _ ((mem_ball _).mp hf) ((mem_ball _).mp (mem_product.mp hh).1)
  apply (sum_le_card_nsmul S _ _ he).trans
  simpa [S,nsmul_eq_mul] using grid_budget a.npos

theorem grid_tail {F : SimpleGraph (Fin n)} [DecidableRel F.Adj] (a : Prepared F q D)
    (hd : 1 ≤ D) (hu : 4*(D/q) ≤ 1) :
    prob (D/q) (fun w => ¬ LightTests F (D/q) D w) ≤ Real.exp (-(n:ℝ)/50) / 8 := by
  apply (grid_tail_strong a hd hu).trans
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by norm_num)

end AKSChecks.Arcs.Draw
end
