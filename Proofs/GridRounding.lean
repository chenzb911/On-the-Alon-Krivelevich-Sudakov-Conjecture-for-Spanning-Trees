import GridBall

/- Directed rounding of each coordinate preserves a one-sided linear
bound. Apply it to the two arguments in succession. -/
open Finset
noncomputable section
namespace AKSChecks.Arcs.Grid
open Paired
variable {n : ℕ}

def round (x a : ℝ) : ℤ := if 0 ≤ a then ⌈x⌉ else ⌊x⌋

theorem round_mul (x a : ℝ) : x*a ≤ (round x a:ℝ)*a := by
  unfold round
  split
  next h => exact mul_le_mul_of_nonneg_right (Int.le_ceil x) h
  next h => exact mul_le_mul_of_nonpos_right (Int.floor_le x) (le_of_not_ge h)

theorem round_sq (x a : ℝ) : (round x a:ℝ)^2 ≤ 2*x^2 + 2 := by
  have h : x-1 ≤ (round x a:ℝ) ∧ (round x a:ℝ) ≤ x+1 := by
    unfold round
    split
    · constructor <;> linarith [Int.le_ceil x,Int.ceil_lt_add_one x]
    · constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x]
  set z := (round x a:ℝ)
  nlinarith [sq_nonneg (2*x-z),mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]

theorem round_ball (u a : Fin n → ℝ) (hu : sqMass u ≤ n) :
    (fun i => round (u i) (a i)) ∈ ball n := by
  rw [mem_ball,sqMass]
  apply (sum_le_sum (s := univ) (fun i _ => round_sq (u i) (a i))).trans
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold sqMass at hu
  linarith

theorem switch (B : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) :
    pair B u v = pair (fun i j => B j i) v u := by
  simp only [pair,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem round_left (B : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) (hu : sqMass u ≤ n) :
    ∃ f ∈ ball n, pair B u v ≤ pair B (fun i => (f i:ℝ)) v := by
  refine ⟨_,round_ball u (op B v) hu,?_⟩
  exact sum_le_sum fun i _ => round_mul (u i) (op B v i)

theorem ball_bound (B : Fin n → Fin n → ℝ) {C : ℝ}
    (h : ∀ f ∈ ball n, ∀ g ∈ ball n,
      |∑ i, (f i:ℝ) * op B (fun j => (g j:ℝ)) i| ≤ C*n)
    (u v : Fin n → ℝ) (hu : sqMass u ≤ n) (hv : sqMass v ≤ n) :
    pair B u v ≤ C*n := by
  obtain ⟨f,hf,h₁⟩ := round_left B u v hu
  apply h₁.trans
  rw [switch]
  obtain ⟨g,hg,h₂⟩ := round_left (fun i j => B j i) v (fun i => f i) hv
  apply h₂.trans
  rw [switch]
  exact (le_abs_self _).trans (h f hf g hg)

end AKSChecks.Arcs.Grid
end
