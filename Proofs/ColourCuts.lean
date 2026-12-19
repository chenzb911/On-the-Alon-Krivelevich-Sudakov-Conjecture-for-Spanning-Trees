import SparseHost

/- The unit-capacity selection for an arbitrary collection of rows. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs
open Sampling Paired Kernels
variable {n D : ℕ} {c : ℝ} {A J R : Edges n} {r : Fin n → ℕ}

structure Colour (A : Edges n) (D c : ℝ) : Prop where
  rows : ∀ i, 7*D/8 ≤ (row A i).card
  cols : ∀ j, 7*D/8 ≤ (col A j).card
  upper : Small A (9*D/8)
  close : Close A D (c*Real.sqrt D)

def correctionConstant (c : ℝ) : ℝ := 64*c^2

def capacity (c : ℝ) (r : Fin n → ℕ) :=
  ⌈c^2 + 4 * (∑ i, (r i : ℝ)) / n⌉₊

theorem capacity_ge (c : ℝ) (r : Fin n → ℕ) :
    c^2 + 4 * (∑ i, (r i : ℝ)) / n ≤ (capacity c r : ℝ) :=
  Nat.le_ceil _

theorem capacity_le (c : ℝ) (r : Fin n → ℕ) :
    (capacity c r : ℝ) ≤ c^2 + 1 + 4 * (∑ i, (r i : ℝ)) / n := by
  unfold capacity
  exact (Nat.ceil_lt_add_one (by positivity)).le.trans_eq (by ring)

theorem small_cut_number {d x y N m : ℝ}
    (hd : 0 < d) (hn : 0 < N) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 4*y ≤ N)
    (hl : 3*d/4*x ≤ m)
    (hu : m ≤ d*(x*y/N + c*Real.sqrt d/d*Real.sqrt (x*y))) :
    d*x ≤ 4*c^2*y := by
  by_cases hxp : 0 < x
  · have hf : x*y/N ≤ x/4 := by
      apply (div_le_iff₀ hn).mpr
      linarith only [mul_le_mul_of_nonneg_left hs hx]
    rw [mul_add,← mul_assoc d, mul_div_cancel₀ _ hd.ne'] at hu
    have ht : d*x/2 ≤ c*Real.sqrt d * Real.sqrt (x*y) := by
      linarith only [hl,hu,mul_le_mul_of_nonneg_left hf hd.le]
    have hb := pow_le_pow_left₀ (by positivity) ht 2
    rw [mul_pow (c*_),Real.sq_sqrt (by positivity),mul_pow c,Real.sq_sqrt hd.le] at hb
    apply le_of_mul_le_mul_right _ (show 0 < d*x by positivity)
    linarith only [hb]
  · rw [le_antisymm (le_of_not_gt hxp) hx,mul_zero]
    positivity

theorem colour_select (hn : 0 < n) (hd : 0 < D) (hc : 1 ≤ c)
    (ha : Colour A D c) (hr : ∀ i, (r i : ℝ) ≤ D/8) :
    ∃ S ⊆ A, (∀ i, (row S i).card = r i) ∧ ∀ j, (col S j).card ≤ capacity c r := by
  refine correct_rows (b := fun _ => capacity c r) ?_
  intro Y
  let X := deficient A r Y
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd' : (0:ℝ) < D := by exact_mod_cast hd
  have hb := capacity_ge c r
  suffices (∑ i ∈ X, (r i : ℝ)) ≤ (capacity c r : ℝ) * Y.card by
    rw [sum_const,smul_eq_mul,mul_comm]
    exact_mod_cast this
  by_cases hs : 4*(Y.card : ℝ) ≤ n
  · have hl : 3*(D:ℝ)/4*X.card ≤ ((block A X Y).card:ℝ) := by
      rw [← block_sum,Nat.cast_sum,mul_comm,← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro i hi
      have hmem := (mem_filter.mp hi).2
      have hrow := row_block A {i} Y
      rw [sum_singleton] at hrow
      have ha' : ((block A {i} Y).card:ℝ) + (r i:ℝ) ≥ (row A i).card := by
        exact_mod_cast (show (row A i).card ≤ (block A {i} Y).card + r i by omega)
      linarith only [ha',ha.rows i,hr i]
    have hc' : 0 ≤ c := by linarith
    have hm := mixing (ξ := c*Real.sqrt D/D)
      (show Close A D (c*Real.sqrt D / D * D) by
        rw [div_mul_cancel₀ _ hd'.ne']; exact ha.close) hd'.le (by positivity) X Y
    have hf := small_cut_number hd' hn' (by positivity) (by positivity) hs hl hm
    have hu : (∑ i ∈ X, (r i : ℝ)) ≤ ∑ _i ∈ X, (D:ℝ)/8 :=
      sum_le_sum fun i _ => hr i
    rw [sum_const,nsmul_eq_mul] at hu
    have hbc : c^2 ≤ capacity c r := (le_add_of_nonneg_right (by positivity)).trans hb
    linarith only [hf,hu,mul_le_mul_of_nonneg_right hbc (Nat.cast_nonneg (α := ℝ) Y.card),
      mul_nonneg (sq_nonneg c) (Nat.cast_nonneg (α := ℝ) Y.card)]
  · have ht := (show 4 * (∑ i, (r i : ℝ)) / n ≤ capacity c r from
        (le_add_of_nonneg_left (sq_nonneg c)).trans hb)
    have ht' := (div_le_iff₀ hn').mp ht
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ X)
      (fun i _ _ => Nat.cast_nonneg (α := ℝ) (r i))).trans
    linarith only [ht',mul_le_mul_of_nonneg_left (le_of_not_ge hs)
      (Nat.cast_nonneg (α := ℝ) (capacity c r))]

end AKSChecks.Arcs
end

