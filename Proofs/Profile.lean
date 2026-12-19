import Walk

/- The common mass profile in Sections 3 and 4. Every set of integer
layers below is an arbitrary finite set, never a numerical sample. -/
open Finset
noncomputable section
namespace AKSChecks.Profile

def dyad (i j : ℤ) := (1/2:ℝ)^((i-j).natAbs)
def smooth (S : Finset ℤ) (m : ℤ → ℝ) (j : ℤ) := ∑ i ∈ S, dyad i j * m i

theorem dyad_pos (i j : ℤ) : 0 < dyad i j := by unfold dyad; positivity
theorem dyad_le (i j : ℤ) : dyad i j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem dyad_symm (i j : ℤ) : dyad i j = dyad j i := by
  unfold dyad
  rw [show i-j = -(j-i) by ring, Int.natAbs_neg]

theorem dyad_sum (S : Finset ℤ) (j : ℤ) : ∑ i ∈ S, dyad i j ≤ 3 := by
  let N := S.sup (fun i => (i-j).natAbs)
  let T (k : ℕ) : Finset ℤ := {j+(k:ℤ)+1, j-(k:ℤ)-1}
  have hsub : S ⊆ insert j ((range N).biUnion T) := by
    intro i hi
    have hb : (i-j).natAbs ≤ N := le_sup (f := fun t => (t-j).natAbs) hi
    by_cases h : i = j
    · exact mem_insert.mpr (.inl h)
    apply mem_insert.mpr
    right
    apply mem_biUnion.mpr
    refine ⟨(i-j).natAbs-1, mem_range.mpr (by omega), ?_⟩
    simp only [T, mem_insert, mem_singleton]
    omega
  have hpair (k : ℕ) : ∑ i ∈ T k, dyad i j = 2 * (1/2:ℝ)^(k+1) := by
    have hne : j+(k:ℤ)+1 ≠ j-(k:ℤ)-1 := by omega
    rw [show T k = _ from rfl, sum_pair hne]
    unfold dyad
    rw [show (j+(k:ℤ)+1-j).natAbs = k+1 by omega,
        show (j-(k:ℤ)-1-j).natAbs = k+1 by omega, two_mul]
  have hj : j ∉ (range N).biUnion T := by
    simp only [T, mem_biUnion, mem_insert, mem_singleton, not_exists, not_and]
    intro k _
    omega
  apply (sum_le_sum_of_subset_of_nonneg (f := fun i => dyad i j) hsub
    (fun i _ _ => (dyad_pos _ _).le)).trans
  rw [sum_insert hj, show dyad j j = 1 by simp [dyad]]
  have hsum := Paired.union_bound ((range N).biUnion T) (fun i => dyad i j)
    (fun _ => (dyad_pos _ _).le) (range N) T (fun _ hi => mem_biUnion.mp hi)
  simp_rw [hpair] at hsum
  rw [← mul_sum] at hsum
  linarith [Messages.half_sum N]

theorem change_layer (i j h : ℤ) (b : ℕ) (hd : (h-j).natAbs ≤ b) :
    dyad i j ≤ 2^b * dyad i h := by
  have hle : (i-h).natAbs ≤ (i-j).natAbs + b := by omega
  have hp := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) hle
  apply le_trans _ (mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ 2^b))
  unfold dyad
  rw [pow_add, mul_comm ((1/2:ℝ)^_), ← mul_assoc, ← mul_pow]
  norm_num

theorem smooth_shift (S : Finset ℤ) {m : ℤ → ℝ} (hm : ∀ i ∈ S, 0 ≤ m i)
    (j h : ℤ) (b : ℕ) (hd : (h-j).natAbs ≤ b) :
    smooth S m j ≤ 2^b * smooth S m h := by
  unfold smooth
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (change_layer i j h b hd) (hm i hi)

theorem smooth_total (S J : Finset ℤ) {m : ℤ → ℝ} (hm : ∀ i ∈ S, 0 ≤ m i) :
    ∑ j ∈ J, smooth S m j ≤ 3 * ∑ i ∈ S, m i := by
  unfold smooth
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (hm i hi)
  simp_rw [dyad_symm i]
  exact dyad_sum J i

theorem normalized_shift (S : Finset ℤ) {m : ℤ → ℝ} (hm : ∀ i ∈ S, 0 ≤ m i)
    {n : ℝ} (hn : 0 < n) (j : ℤ) (k a i : ℕ) (ha : a < k+1) (hi : i < k+1) :
    smooth S m (Messages.layer j a i) / n ≤ 2^(k+1) * (smooth S m j / n) := by
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (smooth_shift S hm _ j (k+1) (by unfold Messages.layer; omega)) hn.le

theorem smooth_bounds (S : Finset ℤ) {m : ℤ → ℝ} (hm : ∀ i ∈ S, 0 ≤ m i)
    (j : ℤ) : 0 ≤ smooth S m j ∧ smooth S m j ≤ ∑ i ∈ S, m i :=
  ⟨sum_nonneg fun i hi => mul_nonneg (dyad_pos i j).le (hm i hi),
   sum_le_sum fun i hi => mul_le_of_le_one_left (hm i hi) (dyad_le _ _)⟩


open Paired

/-- The target sets use the coordinate system of the parent block.
Only their cardinalities enter the two occupancy hypotheses. -/
structure Targets (B : Type*) (X : B → Type*) where
  root : B
  layers : Finset ℤ
  count : ℤ → ℝ
  Z : (b : B) → ℤ → Finset (X b)

namespace Targets

variable {B : Type*} {X : B → Type*} [DecidableEq B] [Fintype B]
  [∀ b, Fintype (X b)] [∀ b, DecidableEq (X b)] (t : Targets B X)

def M (j : ℤ) := smooth t.layers t.count j
def n : ℝ := Fintype.card (X t.root)
def u (j : ℤ) := t.M j / t.n
def μ (b : B) : ℝ := if b = t.root then 1/t.n else 0
def U (b : B) (j : ℤ) (x : X b) : ℝ :=
  smooth t.layers (fun i => if x ∈ t.Z b i then 1 else 0) j +
    (if b = t.root then t.u j else 0)

structure Occupancy (m : ℝ) : Prop where
  hn : 0 < t.n
  cnt : ∀ i ∈ t.layers, 0 ≤ t.count i
  size : ∑ i ∈ t.layers, t.count i ≤ t.n
  volume : ∑ i ∈ t.layers, t.count i ≤ 2*m
  once : ∀ b, ∀ i ∈ t.layers, ((t.Z b i).card : ℝ) ≤ t.count i
  twice : ∀ i ∈ t.layers, ∑ b, ((t.Z b i).card : ℝ) ≤ 2 * t.count i

variable {t} {m : ℝ} (h : t.Occupancy m)
include h

omit [∀ b, DecidableEq (X b)] [DecidableEq B] in
theorem M_bounds (j : ℤ) : 0 ≤ t.M j ∧ t.M j ≤ t.n :=
  ⟨(smooth_bounds _ h.cnt j).1, (smooth_bounds _ h.cnt j).2.trans h.size⟩

theorem uniform_bound (b : B) (j : ℤ) (x : X b) :
    0 ≤ t.U b j x ∧ t.U b j x ≤ 4 := by
  have hu : 0 ≤ t.u j ∧ t.u j ≤ 1 :=
    ⟨div_nonneg (M_bounds h j).1 h.hn.le, (div_le_one h.hn).mpr (M_bounds h j).2⟩
  let c := fun i => if x ∈ t.Z b i then (1:ℝ) else 0
  have hp : 0 ≤ smooth t.layers c j := (smooth_bounds _ (m := c)
    (fun i _ => by unfold c; split <;> norm_num) j).1
  have hb : smooth t.layers c j ≤ 3 := by
    apply le_trans _ (dyad_sum t.layers j)
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (dyad_pos i j).le
      (by unfold c; split <;> norm_num)
  change 0 ≤ smooth t.layers c j + _ ∧ smooth t.layers c j + _ ≤ _
  split <;> constructor <;> linarith [hu.1,hu.2]

omit h [Fintype B] in
theorem mass_formula (t : Targets B X) (b : B) (j : ℤ) :
    mass (t.U b j) = smooth t.layers (fun i => ((t.Z b i).card : ℝ)) j +
      if b = t.root then (Fintype.card (X b) : ℝ) * t.u j else 0 := by
  unfold mass U smooth
  rw [sum_add_distrib, sum_comm]
  simp only [← mul_sum, sum_boole, filter_mem_eq_inter, univ_inter, sum_const,
    card_univ, nsmul_eq_mul]
  simp only [mul_ite, mul_zero]

theorem root_mass (j : ℤ) : mass (t.U t.root j) ≤ 2 * t.M j := by
  rw [mass_formula, if_pos rfl]
  have he : (Fintype.card (X t.root) : ℝ) * t.u j = t.M j :=
    mul_div_cancel₀ _ h.hn.ne'
  rw [he, two_mul]
  apply add_le_add_right
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h.once _ i hi) (dyad_pos i j).le

theorem layer_mass (j : ℤ) : ∑ b, mass (t.U b j) ≤ 3 * t.M j := by
  simp_rw [mass_formula, smooth]
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), sum_comm]
  have he : (Fintype.card (X t.root) : ℝ) * t.u j = t.M j :=
    mul_div_cancel₀ _ h.hn.ne'
  rw [he]
  have hh : ∑ i ∈ t.layers, ∑ b, dyad i j * ((t.Z b i).card : ℝ) ≤ 2 * t.M j := by
    unfold M smooth
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.twice i hi) (dyad_pos i j).le
  linarith

theorem layer_energy (j : ℤ) (hp : 0 < t.M j) :
    ∑ b, (sqMass (t.U b j) + (1 / t.u j) * (t.μ b * (mass (t.U b j))^2)) ≤
      16 * t.M j := by
  have hsq (b : B) : sqMass (t.U b j) ≤ 4 * mass (t.U b j) := by
    unfold sqMass mass
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    obtain ⟨ha,hb⟩ := uniform_bound h b j x
    nlinarith
  have hs := sum_le_sum (s := univ) fun b _ => hsq b
  rw [← mul_sum] at hs
  have hr := root_mass h j
  have h0 : 0 ≤ mass (t.U t.root j) := sum_nonneg fun x _ => (uniform_bound h _ _ x).1
  have hR : (1 / t.u j) * (t.μ t.root * (mass (t.U t.root j))^2) ≤ 4 * t.M j := by
    rw [μ, if_pos rfl, u, one_div, inv_div, ← mul_assoc, div_mul_div_comm,
      mul_comm (t.M j) t.n, mul_div_mul_left _ _ h.hn.ne', one_div, inv_mul_le_iff₀ hp]
    nlinarith [pow_le_pow_left₀ h0 hr 2]
  rw [sum_add_distrib, sum_eq_single_of_mem (f := fun b => (1 / t.u j) * (t.μ b * (mass (t.U b j))^2)) t.root (mem_univ _)]
  · linarith [layer_mass h j]
  · intro b _ hb
    simp [μ,hb]

theorem target_budget (J : Finset ℤ) (hp : ∀ j ∈ J, 0 < t.M j) :
    ∑ j ∈ J, ∑ b, (sqMass (t.U b j) + (1 / t.u j) * (t.μ b * (mass (t.U b j))^2)) ≤
      96 * m := by
  apply (sum_le_sum (fun j hj => layer_energy h j (hp j hj))).trans
  rw [← mul_sum]
  have he : ∑ j ∈ J, t.M j ≤ 3 * ∑ i ∈ t.layers, t.count i := smooth_total _ _ h.cnt
  linarith [h.volume]

end Targets
end AKSChecks.Profile
end
