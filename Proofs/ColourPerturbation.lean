import ColourChanges

/- Overlaps between row and column corrections are counted only once.
The norm estimate uses entrywise domination before applying the four
operator bounds. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs
open Sampling Paired Kernels
variable {n D : ℕ} {c : ℝ} {A J R : Edges n} {r : Fin n → ℕ}

namespace Correction
variable {U V W Z : Edges n} {e : ℝ}

theorem dominated (hu : Bounded U e) (hv : Bounded V e)
    (K : Fin n → Fin n → ℝ) (hk : ∀ i j, |K i j| ≤ mat U i j + mat V i j)
    (f : Fin n → ℝ) : sqMass (op K f) ≤ (2*e)^2 * sqMass f := by
  let g : Fin n → ℝ := fun i => |f i|
  have hg : sqMass g = sqMass f := by simp only [g,sqMass,sq_abs]
  have hx (i : Fin n) :
      (op K f i)^2 ≤ (op (mat U) g i + op (mat V) g i)^2 := by
    have he : |op K f i| ≤ op (mat U) g i + op (mat V) g i := by
      rw [op,op,op,← sum_add_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro j _
      rw [abs_mul,← add_mul]
      exact mul_le_mul_of_nonneg_right (hk i j) (abs_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) he _
  apply (sum_le_sum (fun i _ => hx i)).trans
  apply (add_mass _ _).trans
  have hb := add_le_add (hu g) (hv g)
  rw [hg] at hb
  linarith only [hb]

theorem bounded_union (hu : Bounded U e) (hv : Bounded V e) : Bounded (U ∪ V) (2*e) := by
  apply dominated hu hv
  intro i j
  rw [abs_of_nonneg (nonneg_mat _ _ _)]
  by_cases h : (i,j) ∈ U <;> by_cases h' : (i,j) ∈ V <;> norm_num [mat,h,h']

def patched (J U V : Edges n) := (J \ U) ∪ V

theorem patched_entry (hdj : Disjoint J R) (hu : U ⊆ J) (hv : V ⊆ R) (i j : Fin n) :
    mat (patched J U V) i j = mat J i j - mat U i j + mat V i j := by
  rw [← deleted hu]
  by_cases h : (i,j) ∈ V
  · have h' := disjoint_left.mp hdj.symm (hv h)
    simp [patched,mat,h,h']
  · simp [patched,mat,h]

theorem patched_subset (hv : V ⊆ R) : patched J U V ⊆ J ∪ R :=
  union_subset_union sdiff_subset hv

theorem patched_close {d : ℝ} (hdj : Disjoint J R) (hu : U ∪ W ⊆ J) (hv : V ∪ Z ⊆ R)
    (hc : Close J d e) (hU : Bounded U e) (hV : Bounded V e)
    (hW : Bounded W e) (hZ : Bounded Z e) :
    Close (patched J (U ∪ W) (V ∪ Z)) d (8*e) := by
  let K := fun i j => mat (V ∪ Z) i j - mat (U ∪ W) i j
  have hk (i j : Fin n) : |K i j| ≤ mat (V ∪ Z) i j + mat (U ∪ W) i j := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (nonneg_mat _ _ _),abs_of_nonneg (nonneg_mat _ _ _)]
  intro f
  have he : op (centeredMat (patched J (U ∪ W) (V ∪ Z)) d) f =
      fun i => op (centeredMat J d) f i + op K f i := by
    funext i
    rw [op,op,op,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [centeredMat,patched_entry hdj hu hv,centeredMat]
    unfold K
    ring
  rw [he]
  apply (add_mass _ _).trans
  have hb := dominated (bounded_union hV hZ) (bounded_union hU hW) K hk f
  have hf : 0 ≤ sqMass f := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hc f,hb,mul_nonneg (sq_nonneg e) hf]

theorem budget_nonneg (D c : ℝ) : 0 ≤ budget D c := by
  unfold budget
  positivity

theorem close_budget (hc : 1 ≤ c) (h : Colour J D c) : Close J D (budget D c) := by
  have he : c*Real.sqrt D ≤ budget D c :=
    mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)
  have hc' : 0 ≤ c := by linarith
  intro f
  exact (h.close f).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) he 2) (sum_nonneg fun _ _ => sq_nonneg _))

end Correction

end AKSChecks.Arcs
end

