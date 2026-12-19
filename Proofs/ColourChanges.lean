import ColourSelection

/- Select the two signs separately, then repeat on the transposed
matrices. All demands use the original row and column sums. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs
open Sampling Paired Kernels
variable {n D : ℕ} {c : ℝ} {A J R : Edges n} {r : Fin n → ℕ}

namespace Correction

def turn (A : Edges n) := A.image Prod.swap

@[simp]
theorem mem_turn (e : Fin n × Fin n) : e ∈ turn A ↔ e.swap ∈ A := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    simpa using ha
  · exact fun h => mem_image.mpr ⟨e.swap,h,Prod.swap_swap _⟩

@[simp]
theorem turn_twice (A : Edges n) : turn (turn A) = A := by
  ext
  simp

theorem turn_subset {B : Edges n} (h : A ⊆ B) : turn A ⊆ turn B :=
  image_mono Prod.swap h

@[simp]
theorem mat_turn (A : Edges n) (i j : Fin n) : mat (turn A) i j = mat A j i := by
  simp [mat]

@[simp]
theorem row_turn (A : Edges n) (i : Fin n) : (row (turn A) i).card = (col A i).card := by
  apply Nat.cast_injective (R := ℝ)
  rw [← entry_row,← entry_col]
  simp only [mat_turn]

@[simp]
theorem col_turn (A : Edges n) (i : Fin n) : (col (turn A) i).card = (row A i).card := by
  simpa only [turn_twice] using (row_turn (turn A) i).symm

theorem colour_turn (h : Colour A D c) : Colour (turn A) D c := by
  refine ⟨fun i => by rw [row_turn]; exact h.cols i,fun i => by rw [col_turn]; exact h.rows i,
    ⟨fun i => by rw [row_turn]; exact h.upper.2 i,fun i => by rw [col_turn]; exact h.upper.1 i⟩,?_⟩
  intro f
  simpa only [sqMass,op,centeredMat,mat_turn] using transpose (centeredMat A D) h.close f

theorem bounded_turn {e : ℝ} (h : Bounded A e) : Bounded (turn A) e := by
  intro f
  simpa only [sqMass,op,mat_turn] using transpose (mat A) h f

theorem second_moment (hn : 0 < n) (ha : Colour A D c) :
    (∑ i, (((row A i).card:ℝ)-D)^2) ≤ c^2*D*n := by
  have he (i : Fin n) : op (centeredMat A D) (fun _ => 1) i = ((row A i).card:ℝ)-D := by
    simp only [op,centeredMat,mul_one,sum_sub_distrib,entry_row,sum_const,nsmul_eq_mul,
      card_univ,Fintype.card_fin]
    rw [mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity)]
  have h := ha.close (fun _ => 1)
  simp only [sqMass,he,one_pow,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_one] at h
  rw [mul_pow,Real.sq_sqrt (by positivity)] at h
  exact h

theorem excess {a b : ℕ} (h : (a:ℝ) - b ≤ D/8) :
    ((a-b:ℕ):ℝ) ≤ D/8 ∧ ((a-b:ℕ):ℝ)^2 ≤ ((a:ℝ)-b)^2 := by
  by_cases hab : b ≤ a
  · rw [Nat.cast_sub hab]
    exact ⟨h,le_rfl⟩
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hab),Nat.cast_zero,zero_pow (by decide : 2≠0)]
    exact ⟨by positivity,sq_nonneg _⟩

structure RowChange (J R U V : Edges n) (D : ℕ) (e : ℝ) : Prop where
  del : U ⊆ J
  ins : V ⊆ R
  target : ∀ i, (row J i).card + (row V i).card = D + (row U i).card
  del_col : ∀ j, ((col U j).card:ℝ) ≤ e
  ins_col : ∀ j, ((col V j).card:ℝ) ≤ e
  del_op : Bounded U e
  ins_op : Bounded V e

theorem row_changes (hn : 0 < n) (hd : 0 < D) (hc : 1 ≤ c)
    (hj : Colour J D c) (hr : Colour R D c) :
    ∃ U V, RowChange J R U V D (budget D c) := by
  have hu (i : Fin n) := excess (D := D) (a := (row J i).card) (b := D)
    (by linarith only [hj.upper.1 i])
  have hv (i : Fin n) := excess (D := D) (a := D) (b := (row J i).card)
    (by linarith only [hj.rows i])
  have h₂ := second_moment hn hj
  obtain ⟨U,hU,hdU,hcU,hoU⟩ := selection hn hd hc hj
    (r := fun i => (row J i).card-D) (fun i => (hu i).1)
    ((sum_le_sum (fun i _ => (hu i).2)).trans h₂)
  obtain ⟨V,hV,hdV,hcV,hoV⟩ := selection hn hd hc hr
    (r := fun i => D-(row J i).card) (fun i => (hv i).1)
    ((sum_le_sum (fun i _ => (hv i).2.trans_eq (sub_sq_comm _ _))).trans h₂)
  refine ⟨U,V,hU,hV,?_,hcU,hcV,hoU,hoV⟩
  intro i
  rw [hdU,hdV]
  omega

end Correction

end AKSChecks.Arcs
end

