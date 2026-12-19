import RegularFactor
import HostParameters

/- The cut estimate and transpose norm follow from the same real
operator bound. Matrices are represented by finite sets of arcs. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs
open Sampling Paired Kernels
variable {n : ℕ} {A S : Edges n} {D ξ E : ℝ}

def mat (A : Edges n) (x y : Fin n) : ℝ := if (x,y) ∈ A then 1 else 0
def centeredMat (A : Edges n) (D : ℝ) (x y : Fin n) := mat A x y - D/n
def Close (A : Edges n) (D E : ℝ) : Prop :=
  ∀ f, sqMass (op (centeredMat A D) f) ≤ E^2 * sqMass f

theorem entry_row (A : Edges n) (x : Fin n) :
    ∑ y, mat A x y = ((row A x).card:ℝ) := by
  have h : (univ.filter fun y => (x,y) ∈ A).card = (row A x).card := by
    apply card_bij (fun y _ => (x,y))
    · exact fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).2,rfl⟩
    · exact fun _ _ _ _ he => (Prod.mk.inj he).2
    · rintro ⟨i,j⟩ h
      obtain ⟨ha,hi⟩ := mem_filter.mp h
      change i = x at hi
      subst i
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
  simp [mat,← sum_filter,h]

theorem entry_col (A : Edges n) (y : Fin n) :
    ∑ x, mat A x y = ((col A y).card:ℝ) := by
  have h : (univ.filter fun x => (x,y) ∈ A).card = (col A y).card := by
    apply card_bij (fun x _ => (x,y))
    · exact fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).2,rfl⟩
    · exact fun _ _ _ _ he => (Prod.mk.inj he).1
    · rintro ⟨i,j⟩ h
      obtain ⟨ha,hj⟩ := mem_filter.mp h
      change j = y at hj
      subst j
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
  simp [mat,← sum_filter,h]

theorem entry_block (A : Edges n) (X Y : Finset (Fin n)) :
    ∑ x ∈ X, ∑ y ∈ Y, mat A x y = ((block A X Y).card:ℝ) := by
  rw [← block_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  have h : (Y.filter fun y => (x,y) ∈ A).card = (block A {x} Y).card := by
    apply card_bij (fun y _ => (x,y))
    · exact fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).2,mem_singleton_self _,(mem_filter.mp hy).1⟩
    · exact fun _ _ _ _ he => (Prod.mk.inj he).2
    · rintro ⟨i,j⟩ h
      obtain ⟨ha,hi,hj⟩ := mem_filter.mp h
      have hx : i = x := mem_singleton.mp hi
      subst i
      exact ⟨j,mem_filter.mpr ⟨hj,ha⟩,rfl⟩
  simp [mat,← sum_filter,h]

theorem transpose (K : Fin n → Fin n → ℝ) (hk : ∀ f, sqMass (op K f) ≤ E^2 * sqMass f)
    (f : Fin n → ℝ) : sqMass (op (fun x y => K y x) f) ≤ E^2 * sqMass f := by
  let g := op (fun x y => K y x) f
  have he : ∑ i, f i * op K g i = sqMass g := by
    simp only [op,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp_rw [← mul_assoc,mul_comm (f _)]
    rw [← sum_mul]
    exact (sq (g j)).symm
  have h := sum_mul_sq_le_sq_mul_sq univ f (op K g)
  rw [he] at h
  have hp : 0 ≤ sqMass f := sum_nonneg fun _ _ => sq_nonneg _
  by_cases hg : 0 < sqMass g
  · apply le_of_mul_le_mul_right _ hg
    exact (le_of_eq (sq (sqMass g)).symm).trans (h.trans
      ((mul_le_mul_of_nonneg_left (hk g) hp).trans_eq (by ring)))
  · exact (le_of_not_gt hg).trans (mul_nonneg (sq_nonneg _) hp)

def ind (X : Finset (Fin n)) (x : Fin n) : ℝ := if x ∈ X then 1 else 0
theorem norm_ind (X : Finset (Fin n)) : sqMass (ind X) = X.card := by
  simp [sqMass,ind,ite_pow,← sum_filter]

theorem mixing (h : Close A D (ξ*D)) (hd : 0 ≤ D) (hx : 0 ≤ ξ) : Mix A D ξ := by
  intro X Y
  let g := op (centeredMat A D) (ind Y)
  have he : ∑ i, ind X i * g i = ((block A X Y).card:ℝ) - D*(X.card:ℝ)*Y.card/n := by
    simp only [g,op,ind,mul_ite,ite_mul,mul_one,one_mul,zero_mul,mul_zero,← sum_filter,
      filter_mem_eq_inter,univ_inter,centeredMat,sum_sub_distrib,sum_const,nsmul_eq_mul,entry_block]
    ring
  have hb := sum_mul_sq_le_sq_mul_sq univ (ind X) g
  rw [he] at hb
  have hi : 0 ≤ sqMass (ind X) := sum_nonneg fun _ _ => sq_nonneg _
  have hj := hb.trans (mul_le_mul_of_nonneg_left (h (ind Y)) hi)
  rw [norm_ind,show (∑ i, ind X i ^ 2) = (X.card:ℝ) from norm_ind X] at hj
  have hp : ((block A X Y).card:ℝ) - D*(X.card:ℝ)*Y.card/n ≤ ξ*D*Real.sqrt (X.card*Y.card:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact hj.trans_eq (by ring)
  exact (sub_le_iff_le_add.mp hp).trans_eq (by ring)

end AKSChecks.Arcs
end
