import CutInclusion
import LightRectangles
import DrawDegrees

/- All colours and both directions use one set of candidate edges.
An edge counted by an oriented cut occurs at most once. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw
open Paired Paired.Seeds ProductLaw Rings
variable {n : ℕ} {p q D : ℝ}

def cutConstant : ℝ := 10^6

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def fails (D : ℝ) (X Y : Finset (Fin n)) (w : Ω n) :=
  ∃ r : ℝ, 1 ≤ r ∧ r^3 ≤ D ∧ ∃ red : Bool,
    cutConstant*(D*X.card*Y.card/n+X.card+Y.card+D/r^2*X.card+r*Y.card) <
      max ((block (arcs G red w) X Y).card:ℝ) ((block (arcs G red w) Y X).card:ℝ)

namespace CutTail

def candidates (X Y : Finset (Fin n)) :=
  ((X ×ˢ Y).filter fun e => G.Adj e.1 e.2).image Light.key

theorem swap_candidates (X Y : Finset (Fin n)) :
    candidates G X Y = candidates G Y X := by
  suffices ∀ X Y, candidates G X Y ⊆ candidates G Y X from
    Subset.antisymm (this X Y) (this Y X)
  intro X Y e he
  obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp he
  obtain ⟨h,hg⟩ := mem_filter.mp h
  obtain ⟨hi,hj⟩ := mem_product.mp h
  exact mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,hg.symm⟩,Sym2.eq_swap⟩

theorem block_le (X Y : Finset (Fin n)) (w : Ω n) (red : Bool) :
    (block (arcs G red w) X Y).card ≤ (kept (candidates G X Y) w).card := by
  apply card_le_card_of_injOn Light.key
  · intro e he
    obtain ⟨ha,hx,hy⟩ := mem_filter.mp he
    obtain ⟨hg,hw⟩ := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hg⟩,rfl⟩,
      fun h => code_ne_zero _ _ (hw.symm.trans h)⟩
  · have ha : Oriented (arcs G red w) := by
      apply orient_sub (arcs_oriented G w)
      cases red
      · exact subset_union_right
      · exact subset_union_left
    rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl he
    rcases Sym2.eq_iff.mp he with he|he
    · exact Prod.ext he.1 he.2
    · change i = l ∧ j = k at he
      obtain ⟨rfl,rfl⟩ := he
      exact (ha i j (mem_filter.mp hij).1 (mem_filter.mp hkl).1).elim

theorem mean_bound (a : Prepared G q D) (X Y : Finset (Fin n)) :
    D/q * (candidates G X Y).card ≤
      D*X.card*Y.card/n + Real.sqrt ((X.card:ℝ)*Y.card) := by
  have hd := a.dpos
  have hq := a.qpos
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le)
    (show 0 ≤ D/q by positivity)).trans
  have he : (D/q)*(((X ×ˢ Y).filter fun e => G.Adj e.1 e.2).card:ℝ) =
      ∑ i ∈ X, ∑ j ∈ Y, Light.mean G q D i j := by
    rw [← sum_boole,sum_product]
    simp only [Light.mean,SimpleGraph.adjMatrix_apply,mul_sum]
  rw [he]
  let K := fun i j => Light.mean G q D i j - D/n
  let g := op K (ind Y)
  have hsum : ∑ i, ind X i*g i = (∑ i ∈ X, ∑ j ∈ Y, Light.mean G q D i j) -
      D*X.card*Y.card/n := by
    simp only [g,op,K,ind,mul_ite,ite_mul,mul_one,one_mul,zero_mul,mul_zero,← sum_filter,
      filter_mem_eq_inter,univ_inter,sum_sub_distrib,sum_const,nsmul_eq_mul]
    ring
  have hh := sum_mul_sq_le_sq_mul_sq univ (ind X) g
  have hu := hh.trans (mul_le_mul_of_nonneg_left (Light.scaled_norm a (ind Y))
    (show 0 ≤ sqMass (ind X) from sum_nonneg fun _ _ => sq_nonneg _))
  rw [norm_ind,show ∑ i, ind X i ^ 2 = (X.card:ℝ) from norm_ind X,hsum] at hu
  rw [add_comm,← sub_le_iff_le_add]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  linarith only [hu,show 0 ≤ (X.card:ℝ)*Y.card by positivity]

end CutTail

end AKSChecks.Arcs.Draw
end

