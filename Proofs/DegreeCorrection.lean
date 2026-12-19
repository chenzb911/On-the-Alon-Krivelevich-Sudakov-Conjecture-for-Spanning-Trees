import ColourPerturbation

/- Deterministic degree correction for the sampled pair of colours. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs
open Sampling Paired Kernels
variable {n D : ℕ} {c : ℝ} {A J R : Edges n} {r : Fin n → ℕ}

namespace Correction
variable {U V W Z : Edges n} {e : ℝ}

theorem turn_disjoint (hdj : Disjoint J R) : Disjoint (turn J) (turn R) := by
  apply disjoint_left.mpr
  intro a ha hb
  exact disjoint_left.mp hdj (mem_turn a |>.mp ha) (mem_turn a |>.mp hb)

theorem patched_turn (J U V W Z : Edges n) :
    turn (patched J (U ∪ turn W) (V ∪ turn Z)) =
      patched (turn J) (W ∪ turn U) (Z ∪ turn V) := by
  ext a
  simp only [mem_turn,patched,mem_union,mem_sdiff,Prod.swap_swap]
  tauto

theorem row_union_bounds (U W : Edges n) (i : Fin n) :
    ((row U i).card:ℝ) ≤ (row (U ∪ turn W) i).card ∧
    ((row (U ∪ turn W) i).card:ℝ) ≤ (row U i).card + (col W i).card := by
  have he : row (U ∪ turn W) i = row U i ∪ row (turn W) i := filter_union _ _ _
  rw [he,← row_turn]
  exact ⟨Nat.cast_le.mpr (card_le_card subset_union_left),
    by exact_mod_cast card_union_le (row U i) (row (turn W) i)⟩

theorem patched_rows (hdj : Disjoint J R)
    (h₁ : RowChange J R U V D e) (h₂ : RowChange (turn J) (turn R) W Z D e)
    (i : Fin n) :
    (D:ℝ)-e ≤ (row (patched J (U ∪ turn W) (V ∪ turn Z)) i).card ∧
    ((row (patched J (U ∪ turn W) (V ∪ turn Z)) i).card:ℝ) ≤ D+e := by
  have hu : U ∪ turn W ⊆ J := union_subset h₁.del (by simpa using turn_subset h₂.del)
  have hv : V ∪ turn Z ⊆ R := union_subset h₁.ins (by simpa using turn_subset h₂.ins)
  have ht : ((row J i).card:ℝ) + (row V i).card = D + (row U i).card := by
    exact_mod_cast h₁.target i
  have ha := row_union_bounds U W i
  have hb := row_union_bounds V Z i
  rw [← entry_row]
  simp_rw [patched_entry hdj hu hv]
  rw [sum_add_distrib,sum_sub_distrib,entry_row,entry_row,entry_row]
  exact ⟨by linarith only [ha.2,hb.1,ht,h₂.del_col i],
    by linarith only [ha.1,hb.2,ht,h₂.ins_col i]⟩

end Correction

open Correction

theorem correct_colours (hn : 0 < n) (hd : 0 < D) (hc : 1 ≤ c)
    (hdj : Disjoint J R) (hj : Colour J D c) (hr : Colour R D c) :
    ∃ S ⊆ J ∪ R, Corrected S D (correctionConstant c * Real.sqrt D) := by
  obtain ⟨U,V,h₁⟩ := row_changes hn hd hc hj hr
  obtain ⟨W,Z,h₂⟩ := row_changes hn hd hc (colour_turn hj) (colour_turn hr)
  have hu : U ∪ turn W ⊆ J := union_subset h₁.del (by simpa using turn_subset h₂.del)
  have hv : V ∪ turn Z ⊆ R := union_subset h₁.ins (by simpa using turn_subset h₂.ins)
  let S := patched J (U ∪ turn W) (V ∪ turn Z)
  have he : correctionConstant c * Real.sqrt D = 8*budget D c := by
    unfold correctionConstant budget
    ring
  rw [he]
  have hb := budget_nonneg D c
  have hrow (i : Fin n) : (D:ℝ)-budget D c ≤ (row S i).card ∧
      ((row S i).card:ℝ) ≤ D+budget D c := patched_rows hdj h₁ h₂ i
  have hcol (i : Fin n) : (D:ℝ)-budget D c ≤ (col S i).card ∧
      ((col S i).card:ℝ) ≤ D+budget D c := by
    unfold S
    rw [← row_turn,patched_turn]
    apply patched_rows (turn_disjoint hdj) h₂
    simpa only [turn_twice] using h₁
  refine ⟨S,patched_subset hv,?_,?_,⟨?_,?_⟩,?_⟩
  · intro i
    linarith only [(hrow i).1,hb]
  · intro i
    linarith only [(hcol i).1,hb]
  · intro i
    linarith only [(hrow i).2,hb]
  · intro i
    linarith only [(hcol i).2,hb]
  · exact patched_close hdj hu hv (close_budget hc hj) h₁.del_op h₁.ins_op
      (bounded_turn h₂.del_op) (bounded_turn h₂.ins_op)

end AKSChecks.Arcs
end

