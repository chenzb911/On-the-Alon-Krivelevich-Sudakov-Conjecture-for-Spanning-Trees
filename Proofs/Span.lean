import Matches

/- The distance charged to a partner comes from its actual layers.
For a known target it suffices to use a witnessing occurrence, which
need not be the nearest occurrence of that label. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports
open Geometry Geometry.Rooting Paired Paired.Seeds Profile
variable {V : Type*} [DecidableEq V] [Fintype V]

structure Layout (V : Type*) [DecidableEq V] [Fintype V] where
  q : Eliminate.Tree V
  F : Finset (V × V)
  levels : V → Finset ℤ
  tier : V → ℤ
  H : V → ℕ
  size : V → ℝ
  heights : height_ok q H
  child : ∀ e ∈ edges q, tier e ∈ levels e
  parent : ∀ e ∈ edges q, tier e ∈ levels (q.parent e)
  width : ∀ v, ∀ i ∈ levels v, ∀ j ∈ levels v, (i-j).natAbs < (levels v).card
  conflict : ∀ x y, near F x y → ∃ i ∈ levels x, ∃ j ∈ levels y, (i-j).natAbs ≤ 1
  forbidden : ∀ x y, x ≠ y → ∀ i ∈ levels x, i ∈ levels y → near F x y
  size1 : ∀ e ∈ edges q, 1 ≤ size e
  list : ∀ e ∈ edges q,
    (((edges q).filter fun i => q.parent i = q.parent e ∧ tier i = tier e).card : ℝ) ≤ size e

namespace Layout
variable (L : Layout V) (U : Finset V) {R : Finset V} {e x y : V}
local notation "Q" => tree (Layout.q L) U

theorem path_step {x : V} (hx : x ∈ R) (hR : R ⊆ edges L.q) :
    (Q).path R x = insert x ((Q).path R ((L.q.move U).parent x)) ∧
      x ∉ (Q).path R ((L.q.move U).parent x) := by
  have hn : x ≠ (L.q.move U).root := (mem_erase.mp (hR hx)).1
  constructor
  · ext i
    simp only [path,mem_filter,mem_insert]
    constructor
    · rintro ⟨hi,hm⟩
      cases (L.q.move U).mem_group.mp hm with
      | refl => exact .inl rfl
      | step _ h' => exact .inr ⟨hi,(L.q.move U).mem_group.mpr h'⟩
    · rintro (rfl | ⟨hi,h'⟩)
      · exact ⟨hx,contains L.q U _⟩
      · exact ⟨hi,(L.q.move U).mem_group.mpr (.step hn ((L.q.move U).mem_group.mp h'))⟩
  · intro hm
    exact not_lt_of_ge ((L.q.move U).lower ((L.q.move U).mem_group.mp (mem_filter.mp hm).2))
      ((L.q.move U).up x hn)

theorem span (hR : R ⊆ edges L.q) (hc : (Q).Closed R) (he : e ∈ (Q).front R)
    (hx : x ∈ (Q).below e) (j : ℤ) (hj : j ∈ L.levels x) :
    (L.tier e - j).natAbs < ∑ i ∈ (Q).path R x, widths L.levels i := by
  have hu := (L.q.move U).mem_group.mp hx
  clear hx
  induction hu generalizing j with
  | refl =>
    rw [frontier_path L.q U hR he,sum_singleton]
    exact L.width _ _ (L.child _ (hR (in_rest he))) _ hj
  | @step v e hv hu ih =>
    have hev := hR (in_rest he)
    have hve : (L.q.move U).Up v e := .step hv hu
    have hnr : v ∈ edges L.q := mem_erase.mpr ⟨hv,mem_univ _⟩
    have hvr := hc e (in_rest he) v hnr ((L.q.move U).nested hve)
    have hlocal : v ∉ U := by
      intro hh
      rw [show (L.q.move U).parent v = L.q.root from if_pos hh] at hu
      exact (mem_erase.mp hev).1 (root_up (p := L.q.move U) hu)
    have hpar : L.tier v ∈ L.levels ((L.q.move U).parent v) := by
      rw [show (L.q.move U).parent v = L.q.parent v from if_neg hlocal]
      exact L.parent v hnr
    obtain ⟨hpath,hout⟩ := path_step L U hvr hR
    rw [hpath,sum_insert hout]
    have h₁ := ih he _ hpar
    have h₂ := L.width v _ (L.child _ hnr) j hj
    unfold widths at *
    omega

theorem unique_end (hR : R ⊆ edges L.q) (hc : (Q).Closed R) (he : e ∈ (Q).front R)
    (hx : x ∈ (Q).below e) (hy : y ∈ (Q).below e)
    (h : (Q).path R x = (Q).path R y) : x = y := by
  have h₁ := endpoint L.q U hR hc (in_rest he) hx
  have h₂ := endpoint L.q U hR hc (in_rest he) hy
  rw [h] at h₁
  rw [← h] at h₂
  exact (L.q.move U).anti ((L.q.move U).mem_group.mp (mem_filter.mp h₂).2)
    ((L.q.move U).mem_group.mp (mem_filter.mp h₁).2)

end Layout
end AKSChecks.Ports
end
