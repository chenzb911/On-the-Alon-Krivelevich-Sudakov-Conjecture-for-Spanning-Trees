import TiltTail

/- A single tail bound with an optional prescribed tree. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Tilt
open Draw Paired.Seeds
variable {n : ℕ}

open Rings Draw.CutTail
variable {μ : Measure n} {p q D : ℝ}

theorem outside (S J : Finset (Edge n)) (w : Ω n) :
    (Draw.CutTail.kept S w).card ≤ (Draw.CutTail.kept (S \ J) w).card + J.card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  by_cases h : i ∈ J
  · exact mem_union_right _ h
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
  exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨h₁,h⟩,h₂⟩)

theorem cut_tail (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : Prepared G q D) (hD : 1 ≤ D) (hi : Bound (D/q) μ)
    (X Y : Finset (Fin n)) (hm : 0 < (X ∪ Y).card) (J : Finset (Edge n))
    (hj : J.card ≤ (X ∪ Y).card) :
    mass μ (fun w => hasTree μ J w ∧ fails G D X Y (trim w)) ≤
      (1 / (100 * min D ((n:ℝ)/(X ∪ Y).card))^100)^((X ∪ Y).card) *
      ((8*(D/q))^J.card * mass μ (live μ)) := by
  let m := (X ∪ Y).card
  let z := min D ((n:ℝ)/m)
  have hn : 0 < (n:ℝ) := by exact_mod_cast a.npos
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hxm : (X.card:ℝ) ≤ m := Nat.cast_le.mpr (card_le_card subset_union_left)
  have hym : (Y.card:ℝ) ≤ m := Nat.cast_le.mpr (card_le_card subset_union_right)
  have hxy : (m:ℝ) ≤ (X.card:ℝ)+Y.card := by exact_mod_cast card_union_le X Y
  have hmn : (m:ℝ) ≤ n := by
    exact_mod_cast (show m ≤ n by simpa only [Fintype.card_fin] using card_le_univ (X ∪ Y))
  have hz : 1 ≤ z := le_min (by linarith) ((one_le_div hm').mpr hmn)
  have hzm : z*m ≤ (n:ℝ) := (le_div_iff₀ hm').mp (min_le_right _ _)
  obtain ⟨t,ht,hscale⟩ := scale_reserving_tree (Nat.cast_nonneg _) (Nat.cast_nonneg _) hn
    hxm hym hxy hz (min_le_left _ _) hzm
  have hd := a.dpos
  have hq' := a.qpos

  have hp : 0 ≤ D/q := by positivity
  rw [← tail_factor hz m]
  let S := candidates G X Y
  apply tail_off hp hi (S \ J) J sdiff_disjoint _ t
  intro w hw
  obtain ⟨r,hr,hr',red,hfail⟩ := hw
  have hm₁ := block_le G X Y (trim w) red
  have hm₂ := block_le G Y X (trim w) red
  rw [← swap_candidates G X Y] at hm₂
  have hb : (Draw.CutTail.kept S (trim w)).card ≤
      (Draw.CutTail.kept (S \ J) (trim w)).card + m :=
    (outside _ _ _).trans (Nat.add_le_add_left hj _)
  have hc := hfail.le.trans (max_le (Nat.cast_le.mpr (hm₁.trans hb))
    (Nat.cast_le.mpr (hm₂.trans hb)))
  rw [Nat.cast_add] at hc
  have h₁ := (hscale r hr hr').trans (mul_le_mul_of_nonneg_left hc ht)
  rw [mul_add t _ (m:ℝ)] at h₁
  have h₂ := le_of_add_le_add_right h₁
  apply le_trans _ h₂
  have hsub : ((S \ J).card:ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hsub hp).trans (mean_bound G a X Y))
    (by norm_num)) (Real.exp_pos _).le)

end AKSChecks.Arcs.Tilt
end