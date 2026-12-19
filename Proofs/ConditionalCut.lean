import CutScale

/- The estimate is uniform in the cut parameter, colour and direction.
It is expressed as an inequality of unnormalised masses. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw
open Paired.Seeds ProductLaw Rings
variable {n : ℕ} {p q D : ℝ}

namespace CutTail

theorem tail_factor {z : ℝ} (hz : 1 ≤ z) (m : ℕ) :
    Real.exp (-(100*Real.log (100*z)*m)) = (1 / (100*z)^100)^m := by
  rw [Real.exp_neg,mul_comm _ (m:ℝ),Real.exp_nat_mul]
  have he : Real.exp (100*Real.log (100*z)) = (100*z)^100 := by
    rw [show (100:ℝ) = ((100:ℕ):ℝ) by norm_num,Real.exp_nat_mul,
      Real.exp_log (by positivity)]
  rw [he,one_div,inv_pow]

end CutTail
open CutTail

theorem cut_tail (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : Prepared G q D) (hD : 10^60 ≤ D) (hq : 100*D ≤ q)
    (good : Ω n → Prop) (hi : Included (D/q) good) (X Y : Finset (Fin n))
    (hm : 0 < (X ∪ Y).card) :
    prob (D/q) (fun w => good w ∧ fails G D X Y w) ≤
      (1 / (100 * min D ((n:ℝ)/(X ∪ Y).card))^100)^((X ∪ Y).card) * prob (D/q) good := by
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
  obtain ⟨t,ht,hscale⟩ := scale (Nat.cast_nonneg _) (Nat.cast_nonneg _) hn
    hxm hym hxy hz (min_le_left _ _) hzm
  have hd := a.dpos
  have hq' := a.qpos
  have hu : 4*(D/q) ≤ 1 := by rw [← mul_div_assoc,div_le_iff₀ hq']; linarith
  rw [← tail_factor hz m]
  apply conditional_tail (by positivity) hu hi (candidates G X Y) _ t
  intro w hw
  obtain ⟨r,hr,hr',red,hfail⟩ := hw
  have hm₁ : (block (arcs G red w) X Y).card ≤ (kept (candidates G X Y) w).card :=
    block_le G X Y w red
  have hm₂ : (block (arcs G red w) Y X).card ≤ (kept (candidates G X Y) w).card := by
    rw [swap_candidates G X Y]
    exact block_le G Y X w red
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (hfail.le.trans (max_le (Nat.cast_le.mpr hm₁) (Nat.cast_le.mpr hm₂))) ht)
  apply le_trans _ (hscale r hr hr')
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mean_bound G a X Y) (by norm_num)) (Real.exp_pos _).le)

end AKSChecks.Arcs.Draw
end

