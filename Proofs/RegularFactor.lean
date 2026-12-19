import ArcCuts

/- The final integral factor in Appendix A, including the complementary
cut when the two sets have combined size greater than n. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs
open Sampling
variable {n : ℕ} {A : Edges n} {a : ℕ} {D ξ : ℝ}

def Mix (A : Edges n) (D ξ : ℝ) : Prop :=
  ∀ X Y, ((block A X Y).card:ℝ) ≤ D*((X.card:ℝ)*Y.card / n + ξ*Real.sqrt (X.card*Y.card:ℝ))

theorem min_total (W : Fin n → ℕ) (X : Finset (Fin n)) (h : ∀ i, (1-ξ)*D ≤ W i) :
    (1-ξ)*D*X.card ≤ ((∑ i ∈ X, W i : ℕ):ℝ) := by
  rw [Nat.cast_sum,mul_comm]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := X) (fun i _ => h i)

theorem regular_cut (hd : 0 < D) (hx : 0 ≤ ξ) (hs : ξ ≤ 1/4)
    (hr : ∀ i, (1-ξ)*D ≤ (row A i).card) (hc : ∀ j, (1-ξ)*D ≤ (col A j).card)
    (mix : Mix A D ξ) (ha : (a:ℝ) ≤ (1-3*ξ)*D) :
    Cut A (fun _ => a) (fun _ => a) := by
  intro X Y
  simp only [sum_const,smul_eq_mul]
  by_cases h : X.card ≤ Y.card
  · exact (Nat.mul_le_mul_right a h).trans (Nat.le_add_left _ _)
  have hlt : (Y.card:ℝ) < X.card := by exact_mod_cast (not_le.mp h)
  suffices hh : (a:ℝ) * ((X.card:ℝ) - Y.card) ≤ (block A X Yᶜ).card by
    rw [mul_sub,sub_le_iff_le_add,mul_comm (a:ℝ),mul_comm (a:ℝ)] at hh
    exact_mod_cast hh
  by_cases hxy : X.card + Y.card ≤ n
  · apply numeric_cut hd hx hs (Nat.cast_nonneg _) hlt (by exact_mod_cast hxy : (X.card:ℝ)+Y.card ≤ n) ha
    have hh := min_total _ X hr
    rw [← row_block _ _ Y,Nat.cast_add,add_comm] at hh
    exact hh.trans (add_le_add_left (mix X Y) _)
  · have he (Z : Finset (Fin n)) : Zᶜ.card + Z.card = n := by
      rw [card_compl,Fintype.card_fin,Nat.sub_add_cancel (by simpa using card_le_univ Z)]
    have hX := he X
    have hY := he Y
    have h₁ : (Xᶜ.card:ℝ) < Yᶜ.card := by exact_mod_cast (show Xᶜ.card < Yᶜ.card by omega)
    have h₂ : (Yᶜ.card:ℝ) + Xᶜ.card ≤ n := by exact_mod_cast (show Yᶜ.card + Xᶜ.card ≤ n by omega)
    have heq : (X.card:ℝ) - Y.card = (Yᶜ.card:ℝ) - Xᶜ.card := by
      apply sub_eq_sub_iff_add_eq_add.mpr
      exact_mod_cast (show X.card + Xᶜ.card = Yᶜ.card + Y.card by omega)
    rw [heq]
    apply numeric_cut hd hx hs (Nat.cast_nonneg _) h₁ h₂ ha
    have hh := min_total _ Yᶜ hc
    rw [← col_block _ X,Nat.cast_add] at hh
    have hm := mix Xᶜ Yᶜ
    rw [mul_comm (Xᶜ.card:ℝ)] at hm
    exact hh.trans (add_le_add_left hm _)

theorem regular_factor (hd : 0 < D) (hx : 0 ≤ ξ) (hs : ξ ≤ 1/4)
    (hr : ∀ i, (1-ξ)*D ≤ (row A i).card) (hc : ∀ j, (1-ξ)*D ≤ (col A j).card)
    (mix : Mix A D ξ) (ha : (a:ℝ) ≤ (1-3*ξ)*D) :
    ∃ S ⊆ A, (∀ i, (row S i).card = a) ∧ ∀ j, (col S j).card = a :=
  balanced (regular_cut hd hx hs hr hc mix ha) rfl

end AKSChecks.Arcs
end
