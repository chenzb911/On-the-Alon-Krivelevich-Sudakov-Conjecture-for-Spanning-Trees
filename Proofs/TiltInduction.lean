import TiltVariance

/- Restoring omitted exclusions and adjoining one vertex weight. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Tilt
open Draw Paired.Seeds
variable {n : ℕ}

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D p q : ℝ}
    {U : Finset (Fin n)} {A B C : Family n} {v : Fin n}

theorem restore (r : Rate p) (st : Stable G D p U) (hb : B ⊆ cyclesAt G D)
    (hc : A ⊆ B ∪ C) :
    Z G D p U B - (∑ S ∈ C, (8*p)^S.card) * Z G D p U B ≤ Z G D p U A := by
  rw [sum_mul]
  apply le_trans (sub_le_sub_left (sum_le_sum (fun S (_ : S ∈ C) => edges r st hb S)) _)
  unfold Z
  rw [← avg_sum,← avg_sub]
  apply avg_mono r
  intro w
  have hn (S : Finset (Edge n)) : 0 ≤ mark S w * weight G D U B w :=
    mul_nonneg (mark_nn S w) (weight_nn _ _ _ _ _)
  by_cases h : clear C w
  · apply (sub_le_self _ (sum_nonneg fun S _ => hn S)).trans
    by_cases hw : clear B w
    · have ha : clear A w := by
        intro S hs
        rcases mem_union.mp (hc hs) with k|k
        · exact hw S k
        · exact h S k
      simp only [weight,if_pos hw,if_pos ha,le_refl]
    · rw [weight,if_neg hw]; exact weight_nn _ _ _ _ _
  · unfold clear at h
    push_neg at h
    obtain ⟨S,hs,hw⟩ := h
    have ht := single_le_sum (f := fun T => mark T w * weight G D U B w) (fun T _ => hn T) hs
    change mark S w * weight G D U B w ≤ _ at ht
    rw [mark,if_pos hw,one_mul] at ht
    exact (sub_nonpos.mpr ht).trans (weight_nn _ _ _ _ _)

theorem insert_cost (r : Rate p) (hv : v ∉ U) (A : Family n) :
    Z G D p U A - avg p (fun w => loss G D v w * weight G D U A w) ≤
      Z G D p (insert v U) A := by
  unfold Z
  rw [← avg_sub]
  apply avg_mono r
  intro w
  rw [weight_split G D (insert v U) A v,erase_insert hv,selected,if_pos (mem_insert_self _ _),
    ← one_sub_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (weight_nn _ _ _ _ _)

structure Setup (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (q D : ℝ) : Prop where
  prep : Rings.Prepared G q D
  rate : Rate (D/q)
  reg : ∀ v, (G.degree v : ℝ) * (D/q) = D

theorem Setup.step (a : Setup G q D) (st : Stable G D (D/q) U)
    (ha : A ⊆ cyclesAt G D) (hv : v ∉ U) :
    Z G D (D/q) U A ≤ 2 * Z G D (D/q) (insert v U) A := by
  let C := shortAt G D v
  let B := A \ C
  have hb : B ⊆ cyclesAt G D := (sdiff_subset).trans ha
  have hf : Free G D U B v := ⟨hv,hb,sdiff_disjoint⟩
  have hc : A ⊆ B ∪ C := by
    intro S hs
    by_cases h : S ∈ C <;> simp [B,h,hs]
  have hm : Z G D (D/q) U A ≤ Z G D (D/q) U B :=
    avg_mono a.rate (clear_le G D U sdiff_subset)
  have hn : 0 ≤ Z G D (D/q) U B := Z_nn a.rate
  have ht := mul_le_mul_of_nonneg_right (shortAt_bound G a.prep v) hn
  have hl := hf.penalty a.rate st a.prep.dpos (a.reg v)
  have hr := restore a.rate st hb hc
  have hi := insert_cost (G := G) (D := D) a.rate hv A
  have hx : avg (D/q) (fun w => loss G D v w * weight G D U A w) ≤
      avg (D/q) (fun w => loss G D v w * weight G D U B w) :=
    avg_mono a.rate fun w => mul_le_mul_of_nonneg_left (clear_le G D U sdiff_subset w)
      (by unfold loss; positivity)
  change (∑ S ∈ C, (8*(D/q))^S.card) * _ ≤ _ at ht
  linarith

theorem Setup.stable (a : Setup G q D) (U : Finset (Fin n)) : Stable G D (D/q) U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro V hv A ha v
    by_cases h : v ∈ V
    · have hs : V.erase v ⊂ U := Finset.ssubset_of_ssubset_of_subset (erase_ssubset h) hv
      simpa only [insert_erase h] using a.step (ih _ hs) ha (not_mem_erase v V)
    · rw [erase_eq_of_not_mem h]
      linarith [show 0 ≤ Z G D (D/q) V A from Z_nn a.rate]

end AKSChecks.Arcs.Tilt
end
