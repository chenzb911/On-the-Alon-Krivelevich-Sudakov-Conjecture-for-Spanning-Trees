import TiltDifference

/- Diagonal and off-diagonal terms in the weighted second moment. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Tilt
open Draw Paired.Seeds
variable {n : ℕ}

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D p : ℝ}
    {U : Finset (Fin n)} {A : Family n} {v : Fin n}

theorem Z_nn (r : Rate p) : 0 ≤ Z G D p U A := avg_nn r (weight_nn G D U A)

theorem Free.diag (h : Free G D U A v) (r : Rate p) (st : Stable G D p U)
    (y : Fin n) {a : Fin 5} (ha : a ≠ 0) :
    avg p (fun w => (bit s(v,y) a w - p) * ((bit s(v,y) a w - p) * weight G D U A w)) ≤
      2*p * Z G D p U A := by
  let F := weight G D (U.erase y) A
  have hp := r.lo
  have he : avg p (fun w => bit s(v,y) a w * F w) = p * avg p F := by
    rw [pin p _ ha]
    simp only [F,h.fixed]
  apply le_trans (b := avg p (fun w => (1-2*p) * (bit s(v,y) a w * F w) + p^2 * F w))
  · apply avg_mono r
    intro w
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_left (drop G D U A y w) (mul_self_nonneg _)).trans
    change _ * F w ≤ _
    unfold bit
    split <;> exact le_of_eq (by ring)
  rw [avg_add,avg_scale,he,avg_scale]
  have hn : 0 ≤ avg p F := avg_nn r (weight_nn _ _ _ _)
  have hz : avg p F ≤ 2 * Z G D p U A := st U (Subset.refl _) A h.cycles y
  nlinarith only [mul_nonneg (sq_nonneg p) hn,mul_le_mul_of_nonneg_left hz hp]

theorem Free.cross (h : Free G D U A v) (r : Rate p) (st : Stable G D p U)
    {y z : Fin n} (hy : y ≠ v) (hyz : y ≠ z) {a b : Fin 5} (ha : a ≠ 0) (hb : b ≠ 0) :
    avg p (fun w => (bit s(v,y) a w - p) * ((bit s(v,z) b w - p) * weight G D U A w)) ≤
      4 * (p * slope D)^2 * Z G D p U A := by
  rw [twice p ((star_inj v).ne hyz) ha hb]
  have hi : avg p (delta s(v,z) b (delta s(v,y) a (weight G D U A))) ≤
      slope D ^ 2 * (4 * Z G D p U A) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (st.two h.cycles y z) (sq_nonneg _))
    unfold Z
    rw [← avg_scale]
    apply avg_mono r
    intro w
    rw [h.mixed hy hyz,← mul_assoc,pow_two]
    apply mul_le_mul_of_nonneg_right _ (weight_nn _ _ _ _ _)
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul (delta_selected _ _ _ _ _ _ _) (delta_selected _ _ _ _ _ _ _)
      (abs_nonneg _) (by unfold slope; positivity)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi r.lo) r.lo).trans
  exact le_of_eq (by ring)

def offset (v : Fin n) (out : Bool) (p : ℝ) (e : Edge n) (w : Ω n) :=
  bit e (choice v true out e) w - p

theorem Free.pair (h : Free G D U A v) (r : Rate p) (st : Stable G D p U)
    (out : Bool) {e g : Edge n} (he : e ∈ star G v) (hg : g ∈ star G v) :
    avg p (fun w => offset v out p e w * (offset v out p g w * weight G D U A w)) ≤
      ((if e = g then 2*p else 0) + 4 * (p * slope D)^2) * Z G D p U A := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp he
  have hyv := (G.mem_neighborFinset v y |>.mp hy).ne.symm
  have hc (i : Edge n) : choice v true out i ≠ 0 := code_ne_zero _ _
  by_cases k : s(v,y) = g
  · subst g
    rw [if_pos rfl,add_mul]
    exact (h.diag r st y (hc _)).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (Z_nn r)))
  rw [if_neg k,zero_add]
  obtain ⟨z,_,rfl⟩ := mem_image.mp hg
  exact h.cross r st hyv (by rintro rfl; contradiction) (hc _) (hc _)

end AKSChecks.Arcs.Tilt
end
