import TiltEdges

/- Changing one coordinate affects either degree by at most one. At a
vertex without a weight or a cycle constraint, only the opposite
endpoint contributes to the finite difference. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Tilt
open Draw Paired.Seeds
variable {n : ℕ}

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℝ)

def slope (D : ℝ) := 2 / (100 * Real.sqrt D)

theorem deg_bits (v : Fin n) (b : Bool) (w : Ω n) :
    deg G w v true b = ∑ e ∈ star G v, bit e (choice v true b e) w := by
  simp [deg,hits,bit]

theorem deg_change (v : Fin n) (b : Bool) (w : Ω n) (e : Edge n) (a : Fin 5) :
    |deg G (Function.update w e a) v true b - deg G w v true b| ≤ 1 := by
  rw [deg_bits,deg_bits,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ i ∈ star G v, if i = e then (1:ℝ) else 0)
  · apply sum_le_sum
    intro i _
    by_cases h : i = e
    · subst i
      rw [if_pos rfl]
      unfold bit
      split <;> split <;> norm_num
    · simp only [bit,Function.update_of_ne h,sub_self,abs_zero,if_neg h,le_refl]
  · simp; split <;> norm_num

theorem delta_factor (v : Fin n) (e : Edge n) (a : Fin 5) (w : Ω n) :
    |delta e a (factor G D v) w| ≤ slope D := by
  let w' := Function.update w e a
  have h (b : Bool) : abs (|deg G w' v true b - D| - |deg G w v true b - D|) ≤ 1 := by
    apply (abs_abs_sub_abs_le_abs_sub _ _).trans
    rw [sub_sub_sub_cancel_right]
    exact deg_change G v b w e a
  have hl : |loss G D v w' - loss G D v w| ≤ slope D := by
    unfold loss slope
    rw [← sub_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ 100 * Real.sqrt D),
      add_sub_add_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (abs_add_le _ _).trans
    linarith [h true,h false]
  change |max 0 (1 - loss G D v w') - max 0 (1 - loss G D v w)| ≤ slope D
  have hp : 0 ≤ slope D := by unfold slope; positivity
  rw [abs_le] at hl ⊢
  rcases le_total 0 (1 - loss G D v w') with h1|h1 <;>
    rcases le_total 0 (1 - loss G D v w) with h2|h2 <;>
    simp only [max_eq_left, max_eq_right, h1,h2] <;> constructor <;> linarith

theorem delta_selected (U : Finset (Fin n)) (v : Fin n) (e : Edge n) (a : Fin 5) (w : Ω n) :
    |delta e a (selected G D U v) w| ≤ slope D := by
  by_cases h : v ∈ U
  · simpa only [delta,selected,if_pos h] using delta_factor G D v e a w
  · simp only [delta,selected,if_neg h,sub_self,abs_zero,slope]
    positivity

variable {G D} {U : Finset (Fin n)} {A : Family n} {v : Fin n}

structure Free (G : SimpleGraph (Fin n)) (D : ℝ) (U : Finset (Fin n))
    (A : Family n) (v : Fin n) : Prop where
  absent : v ∉ U
  cycles : A ⊆ cyclesAt G D
  avoid : Disjoint A (shortAt G D v)

omit [DecidableRel G.Adj] in
theorem Free.erase (h : Free G D U A v) (y : Fin n) : Free G D (U.erase y) A v :=
  ⟨fun hv => h.absent (mem_erase.mp hv).2,h.cycles,h.avoid⟩

theorem Free.fixed (h : Free G D U A v) (y : Fin n) (a : Fin 5) (w : Ω n) :
    weight G D (U.erase y) A (Function.update w s(v,y) a) = weight G D (U.erase y) A w := by
  have hc : clear A (Function.update w s(v,y) a) ↔ clear A w := by
    refine forall_congr' fun S => forall_congr' fun hs => not_congr ?_
    have he : s(v,y) ∉ S := by
      intro he
      obtain ⟨u,_,hu⟩ := mem_biUnion.mp (h.cycles hs)
      exact disjoint_left.mp h.avoid hs (shortAt_rebase G hu he (by simp))
    rw [kept_iff,kept_iff]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [Function.update_of_ne (show i ≠ s(v,y) by rintro rfl; contradiction)]
  have hd : ∀ u ∈ U.erase y, u ∉ s(v,y) := by
    intro u hu
    obtain ⟨hne,hm⟩ := mem_erase.mp hu
    have huv : u ≠ v := by rintro rfl; exact h.absent hm
    simp [huv,hne]
  simp only [weight,hc,prod_fixed G D _ hd]

theorem Free.diff (h : Free G D U A v) (y : Fin n) (a : Fin 5) (w : Ω n) :
    delta s(v,y) a (weight G D U A) w =
      delta s(v,y) a (selected G D U y) w * weight G D (U.erase y) A w := by
  unfold delta
  rw [weight_split G D U A y,weight_split G D U A y w,h.fixed,sub_mul]

theorem Free.mixed (h : Free G D U A v) {y z : Fin n} (hy : y ≠ v) (hyz : y ≠ z)
    (a b : Fin 5) (w : Ω n) :
    delta s(v,z) b (delta s(v,y) a (weight G D U A)) w =
      delta s(v,y) a (selected G D U y) w *
      (delta s(v,z) b (selected G D (U.erase y) z) w *
        weight G D ((U.erase y).erase z) A w) := by
  have hf (u : Ω n) : selected G D U y (Function.update u s(v,z) b) = selected G D U y u := by
    simp only [selected,factor_fixed G D (by simp [hy,hyz] : y ∉ s(v,z))]
  have hh : delta s(v,y) a (selected G D U y) (Function.update w s(v,z) b) =
      delta s(v,y) a (selected G D U y) w := by
    unfold delta
    rw [Function.update_comm ((star_inj v).ne hyz.symm),hf,hf]
  rw [← (h.erase y).diff z b w]
  conv_lhs => unfold delta
  change delta s(v,y) a (weight G D U A) (Function.update w s(v,z) b) -
    delta s(v,y) a (weight G D U A) w = _
  rw [h.diff,h.diff,hh]
  exact (mul_sub _ _ _).symm

end AKSChecks.Arcs.Tilt
end
