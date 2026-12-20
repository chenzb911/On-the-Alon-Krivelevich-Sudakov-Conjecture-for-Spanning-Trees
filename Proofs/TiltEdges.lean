import TiltWeights

/- The inductive invariant holds for every smaller vertex set and every
subfamily of exclusions. Each endpoint deletion costs at most two. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Tilt
open Draw Paired.Seeds
variable {n : ℕ}

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℝ)

def Stable (p : ℝ) (U : Finset (Fin n)) :=
  ∀ V ⊆ U, ∀ A ⊆ cyclesAt G D, ∀ v : Fin n,
    Z G D p (V.erase v) A ≤ 2 * Z G D p V A

variable {G D} {p : ℝ} {U : Finset (Fin n)} {A : Family n}

theorem Stable.sub (h : Stable G D p U) {V : Finset (Fin n)} (hv : V ⊆ U) :
    Stable G D p V := fun W hw => h W (hw.trans hv)

theorem Stable.two (h : Stable G D p U) (ha : A ⊆ cyclesAt G D) (x y : Fin n) :
    Z G D p ((U.erase x).erase y) A ≤ 4 * Z G D p U A := by
  linarith [h U (Subset.refl _) A ha x,h (U.erase x) (erase_subset _ _) A ha y]

theorem mark_fixed {e : Edge n} {S : Finset (Edge n)} (he : e ∉ S) (a : Fin 5) (w : Ω n) :
    mark S (Function.update w e a) = mark S w := by
  have h : kept S (Function.update w e a) ↔ kept S w := by
    rw [kept_iff,kept_iff]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [Function.update_of_ne (show i ≠ e by rintro rfl; contradiction)]
  simp only [mark,h]

theorem force_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℝ)
    (U : Finset (Fin n)) (A : Family n) (x y : Fin n) (w : Ω n)
    {a : Fin 5} (ha : a = 1 ∨ a = 2) :
    weight G D U A (Function.update w s(x,y) a) ≤
      weight G D ((U.erase x).erase y) A w := by
  apply (drop G D U A x _).trans
  apply (drop G D (U.erase x) A y _).trans
  by_cases hc : clear A (Function.update w s(x,y) a)
  · have hc' : clear A w := by
      intro S hs hk
      apply hc S hs
      rw [kept_iff]
      intro i hi
      by_cases h : i = s(x,y)
      · subst i; rw [Function.update_self]; exact ha
      · rw [Function.update_of_ne h]; exact (kept_iff S w).mp hk i hi
    rw [weight,if_pos hc,weight,if_pos hc']
    apply le_of_eq
    apply prod_fixed
    intro v hv
    simp only [mem_erase] at hv
    simp [hv.1,hv.2.1]
  · rw [weight,if_neg hc]; exact weight_nn _ _ _ _ _

theorem edges (r : Rate p) (h : Stable G D p U) (ha : A ⊆ cyclesAt G D)
    (S : Finset (Edge n)) :
    avg p (fun w => mark S w * weight G D U A w) ≤ (8*p)^S.card * Z G D p U A := by
  induction S using Finset.induction_on generalizing U with
  | empty => simp [mark,kept,survive,Z]
  | @insert e S he ih =>
    induction e using Sym2.inductionOn with
    | _ x y =>
      let V := (U.erase x).erase y
      let f := fun w => mark S w * weight G D U A w
      have hp := r.lo
      have hv : V ⊆ U := (erase_subset _ _).trans (erase_subset _ _)
      have pin_le (a : Fin 5) (ha' : a = 1 ∨ a = 2) :
          avg p (fun w => bit s(x,y) a w * f w) ≤
            p * ((8*p)^S.card * (4 * Z G D p U A)) := by
        rw [pin p _ (by rcases ha' with h'|h' <;> rw [h'] <;> decide : a ≠ 0)]
        apply mul_le_mul_of_nonneg_left _ hp
        apply le_trans _ ((ih (h.sub hv)).trans
          (mul_le_mul_of_nonneg_left (h.two ha x y) (by positivity)))
        apply avg_mono r
        intro w
        dsimp only [f]
        rw [mark_fixed he]
        exact mul_le_mul_of_nonneg_left (force_le G D U A x y w ha') (mark_nn S w)
      simp only [mark_insert,add_mul,mul_assoc,avg_add,card_insert_of_not_mem he,pow_succ]
      apply (add_le_add (pin_le 1 (.inl rfl)) (pin_le 2 (.inr rfl))).trans
      exact le_of_eq (by ring)

end AKSChecks.Arcs.Tilt
end
