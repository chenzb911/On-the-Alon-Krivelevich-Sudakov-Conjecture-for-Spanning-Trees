import LayerDeletion

/- Clearing the scaling variable gives a finite polynomial for every
vertex set. Its deletion identity therefore extends to s = 0. -/
open Finset
noncomputable section
namespace AKSChecks.Sampling
open Singletons Polymer
variable {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (d : ℕ) (E : Edges n)

def singletonPoly (s : ℝ) (A : Finset (Fin n)) :=
  (∑ F ∈ families A, (s:ℂ)^(A.card - ∑ S ∈ F, S.card) *
    ∏ S ∈ F, activity E (cumulant E (moment H d)) 1 1 S).re

theorem scaled_poly {s : ℝ} (hs : 0 < s) :
    singletonPoly H d E s = uncovered H d E s := by
  funext A
  have hs' : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  unfold singletonPoly uncovered Xi
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro F hf
  obtain ⟨hsub,_,hdis⟩ := mem_fam.mp hf
  have ht : (∑ S ∈ F, S.card) ≤ A.card := by
    rw [← card_biUnion (t := fun S => S) (s := F) (by exact fun i hi j hj => hdis i hi j hj)]
    exact card_le_card (biUnion_subset.mpr hsub)
  rw [pow_sub₀ _ hs' ht]
  simp only [activity,one_pow,one_mul,prod_mul_distrib,prod_pow_eq_pow_sum]
  ring

theorem continuous_poly (A : Finset (Fin n)) : Continuous (fun s => singletonPoly H d E s A) := by
  unfold singletonPoly
  exact Complex.continuous_re.comp (continuous_finset_sum _ fun _ _ =>
    (Complex.continuous_ofReal.pow _).mul continuous_const)

theorem extend_zero {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ s, 0 < s → f s = g s) {s : ℝ} (hs : 0 ≤ s) : f s = g s :=
  Set.EqOn.closure (s := Set.Ioi 0) (fun t ht => he t ht) hf hg
    (by rw [closure_Ioi]; exact hs : s ∈ closure (Set.Ioi (0:ℝ)))

theorem poly_empty {s : ℝ} (hs : 0 ≤ s) : singletonPoly H d E s ∅ = 1 := by
  exact extend_zero (continuous_poly H d E ∅) (continuous_const (y := (1:ℝ)))
    (fun t ht => by rw [scaled_poly _ _ _ ht,uncovered_empty]) hs

theorem poly_full {s : ℝ} (hs : 0 ≤ s) :
    singletonPoly H d E s univ = (singletons H d E s).re := by
  have h : Continuous (fun t => (singletons H d E t).re) :=
    Complex.continuous_re.comp (continuous_finset_sum _ fun _ _ =>
      (Complex.continuous_ofReal.pow _).mul continuous_const)
  exact extend_zero (continuous_poly H d E univ) h
    (fun t ht => by rw [scaled_poly _ _ _ ht,uncovered_full _ _ _ ht]) hs

theorem poly_deletion {s : ℝ} (hs : 0 ≤ s) :
    Recurrence (layer H d E) (singletonPoly H d E s) s := by
  intro A x hx
  have hc := continuous_poly H d E
  refine extend_zero (g := fun t => t * singletonPoly H d E t (A.erase x) +
    ∑ S ∈ through A x, layer H d E S * singletonPoly H d E t (A \ S)) (hc A)
    ((continuous_id.mul (hc _)).add (continuous_finset_sum _ fun _ _ =>
      continuous_const.mul (hc _))) ?_ hs
  intro t ht
  simp only [scaled_poly _ _ _ ht]
  exact layer_deletion H d E ht A x hx

end AKSChecks.Sampling
end
