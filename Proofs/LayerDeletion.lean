import DeletionBounds
import ForestIntegral
import Cumulants

/- In the expansion by disjoint supports, the contribution on a support
is the signed layer sum. Put back a factor s for every unused vertex. -/
open Finset
open scoped ComplexConjugate
noncomputable section
namespace AKSChecks.Sampling
open Singletons Polymer
variable {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (d : ℕ) (E : Edges n)

theorem moment_real (F : Edges n) : conj (moment H d F) = moment H d F := by
  simp [moment,injWeight,W,SimpleGraph.adjMatrix_apply,apply_ite (starRingEnd ℂ)]

theorem cumulant_real (F : Edges n) (hF : F ∈ E.powerset) (hne : F.Nonempty) :
    conj (cumulant E (moment H d) F) = cumulant E (moment H d) F := by
  refine cumulant_unique E _ (fun A => conj (cumulant E (moment H d) A))
    (moment_empty H d) ?_ F hF hne
  intro A ha
  have h := congrArg (starRingEnd ℂ) (forest_identity E H d A ha)
  simpa only [moment_real,partitionSum,map_sum,map_prod,apply_ite (starRingEnd ℂ),map_zero] using h

def layer (S : Finset (Fin n)) :=
  (activity E (cumulant E (moment H d)) 1 1 S).re

theorem layer_real (S : Finset (Fin n)) (hs : S.Nonempty) :
    (layer H d E S : ℂ) = activity E (cumulant E (moment H d)) 1 1 S := by
  apply Complex.conj_eq_iff_re.mp
  simp only [activity,one_pow,one_mul,map_sum]
  apply sum_congr rfl
  intro F hf
  obtain ⟨hF,he⟩ := mem_filter.mp hf
  apply cumulant_real _ _ _ _ hF
  by_contra hem
  rw [not_nonempty_iff_eq_empty.mp hem] at he
  simp [← he,vertices] at hs

def uncovered (s : ℝ) (A : Finset (Fin n)) :=
  ((s:ℂ)^A.card * Xi (activity E (cumulant E (moment H d)) 1 (s:ℂ)⁻¹) A).re

theorem uncovered_empty (s : ℝ) : uncovered H d E s ∅ = 1 := by
  simp [uncovered,Xi_empty]

theorem uncovered_full {s : ℝ} (hs : 0 < s) :
    uncovered H d E s univ = (singletons H d E s).re := by
  have hs' : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [uncovered,card_univ,Fintype.card_fin,
    ← expansion H d E _ (forest_identity E H d) 1 (s:ℂ)⁻¹,
    forest_eval, mul_sum,singletons]
  congr 1
  apply sum_congr rfl
  intro F _
  have hv : (vertices F).card ≤ n := by simpa using card_le_univ (vertices F)
  rw [one_pow,one_mul,inv_pow, ← mul_assoc, ← pow_sub₀ _ hs' hv]

theorem layer_deletion {s : ℝ} (hs : 0 < s) :
    Recurrence (layer H d E) (uncovered H d E s) s := by
  intro A x hx
  let ρ := activity E (cumulant E (moment H d)) 1 (s:ℂ)⁻¹
  have hs' : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have step (S : Finset (Fin n)) (hS : S ∈ through A x) :
      (s:ℂ)^A.card * (ρ S * Xi ρ (A \ S)) =
      (layer H d E S : ℂ) * ((s:ℂ)^(A \ S).card * Xi ρ (A \ S)) := by
    obtain ⟨hsub,hm⟩ := mem_through.mp hS
    rw [layer_real _ _ _ _ ⟨x,hm⟩, ← card_sdiff_add_card_eq_card hsub,pow_add]
    have he : ρ S = (s:ℂ)⁻¹^S.card * activity E (cumulant E (moment H d)) 1 1 S :=
      by simp [ρ,activity]
    rw [he,inv_pow]
    field_simp
    ring
  have he : (s:ℂ)^A.card = s * (s:ℂ)^(A.erase x).card := by
    rw [← pow_succ',card_erase_add_one hx]
  change ((s:ℂ)^A.card * Xi ρ A).re = _
  rw [deletion ρ A x,mul_add,mul_sum,Complex.add_re,Complex.re_sum]
  apply congrArg₂ (· + ·)
  · rw [he,mul_assoc,Complex.re_ofReal_mul]; rfl
  apply sum_congr rfl
  intro S hS
  rw [step S hS,Complex.re_ofReal_mul]
  rfl

end AKSChecks.Sampling
end
