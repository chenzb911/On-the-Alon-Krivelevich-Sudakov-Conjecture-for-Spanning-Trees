import LightMoment

/- Two-sided tails for a fixed orientation. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw
open Paired.Seeds ProductLaw
variable {n : ℕ} {p D : ℝ}

namespace Light

theorem union_bound {A B C : Ω n → Prop} (hp : 0 ≤ p) (hu : 4*p ≤ 1)
    (h : ∀ w, A w → B w ∨ C w) : prob p A ≤ prob p B + prob p C := by
  unfold prob
  rw [ProductLaw.split _ A B]
  exact add_le_add (ProductLaw.mono _ (pos_dist hp hu) (fun _ ha => ha.2))
    (ProductLaw.mono _ (pos_dist hp hu) (fun w ha => (h w ha.1).resolve_left ha.2))

variable {α : Type*} [Nonempty α]

theorem markov (hp : 0 ≤ p) (hu : 4*p ≤ 1) {S : Finset α} {φ : α → Sym2 (Fin n)}
    (hi : Set.InjOn φ S) {b : Fin 5} (hb : b ≠ 0) {L : α → ℝ}
    {t : ℝ} (ht : ∀ i ∈ S, |t*L i| ≤ 1) (u : ℝ) :
    prob p (fun w => u ≤ t*sumTerms p S φ b L w) ≤
      Real.exp (t^2 * (∑ i ∈ S, p*(L i)^2) - u) := by
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)]
  unfold prob mass
  rw [sum_mul]
  apply le_trans _ (moment hp hu S φ hi hb L ht)
  have hw (w : Ω n) : 0 ≤ wt (dist p) w := prod_nonneg fun _ _ => pos_dist hp hu _ _
  apply (sum_le_sum (fun w h => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mem_filter.mp h).2) (hw w))).trans
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun w _ _ => mul_nonneg (hw w) (Real.exp_pos _).le)

theorem tail (hp : 0 ≤ p) (hu : 4*p ≤ 1) (hd : 0 < D)
    {S : Finset α} {φ : α → Sym2 (Fin n)} (hi : Set.InjOn φ S)
    {b : Fin 5} (hb : b ≠ 0) {L : α → ℝ} (hl : ∀ i ∈ S, |L i| ≤ 4*Real.sqrt D)
    (hv : (∑ i ∈ S, p*(L i)^2) ≤ 100*D*n) :
    prob p (fun w => 5000*Real.sqrt D*n ≤ |sumTerms p S φ b L w|) ≤
      2 * Real.exp (-300*(n:ℝ)) := by
  let t := (16*Real.sqrt D)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have he : t * (16*Real.sqrt D) = 1 := inv_mul_cancel₀ (by positivity)
  have hu' (i : α) (hi : i ∈ S) : |t*L i| ≤ 1 := by
    rw [abs_mul,abs_of_pos ht]
    linarith only [he,mul_le_mul_of_nonneg_left (hl i hi) ht.le]
  have hv' (i : α) (hi : i ∈ S) : |(-t)*L i| ≤ 1 := by
    rw [neg_mul,abs_neg]; exact hu' i hi
  let u := t * (5000*Real.sqrt D*n)
  have he₂ : t^2 * (16^2*D) = 1 := by
    have h := congrArg (fun x : ℝ => x^2) he
    simpa only [mul_pow,Real.sq_sqrt hd.le,one_pow] using h
  have hle : t^2 * (∑ i ∈ S, p*(L i)^2) - u ≤ -300*(n:ℝ) := by
    unfold u
    linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg t),
      congrArg (fun x : ℝ => x*n) he₂,congrArg (fun x : ℝ => x*n) he,
      Nat.cast_nonneg (α := ℝ) n]
  have he₁ := (markov hp hu hi hb hu' u).trans (Real.exp_le_exp.mpr hle)
  have he₃ := markov hp hu hi hb hv' u
  rw [neg_sq] at he₃
  have he₄ := he₃.trans (Real.exp_le_exp.mpr hle)
  rw [two_mul]
  apply le_trans _ (add_le_add he₁ he₄)
  apply union_bound hp hu
  intro w hw
  rcases le_abs.mp hw with h|h
  · exact .inl (mul_le_mul_of_nonneg_left h ht.le)
  · right
    rw [neg_mul,← mul_neg]
    exact mul_le_mul_of_nonneg_left h ht.le

end Light

end AKSChecks.Arcs.Draw
end

