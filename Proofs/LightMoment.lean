import DrawMoments

/- Bernstein's exponential moment estimate on a set of distinct
edge coordinates. The centring is accounted for before multiplication. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw
open Paired.Seeds ProductLaw
variable {n : ℕ} {p D : ℝ}

namespace Light

def term (p : ℝ) (b a : Fin 5) (x : ℝ) := ((if a = b then 1 else 0) - p)*x

theorem one_moment (hp : 0 ≤ p) (i : Sym2 (Fin n)) {b : Fin 5} (hb : b ≠ 0)
    {x t : ℝ} (hx : |t*x| ≤ 1) :
    (∑ a, dist p i a * Real.exp (t * term p b a x)) ≤ Real.exp (t^2*(p*x^2)) := by
  have he (a : Fin 5) : dist p i a * Real.exp (t * term p b a x) =
      (dist p i a + if a = b then p*(Real.exp (t*x)-1) else 0) * Real.exp (-(p*(t*x))) := by
    by_cases h : a = b
    · subst a
      simp only [dist,hb,if_false,term,if_true]
      rw [show t*((1-p)*x) = t*x + -(p*(t*x)) by ring,Real.exp_add]
      ring
    · simp only [term,h,if_false,add_zero]
      congr 2
      ring
  simp_rw [he]
  rw [← sum_mul,sum_add_distrib,total_dist,sum_ite_eq',if_pos (mem_univ b)]
  have hsmall := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hx)
  have hs : 1 + p*(Real.exp (t*x)-1) ≤ Real.exp (p*(t*x) + t^2*(p*x^2)) :=
    le_trans (by linarith only [mul_le_mul_of_nonneg_left hsmall hp]) (Real.add_one_le_exp _)
  apply (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans
  rw [← Real.exp_add,add_right_comm,add_neg_cancel,zero_add]

variable {α : Type*} [Nonempty α]

theorem mixed_image (p : ℝ) (S : Finset α) (φ : α → Sym2 (Fin n))
    (hi : Set.InjOn φ S) (f : α → Fin 5 → ℝ) :
    (∑ w : Ω n, wt (dist p) w * ∏ i ∈ S, f i (w (φ i))) =
      ∏ i ∈ S, ∑ b, dist p (φ i) b * f i b := by
  let g := fun e => f (Function.invFunOn φ S e)
  have hg (i : α) (h : i ∈ S) : g (φ i) = f i := by
    unfold g
    rw [hi.leftInvOn_invFunOn h]
  have he (w : Ω n) : (∏ i ∈ S, f i (w (φ i))) = ∏ e ∈ S.image φ, g e (w e) := by
    rw [prod_image hi]
    exact prod_congr rfl (fun i h => by rw [hg i h])
  simp_rw [he]
  rw [mixed,prod_image hi]
  exact prod_congr rfl (fun i h => by rw [hg i h])

def sumTerms (p : ℝ) (S : Finset α) (φ : α → Sym2 (Fin n))
    (b : Fin 5) (L : α → ℝ) (w : Ω n) :=
  ∑ i ∈ S, term p b (w (φ i)) (L i)

theorem moment (hp : 0 ≤ p) (hu : 4*p ≤ 1) (S : Finset α) (φ : α → Sym2 (Fin n))
    (hi : Set.InjOn φ S) {b : Fin 5} (hb : b ≠ 0) (L : α → ℝ)
    {t : ℝ} (ht : ∀ i ∈ S, |t*L i| ≤ 1) :
    (∑ w : Ω n, wt (dist p) w * Real.exp (t * sumTerms p S φ b L w)) ≤
      Real.exp (t^2 * ∑ i ∈ S, p*(L i)^2) := by
  let f := fun i a => Real.exp (t * term p b a (L i))
  have he (w : Ω n) : Real.exp (t * sumTerms p S φ b L w) = ∏ i ∈ S, f i (w (φ i)) := by
    rw [sumTerms,mul_sum,Real.exp_sum]
  simp_rw [he]
  rw [mixed_image p S φ hi f,mul_sum,Real.exp_sum]
  apply prod_le_prod
  · exact fun i _ => sum_nonneg fun a _ => mul_nonneg (pos_dist hp hu _ _) (Real.exp_pos _).le
  · exact fun i h => one_moment hp (φ i) hb (ht i h)

end Light

end AKSChecks.Arcs.Draw
end

