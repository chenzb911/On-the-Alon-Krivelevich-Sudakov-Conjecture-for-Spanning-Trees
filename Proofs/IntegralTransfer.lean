import LayerPolynomial
import IntegralPositive
import ForestEstimate

/- Pass from the paired and coefficient bounds to positivity by the
real deletion recurrence and the factorial integral. -/
open Finset MeasureTheory
noncomputable section
namespace AKSChecks.Sampling
open Singletons Polymer
variable {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] {d : ℕ}
  {E : Edges n} {R b : ℝ}

theorem Components.layer_budget (c : Components E) (hn : 0 < n)
    (hb : 0 ≤ b) (hr : 0 ≤ R) (small : Components.scale (4*b) * R ≤ 1/5)
    (ord : c.Ordered R) (hk : c.CumulantBound (cumulant E (moment H d)) b) :
    Budget (layer H d E) := by
  let K := cumulant E (moment H d)
  let L (F : Edges n) := (2:ℂ)^(vertices F).card * K F
  have hL : c.CumulantBound L (4*b) := by
    intro F hF hf
    have hv : (vertices F).card ≤ 2 * F.card := by
      unfold vertices
      apply (card_union_le _ _).trans
      have h₁ := card_image_le (s := F) (f := Prod.fst)
      have h₂ := card_image_le (s := F) (f := Prod.snd)
      omega
    have h : (2:ℝ)^(vertices F).card ≤ 4^F.card := by
      apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hv).trans
      rw [pow_mul]; norm_num
    rw [show L F = _ from rfl,norm_mul,norm_pow]
    norm_num
    apply (mul_le_mul h (hk F hF hf) (norm_nonneg _) (by positivity)).trans
    rw [mul_pow]
    exact le_of_eq (by ring)
  intro x
  have hu := c.F2 hn (by positivity) hr small ord hL
    (by norm_num : ‖(1:ℂ)‖ ≤ 2) (by norm_num : ‖(4:ℂ)‖ ≤ 5) x
  apply le_trans _ (hu.trans (by norm_num : (1:ℝ)/2 ≤ 1))
  apply sum_le_sum
  intro S hS
  have eq : activity E L 1 4 S = (8:ℂ)^S.card * activity E K 1 1 S := by
    simp only [activity,one_pow,one_mul,L]
    rw [show (8:ℂ) = 4*2 by norm_num,mul_pow,mul_assoc, mul_sum  _ _ _]
    simp only [mul_sum]
    apply sum_congr rfl
    intro F hf
    rw [(mem_filter.mp hf).2]
  have he : (16:ℝ)^S.card ≤ 8^S.card * Real.exp (S.card:ℝ) := by
    rw [show Real.exp (S.card:ℝ) = Real.exp 1 ^ S.card by rw [← Real.exp_nat_mul,mul_one],
      ← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
  rw [eq,norm_mul,norm_pow]
  norm_num
  apply (mul_le_mul (Complex.abs_re_le_norm (activity E K 1 1 S)) he (by positivity)
    (norm_nonneg _)).trans
  exact le_of_eq (by ring)

theorem embedding_by_integral (T G : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (ht : T.IsTree) (hd : 0 < d) (hsub : H ≤ G)
    (hk : Budget (layer H d (Trees.edges T))) : Trees.Embeds T G := by
  obtain ⟨x⟩ := ht.isConnected.nonempty
  have hn := Nat.zero_lt_of_lt x.isLt
  let E := Trees.edges T
  have hpos : 0 < ∫ t in Set.Ioi 0, density H d E t := by
    apply integral_positive hn (fun s => (singletons H d E s).re) (density_integrable H d E)
    · intro s hs _
      have h := small_bound hk (poly_empty H d E hs) (poly_deletion H d E hs) hs univ
      rwa [poly_full _ _ _ hs,card_univ,Fintype.card_fin] at h
    · intro s hs
      have hp : 0 ≤ s := by linarith
      have h := (ratio_bound hk (poly_empty H d E hp) (poly_deletion H d E hp) hs univ).1
      rwa [poly_full _ _ _ hp,card_univ,Fintype.card_fin] at h
  unfold E at hpos
  rw [integral_count H d T ht hd] at hpos
  have hc : (copies H (Trees.edges T)).Nonempty := by
    by_contra he
    simp [not_nonempty_iff_eq_empty.mp he] at hpos
  obtain ⟨σ,hσ⟩ := hc
  exact ⟨σ,(Trees.preserves_iff T G σ).mp fun e he => hsub ((mem_filter.mp hσ).2 e he)⟩

end AKSChecks.Sampling
end
