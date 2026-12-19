import Positions

/- Section 1. The first repeated label fixes the witness and its partner.
Counting even the choices that do not give an index tree is sufficient. -/
open Finset
noncomputable section
namespace AKSChecks.Witness

theorem canonical {A B X : Type*} (s : Finset A) (t : Finset B)
    (rank : A → ℕ) (hr : Set.InjOn rank ↑s)
    (f : A → X) (g : B → X) (hg : Set.InjOn g ↑t)
    (meets : ∃ a ∈ s, ∃ b ∈ t, f a = g b) :
    ∃! p : A × B, p.1 ∈ s ∧ p.2 ∈ t ∧ f p.1 = g p.2 ∧
       ∀ a ∈ s, rank a < rank p.1 → ∀ b ∈ t, f a ≠ g b := by
  classical
  let hit := s.filter (fun a => ∃ b ∈ t, f a = g b)
  have hn : hit.Nonempty := by
    obtain ⟨a,ha,hb⟩ := meets
    exact ⟨a,mem_filter.mpr ⟨ha,hb⟩⟩
  obtain ⟨a,ha,hm⟩ := exists_min_image hit rank hn
  obtain ⟨ha',b,hb,he⟩ := mem_filter.mp ha
  refine ⟨(a,b),⟨ha',hb,he,?_⟩,?_⟩
  · intro x hx hlt y hy eq
    exact (not_le_of_gt hlt) (hm x (mem_filter.mpr ⟨hx,y,hy,eq⟩))
  · rintro ⟨x,y⟩ ⟨hx,hy,heq,hx'⟩
    have h₁ := hm x (mem_filter.mpr ⟨hx,y,hy,heq⟩)
    have h₂ : rank x ≤ rank a := le_of_not_gt (fun h => hx' a ha' h b hb he)
    have hxa : x = a := hr hx ha' (le_antisymm h₂ h₁)
    subst x
    exact Prod.ext rfl (hg hy hb (heq.symm.trans he))

theorem cost (q v m : ℕ) (hv : 1 ≤ v) (hm : v ≤ 2*m)
    (z : Fin q → ℕ) (hz : ∑ i, z i ≤ v) :
    (∏ i, ((z i:ℝ) * v)) ≤ ((q+1).factorial:ℝ) * ((2*Real.exp 1)^2)^m := by
  have h₁ : (∏ i, (z i:ℝ)) ≤ (2:ℝ)^v := by
    have he (i : Fin q) : (z i:ℝ) ≤ 2^(z i) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := z i)).le
    apply (prod_le_prod (fun i _ => Nat.cast_nonneg (z i)) (fun i _ => he i)).trans
    rw [prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ (by norm_num) hz
  have hv' : (1:ℝ) ≤ v := by exact_mod_cast hv
  have h₂ : (v:ℝ)^q ≤ Real.exp v * ((q+1).factorial:ℝ) := by
    apply (pow_le_pow_right₀ hv' (Nat.le_succ q)).trans
    exact (div_le_iff₀ (by positivity : (0:ℝ) < (q+1).factorial)).mp
      (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) _)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  apply (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans
  rw [← pow_mul]
  have he : (2:ℝ)^v * Real.exp v = (2*Real.exp 1)^v := by
    rw [mul_pow,← Real.exp_nat_mul,mul_one]
  rw [← mul_assoc,he,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_right₀ (by linarith [Real.add_one_le_exp 1]) hm

theorem count {A : Type*} (s : Finset A) {q v m : ℕ} (hv : 1 ≤ v) (hm : v ≤ 2*m)
    (z : Fin q → ℕ) (hz : ∑ i, z i ≤ v)
    (code : A → ∀ i, Fin (z i) × Fin v) (inj : Set.InjOn code ↑s) :
    (s.card:ℝ) ≤ ((q+1).factorial:ℝ) * ((2*Real.exp 1)^2)^m := by
  classical
  have h := card_le_card_of_injOn code (t := univ) (fun _ _ => mem_univ _) inj
  rw [card_univ,Fintype.card_pi] at h
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  apply le_trans _ (cost q v m hv hm z hz)
  exact_mod_cast h

end AKSChecks.Witness
end
