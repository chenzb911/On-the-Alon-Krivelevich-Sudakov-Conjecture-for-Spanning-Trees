import HeavySum

/- Reduction from signed integer vectors to ordinary cut sums. Positive
and negative coordinates are each written as a sum of level sets. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw.Dyadic
variable {n : ℕ} {M : Fin n → Fin n → ℝ} {K : ℝ}

theorem nat_prefix (v L : ℕ) (h : v ≤ L) :
    (∑ i ∈ range L, if i < v then (1:ℝ) else 0) = (v:ℝ) := by
  rw [sum_boole]
  have he : (range L).filter (· < v) = range v := by
    ext x
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun hx => ⟨hx.trans_le h,hx⟩⟩
  rw [he,card_range]

theorem integer_prefix (v : ℤ) (L : ℕ) (h : v.natAbs ≤ L) :
    (v:ℝ) = ∑ i ∈ range L, ((if i < v.toNat then (1:ℝ) else 0) -
      (if i < (-v).toNat then (1:ℝ) else 0)) := by
  have he : v = (v.toNat:ℤ) - ((-v).toNat:ℤ) := by omega
  rw [sum_sub_distrib,nat_prefix _ L (by omega),nat_prefix _ L (by omega)]
  exact_mod_cast he

theorem integer_sum (X : Finset (Fin n)) (f : Fin n → ℤ) (m : Fin n → ℝ) (L : ℕ)
    (hf : ∀ i ∈ X, (f i).natAbs ≤ L)
    (hm : ∀ A ⊆ X, |∑ i ∈ A, m i| ≤ K) :
    |∑ i ∈ X, (f i:ℝ)*m i| ≤ L*(2*K) := by
  let w (k : ℕ) (i : Fin n) := ((if k < (f i).toNat then (1:ℝ) else 0) -
    (if k < (-(f i)).toNat then (1:ℝ) else 0))*m i
  have he : (∑ i ∈ X, (f i:ℝ)*m i) = ∑ k ∈ range L, ∑ i ∈ X, w k i := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [integer_prefix (f i) L (hf i hi),sum_mul]
  rw [he,← nsmul_eq_mul,← card_range L,← sum_const,card_range]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k _
  simp only [w,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,← sum_filter]
  apply (abs_sub _ _).trans
  rw [two_mul]
  exact add_le_add (hm _ (filter_subset _ _)) (hm _ (filter_subset _ _))

theorem nat_bound (f : Fin n → ℤ) (k : ℕ) (i : Fin n) (hi : i ∈ part f k) :
    (f i).natAbs ≤ 2*2^k := by
  rw [← (mem_filter.mp hi).2,Nat.mul_comm,← pow_succ]
  exact (Nat.lt_pow_succ_log_self (by decide) _).le

theorem signed_box (hk : 0 ≤ K)
    (hcut : ∀ X Y : Finset (Fin n), |∑ i ∈ X, ∑ j ∈ Y, M i j| ≤ K*(X.card+Y.card))
    (f h : Fin n → ℤ) (a b : ℕ) :
    |∑ i ∈ part f a, ∑ j ∈ part h b, (f i:ℝ)*M i j*(h j:ℝ)| ≤
      16*scale a*scale b*K*((part f a).card+(part h b).card) := by
  let x := part f a
  let y := part h b
  let V := K*((x.card:ℝ)+y.card)
  have hu (A : Finset (Fin n)) (ha : A ⊆ x) (B : Finset (Fin n)) (hb : B ⊆ y) :
      |∑ i ∈ A, ∑ j ∈ B, M i j| ≤ V :=
    (hcut A B).trans (mul_le_mul_of_nonneg_left (add_le_add
      (Nat.cast_le.mpr (card_le_card ha)) (Nat.cast_le.mpr (card_le_card hb))) hk)
  have hv (A : Finset (Fin n)) (ha : A ⊆ x) :
      |∑ i ∈ A, ∑ j ∈ y, (h j:ℝ)*M i j| ≤ ((2*2^b:ℕ):ℝ)*(2*V) := by
    rw [sum_comm]
    simp only [← mul_sum]
    exact integer_sum y h (fun j => ∑ i ∈ A, M i j) _ (nat_bound h b) (fun B hb => by
      rw [sum_comm]; exact hu A ha B hb)
  have he : (∑ i ∈ x, ∑ j ∈ y, (f i:ℝ)*M i j*(h j:ℝ)) =
      ∑ i ∈ x, (f i:ℝ)*(∑ j ∈ y, (h j:ℝ)*M i j) := by
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [he]
  apply (integer_sum x f (fun i => ∑ j ∈ y, (h j:ℝ)*M i j) _ (nat_bound f a) hv).trans
  unfold V x y scale
  push_cast
  exact le_of_eq (by ring)

end AKSChecks.Arcs.Draw.Dyadic
end
