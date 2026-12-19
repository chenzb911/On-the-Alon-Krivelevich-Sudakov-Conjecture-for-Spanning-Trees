import TreeScan

/- Summing over the set of newly exposed edges and then over its size
is the weak-composition count for the sequence of numbers of children. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest
open Trees
variable {n Δ : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
  {B U : Edges n} {P : Finset (Fin n)} {x : Fin n} {l h : ℕ} {s : Finset (Edges n)}

def allowance (Δ l h : ℕ) : ℝ := ((h+l).choose l : ℝ) * (2*(Δ:ℝ))^h

theorem allowance_sum (Δ l h : ℕ) :
    ∑ k ∈ range (h+1), (2*(Δ:ℝ))^k * allowance Δ l (h-k) = allowance Δ (l+1) h := by
  unfold allowance
  have he : ∑ k ∈ range (h+1), ((h-k+l).choose l : ℝ) = ((h+(l+1)).choose (l+1) : ℝ) := by
    exact_mod_cast (show ∑ k ∈ range (h+1), (h-k+l).choose l = (h+(l+1)).choose (l+1) by
      simpa [Nat.add_assoc] using (sum_range_reflect (fun j => (j+l).choose l) (h+1)).trans
        (Nat.sum_range_add_choose h l))
  rw [← he,sum_mul]
  apply sum_congr rfl
  intro k hk
  rw [mul_left_comm,← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]

theorem local_cost {d k : ℕ} (hd : d ≤ Δ) :
    (d.choose k:ℝ) * ((k+1).factorial : ℝ) ≤ (2*(Δ:ℝ))^k := by
  have h : d.choose k * (k+1).factorial ≤ (2*Δ)^k := by
    rw [Nat.factorial_succ,mul_left_comm,mul_comm (d.choose k),
      ← Nat.descFactorial_eq_factorial_mul_choose,mul_pow]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self (n := k)) ((Nat.descFactorial_le_pow d k).trans
      (Nat.pow_le_pow_left hd _))
  exact_mod_cast h

def Budget (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (Δ l : ℕ) :=
  ∀ (P : Finset (Fin n)) (B : Edges n) (x : Fin n) (h : ℕ) (s : Finset (Edges n)),
    (∀ A ∈ s, Scan T P B x l h A) → ∑ A ∈ s, remaining P A ≤ allowance Δ l h

theorem final_budget (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (Δ : ℕ) : Budget T Δ 0 := by
  intro P B x h s hs
  rcases s.eq_empty_or_nonempty with h0|⟨A,ha⟩
  · rw [h0,sum_empty]
    unfold allowance
    positivity
  have he : s = {A} := by
    ext C
    rw [mem_singleton]
    exact ⟨fun hc => ((hs C hc).last rfl).trans ((hs A ha).last rfl).symm,fun eq => eq ▸ ha⟩
  have hh := (hs A ha).budget
  rw [(hs A ha).last rfl,sdiff_self] at hh
  change 0 = h at hh
  rw [he,sum_singleton,← hh]
  simpa [allowance] using (hs A ha).final_weight rfl

theorem fiber_budget (tree : T.IsTree) (ih : Budget T Δ l)
    (hs : ∀ A ∈ s, Scan T P B x (l+1) h A) (hu : ∀ A ∈ s, nextEdges B x A = U) :
    ∑ A ∈ s, remaining P A ≤ ((U.card+1).factorial:ℝ) * allowance Δ l (h-U.card) := by
  rcases s.eq_empty_or_nonempty with h0|⟨A,ha⟩
  · rw [h0,sum_empty]
    unfold allowance
    positivity
  obtain ⟨y,hy⟩ := (hs A ha).another (Nat.succ_pos _)
  rw [hu A ha] at hy
  have hn (C : Edges n) (hc : C ∈ s) :
      Scan T (insert x P) (B ∪ U) y l (h-U.card) C := by
    have hy' := hy
    rw [← hu C hc] at hy'
    have step := (hs C hc).step tree (Nat.succ_pos _) hy'
    rw [hu C hc] at step
    exact step
  apply le_trans _ (mul_le_mul_of_nonneg_left (ih _ _ _ _ _ hn) (Nat.cast_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro C hc
  rw [(hs C hc).split]
  have hi := (hs C hc).incident_bound
  rw [hu C hc] at hi
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hi))
    (prod_nonneg fun _ _ => Nat.cast_nonneg _)

theorem size_budget (tree : T.IsTree) (hd : T.degree x ≤ Δ) (ih : Budget T Δ l)
    (hs : ∀ A ∈ s, Scan T P B x (l+1) h A) (k : ℕ)
    (hk : ∀ A ∈ s, (nextEdges B x A).card = k) :
    ∑ A ∈ s, remaining P A ≤ (2*(Δ:ℝ))^k * allowance Δ l (h-k) := by
  let b := incident (edges T) x
  have hm (A : Edges n) (ha : A ∈ s) : nextEdges B x A ∈ powersetCard k b :=
    mem_powersetCard.mpr ⟨(hs A ha).possible,hk A ha⟩
  rw [← sum_fiberwise_of_maps_to hm]
  apply le_trans (sum_le_card_nsmul _ _ (((k+1).factorial:ℝ) * allowance Δ l (h-k)) ?_) _
  · intro U hU
    have he := (mem_powersetCard.mp hU).2
    rw [← he]
    exact fiber_budget tree ih (fun A ha => hs A (mem_filter.mp ha).1)
      (fun _ ha => (mem_filter.mp ha).2)
  · rw [nsmul_eq_mul,card_powersetCard,← mul_assoc]
    apply mul_le_mul_of_nonneg_right (local_cost ((local_degree T x).trans hd))
    unfold allowance
    positivity


theorem scan_budget (tree : T.IsTree) (hd : ∀ x, T.degree x ≤ Δ) (l : ℕ) : Budget T Δ l := by
  induction l with
  | zero => exact final_budget T Δ
  | succ l ih =>
    intro P B x h s hs
    have hm (A : Edges n) (ha : A ∈ s) : (nextEdges B x A).card ∈ range (h+1) := by
      rw [mem_range]
      have := (hs A ha).budget_step
      omega
    rw [← sum_fiberwise_of_maps_to hm,← allowance_sum]
    exact sum_le_sum fun k _ => size_budget tree (hd x) ih
      (fun A ha => hs A (mem_filter.mp ha).1) k (fun _ ha => (mem_filter.mp ha).2)

end AKSChecks.Sampling.Forest
end
