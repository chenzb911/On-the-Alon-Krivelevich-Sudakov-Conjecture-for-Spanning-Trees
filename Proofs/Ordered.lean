import ScanSum

/- The weighted rooted-subtree estimate of Section 5 with its original
constant. The middle binomial coefficient counts possible offspring
sequences without requiring that all of them actually occur. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest
open Trees
variable {n Δ : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
  {A : Edges n} {x : Fin n}

theorem initial (tree : T.IsTree) (ha : A ⊆ edges T) (hf : full A)
    (hx : x ∈ vertices A) : Scan T ∅ ∅ x A.card A.card A := by
  have hi := sparse tree ha (singleton_nonempty x)
  rw [card_singleton] at hi
  change (inside A (insert x ∅)).card + 1 ≤ 1 at hi
  exact ⟨ha,hf,empty_subset _,by simpa, by simp [rim],by simpa using full_size tree ha hf,
    by simp,by rw [card_empty]; omega,by simp [incident]⟩

theorem allowance_bound (Δ j : ℕ) (hj : 0 < j) : allowance Δ j j ≤ (8*(Δ:ℝ))^j := by
  have hb : ((j+j).choose j:ℝ) ≤ (2:ℝ)^(j+j) := by
    exact_mod_cast (Nat.choose_le_two_pow (j+j) j (by omega)).le
  unfold allowance
  apply (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (2*(Δ:ℝ))^j)).trans
  rw [pow_add,← mul_pow,← mul_pow]
  exact le_of_eq (by ring)

theorem ordered (tree : T.IsTree) (hd : ∀ x, T.degree x ≤ Δ) :
    (system (edges T)).Ordered (8*(Δ:ℝ)) := by
  intro x k
  let s := ((system (edges T)).rooted x).filter (fun A => A.card = k+1)
  have hi (A : Edges n) (ha : A ∈ s) : Scan T ∅ ∅ x (k+1) (k+1) A := by
    obtain ⟨hr,hc⟩ := mem_filter.mp ha
    obtain ⟨hb,hx⟩ := mem_filter.mp hr
    obtain ⟨hs,hf⟩ := mem_filter.mp hb
    rw [← hc]
    exact initial tree (mem_powerset.mp hs) hf hx
  have hh := (scan_budget tree hd (k+1) ∅ ∅ x (k+1) s hi).trans
    (allowance_bound Δ (k+1) (Nat.succ_pos _))
  change ∑ A ∈ s, weight A ≤ _
  simpa only [remaining,sdiff_empty,weight] using hh

end AKSChecks.Sampling.Forest
end
