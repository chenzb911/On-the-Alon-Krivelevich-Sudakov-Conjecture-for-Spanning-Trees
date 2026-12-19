import Realization

/- The factorial and list-size bounds in (positions). A list consists
of edges with the same parent and layer. The size may be bounded by
the degree of the corresponding original vertex. -/
open Finset
noncomputable section
namespace AKSChecks.Positions
variable {E I : Type*} [Fintype E] [DecidableEq I]

def block (idx : E → I) (i : I) := univ.filter fun e => idx e = i

theorem factorial (idx : E → I) (pos : E → ℕ)
    (bound : ∀ e, pos e < (block idx (idx e)).card)
    (inj : ∀ a b, idx a = idx b → pos a = pos b → a = b) (i : I) :
    (∏ e ∈ block idx i, ((pos e:ℝ)+1)) = ((block idx i).card.factorial:ℝ) := by
  classical
  have hi : Set.InjOn pos ↑(block idx i) :=
    fun a ha b hb => inj a b ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hs : (block idx i).image pos ⊆ range (block idx i).card := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    have h := bound e
    rw [(mem_filter.mp he).2] at h
    exact mem_range.mpr h
  have he := eq_of_subset_of_card_le hs (by rw [card_image_of_injOn hi,card_range])
  rw [← prod_range_add_one_eq_factorial,← he,prod_image hi,Nat.cast_prod]
  simp

theorem list_power (n : ℕ) : (n:ℝ)^n ≤ Real.exp n * (n.factorial:ℝ) :=
  (div_le_iff₀ (by positivity : (0:ℝ) < n.factorial)).mp
    (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg n) n)

theorem bounds (idx : E → I) (pos : E → ℕ)
    (bound : ∀ e, pos e < (block idx (idx e)).card)
    (inj : ∀ a b, idx a = idx b → pos a = pos b → a = b)
    (degree : I → ℕ) (deg : ∀ i, (block idx i).card ≤ degree i) :
    (∏ e, ((block idx (idx e)).card:ℝ)) ≤
        Real.exp (Fintype.card E) * (∏ e, ((pos e:ℝ)+1)) ∧
    (∏ e, ((pos e:ℝ)+1)) ≤ ∏ i ∈ univ.image idx, ((degree i).factorial:ℝ) := by
  classical
  let J := univ.image idx
  have hm : ∀ e ∈ (univ : Finset E), idx e ∈ J := fun e he => mem_image_of_mem _ he
  have hc : (∑ i ∈ J, (block idx i).card) = Fintype.card E := by
    have h := sum_fiberwise_of_maps_to hm (fun _ => (1:ℕ))
    simpa [block] using h
  have he : (∏ e, ((pos e:ℝ)+1)) = ∏ i ∈ J, ((block idx i).card.factorial:ℝ) := by
    rw [← prod_fiberwise_of_maps_to hm]
    exact prod_congr rfl (fun i _ => factorial idx pos bound inj i)
  rw [he]
  constructor
  · rw [← prod_fiberwise_of_maps_to hm,← hc,Nat.cast_sum,Real.exp_sum,← prod_mul_distrib]
    apply prod_le_prod
    · intro i _
      exact prod_nonneg fun _ _ => by positivity
    intro i _
    have h₁ : ∏ e ∈ block idx i, ((block idx (idx e)).card:ℝ) =
        ((block idx i).card:ℝ)^(block idx i).card := by
      rw [← prod_const]
      exact prod_congr rfl fun e he' => by rw [(mem_filter.mp he').2]
    exact h₁.le.trans (list_power _)
  · apply prod_le_prod (fun _ _ => by positivity)
    intro i _
    exact_mod_cast Nat.factorial_le (deg i)

end AKSChecks.Positions
end
