import SupportWalk
import RandomHalving

/- Each vertex of a support has at most four choices of membership
in the two sides. This count also allows overlapping sides. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Support
open Halving
variable {n : ℕ} (G : SimpleGraph (Fin n))

def pairs : Finset (Pair n) :=
  univ.filter fun z => (support z).Nonempty ∧ Joined G (support z)

theorem pair_count (U : Finset (Pair n)) (V : Finset (Finset (Fin n))) (m : ℕ)
    (hs : ∀ z ∈ U, support z ∈ V) (hm : ∀ S ∈ V, S.card = m) :
    (U.card:ℝ) ≤ (V.card:ℝ)*4^m := by
  let F := fun S : Finset (Fin n) => S.powerset ×ˢ S.powerset
  have h : U ⊆ V.biUnion F := by
    intro z hz
    exact mem_biUnion.mpr ⟨support z,hs z hz,mem_product.mpr
      ⟨mem_powerset.mpr subset_union_left,mem_powerset.mpr subset_union_right⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card h).trans card_biUnion_le)).trans
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro S hS
  simp only [F,card_product,card_powerset,hm S hS,Nat.cast_mul,Nat.cast_pow,← mul_pow]
  norm_num

def rooted (v : Fin n) (m : ℕ) := (pairs G).filter fun z => v ∈ support z ∧ (support z).card = m

theorem root_bound [DecidableRel G.Adj] {q : ℝ} (hq : 1 ≤ q)
    (hd : ∀ v, (G.degree v:ℝ) ≤ 2*q) (v : Fin n) (m : ℕ) :
    ((rooted G v m).card:ℝ) ≤ ((2*q)^2*4)^m := by
  have hs : ∀ z ∈ rooted G v m, support z ∈ sets G v m := by
    intro z hz
    obtain ⟨h,hv,hm⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hm⟩,hv,(mem_filter.mp h).2.2⟩
  apply (pair_count _ _ _ hs (fun S hS => (mem_powersetCard.mp (mem_filter.mp hS).1).2)).trans
  rw [mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_right (count G hq hd _ _) (by positivity)

theorem counts [DecidableRel G.Adj] {q : ℝ} (hq : 1 ≤ q)
    (hd : ∀ v, (G.degree v:ℝ) ≤ 2*q) : Counts (pairs G) q := by
  intro v m _
  apply (root_bound G hq hd v m).trans
  rw [pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  apply le_trans _ (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ 100*q) (by decide : 2 ≤ 5))
  nlinarith [sq_nonneg q]

end AKSChecks.Arcs.Support
end
