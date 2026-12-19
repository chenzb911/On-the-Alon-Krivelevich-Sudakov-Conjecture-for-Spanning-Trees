import Eliminate
import Legality

/- Regroup powers of evaluation variables as products over vertices
and over edges. This identifies the squarefree projection with the
local factors to which leaf elimination applies. -/
open Finset
noncomputable section
namespace AKSChecks.Messages.Layout
open Data.TreeTypes
variable {V E X : Type*} [Fintype V] [Fintype E] [DecidableEq X] [Fintype X]
variable (l : Layout V E)

omit [Fintype E] in
theorem vertex_monomial (Z : Finset ℤ) (cover : ∀ u, l.sites u ⊆ Z)
    (v : Val X) (f : V → X) :
    (∏ z ∈ Z ×ˢ (univ : Finset X), v (.inl z) ^
      (univ.filter fun u => z.1 ∈ l.sites u ∧ f u = z.2).card) =
    ∏ u, ∏ i ∈ l.sites u, zfun v i (f u) := by
  simp_rw [← prod_const,prod_filter]
  rw [prod_comm]
  apply prod_congr rfl
  intro u _
  rw [prod_product]
  have he (i : ℤ) : (∏ x : X, if i ∈ l.sites u ∧ f u = x then v (.inl (i,x)) else 1) =
      if i ∈ l.sites u then zfun v i (f u) else 1 := by
    by_cases hi : i ∈ l.sites u
    · simp [hi,zfun]
    · simp [hi]
  simp only [he]
  rw [← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr (cover u)]

omit [Fintype V] in
theorem edge_monomial (J : Finset ℤ) (H P : ℕ)
    (hc : ∀ a, l.layer a ∈ J ∧ l.height a < H ∧ l.pos a < P)
    (v : Val X) (f : V → X) :
    (∏ z ∈ J ×ˢ range H ×ˢ range P ×ˢ (univ : Finset X), v (.inr z) ^
      (univ.filter fun a => l.layer a = z.1 ∧ l.height a = z.2.1 ∧
        l.pos a = z.2.2.1 ∧ f (l.parent a) = z.2.2.2).card) =
    ∏ a, xfun v (l.layer a) (l.height a) (l.pos a) (f (l.parent a)) := by
  simp_rw [← prod_const,prod_filter]
  rw [prod_comm]
  apply prod_congr rfl
  intro a _
  let z := (l.layer a,l.height a,l.pos a,f (l.parent a))
  have hz : z ∈ J ×ˢ range H ×ˢ range P ×ˢ (univ : Finset X) := by simp [z,hc a]
  rw [prod_eq_single_of_mem z hz]
  · simp [z,xfun]
  · rintro ⟨i,r,p,x⟩ _ hn
    exact if_neg (by rintro ⟨rfl,rfl,rfl,rfl⟩; exact hn rfl)

theorem factorization (Z J : Finset ℤ) (H P : ℕ) (cover : ∀ u, l.sites u ⊆ Z)
    (hc : ∀ a, l.layer a ∈ J ∧ l.height a < H ∧ l.pos a < P)
    (v : Val X) (f : V → X) :
    (∏ i ∈ box Z J H P, v i ^ l.exponent i f) =
      (∏ u, ∏ i ∈ l.sites u, zfun v i (f u)) *
      ∏ a, xfun v (l.layer a) (l.height a) (l.pos a) (f (l.parent a)) := by
  have h : Disjoint ((Z ×ˢ (univ : Finset X)).image (Sum.inl : ℤ × X → Var X))
      ((J ×ˢ range H ×ˢ range P ×ˢ (univ : Finset X)).image Sum.inr) := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨z,_,rfl⟩ := mem_image.mp ha
    simp at hb
  rw [box,prod_union h,prod_image Sum.inl_injective.injOn,prod_image Sum.inr_injective.injOn]
  exact congrArg₂ (· * ·) (l.vertex_monomial Z cover v f) (l.edge_monomial J H P hc v f)

end AKSChecks.Messages.Layout
end
