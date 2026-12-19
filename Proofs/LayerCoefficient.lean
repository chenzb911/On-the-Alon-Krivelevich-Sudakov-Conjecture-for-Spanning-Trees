import LayerIdentity

/- A connected coefficient for a fixed family of block injections is
uniquely determined by splitting off the part containing the root.
This holds before summing over the injections. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Layers
variable {I X : Type*} [DecidableEq I] {R : I → I → Prop} {r : I} {U : Finset I}

def Contributes (R : I → I → Prop) (r : I) (U : Finset I) (K : Finset I → ℂ) :=
  ∀ S ⊆ U, ∑ A ∈ S.powerset, K A * moment R (S \ A) = moment R (insert r S)

theorem unique (hsym : Symmetric R) (hir : Irreflexive R)
    {K : Finset I → ℂ} (hk : Contributes R r U K) :
    ∀ S ⊆ U, K S = weight R {r} S := by
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hs
    have h0 := (hk S hs).trans (rooted hsym hir r S).symm
    have hn : S ∈ S.powerset := mem_powerset.mpr Subset.rfl
    rw [← add_sum_erase _ _ hn,← add_sum_erase S.powerset (fun A =>
      weight R {r} A * moment R (S \ A)) hn] at h0
    have he : ∑ A ∈ S.powerset.erase S, K A * moment R (S \ A) =
        ∑ A ∈ S.powerset.erase S, weight R {r} A * moment R (S \ A) := by
      apply sum_congr rfl
      intro A ha
      obtain ⟨hne,hA⟩ := mem_erase.mp ha
      have hsub := mem_powerset.mp hA
      rw [ih _ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩) (hsub.trans hs)]
    rw [he] at h0
    have hem : moment R (S \ S) = 1 := by simp [moment,independent]
    simpa only [hem,mul_one] using add_right_cancel h0

def clash (images : I → Finset X) (i j : I) :=
  i ≠ j ∧ ∃ x ∈ images i, x ∈ images j

omit [DecidableEq I] in
theorem clash_symm (images : I → Finset X) : Symmetric (clash images) := by
  rintro i j ⟨hne,x,hi,hj⟩
  exact ⟨hne.symm,x,hj,hi⟩

omit [DecidableEq I] in
theorem clash_irrefl (images : I → Finset X) : Irreflexive (clash images) :=
  fun _ h => h.1 rfl

omit [DecidableEq I] in
theorem disjoint_iff (images : I → Finset X) (S : Finset I) :
    independent (clash images) S ↔ (↑S : Set I).PairwiseDisjoint images := by
  constructor
  · intro h i hi j hj hne
    exact disjoint_left.mpr fun x hx hy => h i hi j hj ⟨hne,x,hx,hy⟩
  · rintro h i hi j hj ⟨hne,x,hx,hy⟩
    exact disjoint_left.mp (h hi hj hne) hx hy

theorem coefficient (images : I → Finset X) (r : I) (U : Finset I) (hr : r ∉ U) :
    ∃ K, Contributes (clash images) r U K ∧
    ∀ J, Contributes (clash images) r U J →
      K U = J U ∧ J U = (-1:ℂ)^((insert r U).card-1) * count (clash images) {r} U := by
  have hs := clash_symm images
  have hi := clash_irrefl images
  refine ⟨weight (clash images) {r},fun S _ => rooted hs hi r S,?_⟩
  intro J hj
  have he := unique hs hi hj U Subset.rfl
  refine ⟨he.symm,?_⟩
  rw [card_insert_of_not_mem hr,Nat.add_sub_cancel]
  exact he

end AKSChecks.Layers
end
