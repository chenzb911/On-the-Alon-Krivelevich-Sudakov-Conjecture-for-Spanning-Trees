import Cumulants

/- Fixed block injections. A suffix of distance layers is specified
recursively by its first nonempty independent layer. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Layers
variable {I : Type*} [DecidableEq I] {S T : Finset I}

theorem shrink (ht : T ⊆ S) (hn : T.Nonempty) : (S \ T).card < S.card := by
  have := card_sdiff_add_card_eq_card ht
  have := card_pos.mpr hn
  omega

def independent (R : I → I → Prop) (S : Finset I) : Prop := ∀ x ∈ S, ∀ y ∈ S, ¬ R x y
def touches (R : I → I → Prop) (P : Finset I) (x : I) := ∃ y ∈ P, R x y
def covers (R : I → I → Prop) (P T : Finset I) := ∀ x ∈ T, touches R P x
def next (R : I → I → Prop) (P T : Finset I) := T.Nonempty ∧ independent R T ∧ covers R P T
def moment (R : I → I → Prop) (S : Finset I) : ℂ := if independent R S then 1 else 0

def count (R : I → I → Prop) (P S : Finset I) : ℕ :=
  (if S = ∅ then 1 else 0) + ∑ T ∈ S.powerset,
    if _h : T ⊆ S ∧ next R P T then count R T (S \ T) else 0
termination_by S.card
decreasing_by exact shrink _h.1 _h.2.1

def weight (R : I → I → Prop) (P S : Finset I) : ℂ := (-1:ℂ)^S.card * count R P S
def conv (R : I → I → Prop) (P S : Finset I) :=
  ∑ A ∈ S.powerset, weight R P A * moment R (S \ A)

theorem signed_step (R : I → I → Prop) (P A : Finset I) :
    weight R P A = (if A = ∅ then 1 else 0) +
      ∑ T ∈ A.powerset, if next R P T then (-1:ℂ)^T.card * weight R T (A \ T) else 0 := by
  rw [weight,count,Nat.cast_add,Nat.cast_sum,mul_add,mul_sum]
  congr 1
  · by_cases h : A = ∅ <;> simp [h]
  apply sum_congr rfl
  intro T ht
  have hs := mem_powerset.mp ht
  by_cases hn : next R P T
  · rw [dif_pos ⟨hs,hn⟩,if_pos hn,weight,← mul_assoc,← pow_add,add_comm T.card,
      card_sdiff_add_card_eq_card hs]
  · simp [hn]

/-- Choose the first layer before choosing the remainder of the
connected term. This is a finite reindexing, including empty sets. -/
theorem reorder (S : Finset I) (f : Finset I → Finset I → ℂ) :
    ∑ A ∈ S.powerset, ∑ T ∈ A.powerset, f T A =
    ∑ T ∈ S.powerset, ∑ B ∈ (S \ T).powerset, f T (T ∪ B) := by
  have he (A : Finset I) (ha : A ∈ S.powerset) :
      A.powerset = S.powerset.filter (fun T => T ⊆ A) := by
    ext T
    simp only [mem_filter,mem_powerset]
    exact ⟨fun h => ⟨h.trans (mem_powerset.mp ha),h⟩,fun h => h.2⟩
  calc
    _ = ∑ A ∈ S.powerset, ∑ T ∈ S.powerset, if T ⊆ A then f T A else 0 := by
      exact sum_congr rfl fun A ha => by rw [he A ha,sum_filter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro T ht
      rw [← sum_filter]
      apply sum_bij' (fun A _ => A \ T) (fun B _ => T ∪ B)
      · intro A ha
        exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp ha).1) Subset.rfl)
      · intro B hb
        exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp ht)
          ((mem_powerset.mp hb).trans sdiff_subset)),subset_union_left⟩
      · exact fun _ ha => union_sdiff_of_subset (mem_filter.mp ha).2
      · intro B hb
        ext x
        have hi : x ∈ B → x ∉ T := fun hx => (mem_sdiff.mp (mem_powerset.mp hb hx)).2
        simp only [mem_union,mem_sdiff]
        tauto
      · exact fun _ ha => by rw [union_sdiff_of_subset (mem_filter.mp ha).2]

theorem recursion (R : I → I → Prop) (P S : Finset I) :
    conv R P S = moment R S +
    ∑ T ∈ S.powerset, if next R P T then (-1:ℂ)^T.card * conv R T (S \ T) else 0 := by
  unfold conv
  conv =>
    lhs
    arg 2
    ext A
    rw [signed_step,add_mul,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_powerset.mpr (empty_subset S)),sdiff_empty]
  congr 1
  rw [reorder S (fun T A => (if next R P T then (-1:ℂ)^T.card * weight R T (A \ T) else 0)
    * moment R (S \ A))]
  apply sum_congr rfl
  intro T ht
  by_cases hn : next R P T
  · rw [if_pos hn,mul_sum]
    apply sum_congr rfl
    intro B hb
    have he : (T ∪ B) \ T = B := by
      ext x
      have hi : x ∈ B → x ∉ T := fun hx => (mem_sdiff.mp (mem_powerset.mp hb hx)).2
      simp only [mem_union,mem_sdiff]
      tauto
    rw [if_pos hn,he,mul_assoc,sdiff_sdiff_left]
    rfl
  · simp [hn]

end AKSChecks.Layers
end
