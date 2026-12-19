import LayerRecursion

/- A direct proof of the distance-layer coefficient by cancellation.
It bypasses formal logarithms and acyclic orientation enumeration. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Layers
variable {I : Type*} [DecidableEq I] {S T P : Finset I} {R : I → I → Prop}

def quiet (R : I → I → Prop) (P S : Finset I) :=
  independent R S ∧ ∀ x ∈ S, ¬ touches R P x

theorem split_independent (hsym : Symmetric R) (ht : T ⊆ S) :
    independent R T ∧ quiet R T (S \ T) ↔ independent R S := by
  constructor
  · rintro ⟨hi,hj,hk⟩ x hx y hy h
    by_cases h₁ : x ∈ T
    · by_cases h₂ : y ∈ T
      · exact hi x h₁ y h₂ h
      · exact hk y (mem_sdiff.mpr ⟨hy,h₂⟩) ⟨x,h₁,hsym h⟩
    · by_cases h₂ : y ∈ T
      · exact hk x (mem_sdiff.mpr ⟨hx,h₁⟩) ⟨y,h₂,h⟩
      · exact hj x (mem_sdiff.mpr ⟨hx,h₁⟩) y (mem_sdiff.mpr ⟨hy,h₂⟩) h
  · intro hi
    exact ⟨fun x hx y hy => hi x (ht hx) y (ht hy),
      fun x hx y hy => hi x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1,
      fun x hx ⟨y,hy,h⟩ => hi x (mem_sdiff.mp hx).1 y (ht hy) h⟩

theorem alternating (P S : Finset I) (R : I → I → Prop) :
    (1:ℂ) + ∑ T ∈ S.powerset,
      (if T.Nonempty ∧ covers R P T then (-1:ℂ)^T.card else 0) =
    if ∀ x ∈ S, ¬ touches R P x then 1 else 0 := by
  let U := S.filter (touches R P)
  have he : U.powerset = S.powerset.filter (covers R P) := by
    ext T
    simp only [mem_filter,mem_powerset]
    exact ⟨fun h => ⟨fun _ hx => (mem_filter.mp (h hx)).1,fun _ hx => (mem_filter.mp (h hx)).2⟩,
      fun h _ hx => mem_filter.mpr ⟨h.1 hx,h.2 _ hx⟩⟩
  have hz : U = ∅ ↔ ∀ x ∈ S, ¬ touches R P x := filter_eq_empty_iff
  have ha : ∑ T ∈ U.powerset, (-1:ℂ)^T.card = if U = ∅ then 1 else 0 := by
    by_cases h : U = ∅
    · simp [h]
    rw [if_neg h]
    exact_mod_cast (sum_powerset_neg_one_pow_card_of_nonempty (nonempty_iff_ne_empty.mpr h))
  simp only [← hz]
  rw [← ha,he,sum_filter]
  have h₀ : (1:ℂ) = ∑ T ∈ S.powerset, if T = ∅ then 1 else 0 := by simp
  conv => lhs; arg 1; rw [h₀]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro T _
  by_cases h : T = ∅
  · simp [h,covers]
  simp [h,nonempty_iff_ne_empty]

theorem cancellation (hsym : Symmetric R) (P S : Finset I) :
    conv R P S = if quiet R P S then 1 else 0 := by
  induction S using Finset.strongInductionOn generalizing P with
  | _ S ih =>
    rw [recursion]
    have he (T : Finset I) (ht : T ∈ S.powerset) :
        (if next R P T then (-1:ℂ)^T.card * conv R T (S \ T) else 0) =
        (if T.Nonempty ∧ covers R P T ∧ independent R S then (-1:ℂ)^T.card else 0) := by
      have hs := mem_powerset.mp ht
      rw [← split_independent hsym hs]
      by_cases hn : next R P T
      · have hlt : S \ T ⊂ S := Finset.ssubset_iff_subset_ne.mpr
          ⟨sdiff_subset,fun h => (shrink hs hn.1).ne (congrArg card h)⟩
        rw [if_pos hn,ih _ hlt T]
        simp [hn.1,hn.2.2,hn.2.1]
      · have hb : ¬ (T.Nonempty ∧ covers R P T ∧ independent R T ∧ quiet R T (S \ T)) :=
          fun h => hn ⟨h.1,h.2.2.1,h.2.1⟩
        rw [if_neg hn,if_neg hb]
    rw [sum_congr rfl he]
    by_cases hi : independent R S
    · simpa [moment,quiet,hi] using alternating P S R
    · simp [moment,quiet,hi]

theorem rooted (hsym : Symmetric R) (hir : Irreflexive R) (r : I) (S : Finset I) :
    ∑ A ∈ S.powerset, weight R {r} A * moment R (S \ A) = moment R (insert r S) := by
  have he : quiet R {r} S ↔ independent R (insert r S) := by
    constructor
    · rintro ⟨ha,hb⟩ x hx y hy h
      rcases mem_insert.mp hx with rfl|hxx
      · rcases mem_insert.mp hy with rfl|hyy
        · exact hir _ h
        · exact hb _ hyy ⟨_,mem_singleton_self _,hsym h⟩
      rcases mem_insert.mp hy with rfl|hyy
      · exact hb _ hxx ⟨_,mem_singleton_self _,h⟩
      · exact ha _ hxx _ hyy h
    · intro h
      exact ⟨fun x hx y hy => h _ (mem_insert_of_mem hx) _ (mem_insert_of_mem hy),
        fun x hx ⟨y,hy,hxy⟩ => h x (mem_insert_of_mem hx) y (mem_insert.mpr (.inl (mem_singleton.mp hy))) hxy⟩
  exact (cancellation hsym {r} S).trans (by rw [he,moment])

end AKSChecks.Layers
end
