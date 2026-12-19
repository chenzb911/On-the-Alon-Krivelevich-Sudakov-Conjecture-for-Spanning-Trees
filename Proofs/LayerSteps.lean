import LayerCoefficient

/- Passing between a layer enumeration and the integer heights of
its blocks, with zero reserved for the preceding layer and outside. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Layers
variable {I : Type*} [DecidableEq I] {R : I → I → Prop} {P S T : Finset I} {f : I → ℕ}

structure Suffix (R : I → I → Prop) (P S : Finset I) (f : I → ℕ) : Prop where
  supp : ∀ i, 0 < f i ↔ i ∈ S
  indep : ∀ i ∈ S, ∀ j ∈ S, f i = f j → ¬R i j
  parent : ∀ i ∈ S, (f i = 1 ∧ touches R P i) ∨ ∃ j ∈ S, f i = f j + 1 ∧ R i j

def up (S : Finset I) (f : I → ℕ) (i : I) := if i ∈ S then f i + 1 else 0
def down (f : I → ℕ) (i : I) := f i - 1
def first (S : Finset I) (f : I → ℕ) := S.filter fun i => f i = 1

omit [DecidableEq I] in
theorem Suffix.outside (h : Suffix R P S f) (i : I) (hi : i ∉ S) : f i = 0 :=
  Nat.eq_zero_of_not_pos (mt (h.supp i).mp hi)

omit [DecidableEq I] in
theorem Suffix.first_nonempty (h : Suffix R P S f) (hn : S.Nonempty) : (first S f).Nonempty := by
  obtain ⟨i,hi,hm⟩ := exists_min_image S f hn
  rcases h.parent i hi with he|⟨j,hj,he,_⟩
  · exact ⟨i,mem_filter.mpr ⟨hi,he.1⟩⟩
  · have := hm j hj
    omega

omit [DecidableEq I] in
theorem Suffix.next_layer (h : Suffix R P S f) (hn : S.Nonempty) : next R P (first S f) := by
  refine ⟨h.first_nonempty hn,?_,?_⟩
  · intro i hi j hj
    obtain ⟨hi,h₁⟩ := mem_filter.mp hi
    obtain ⟨hj,h₂⟩ := mem_filter.mp hj
    exact h.indep _ hi _ hj (h₁.trans h₂.symm)
  · intro i hi
    obtain ⟨hi,h₁⟩ := mem_filter.mp hi
    rcases h.parent i hi with he|⟨j,hj,he,_⟩
    · exact he.2
    · have := (h.supp j).mpr hj
      omega

theorem Suffix.lower (h : Suffix R P S f) :
    Suffix R (first S f) (S \ first S f) (down f) := by
  have hl (i : I) : i ∈ S \ first S f ↔ 1 < f i := by
    simp only [first,mem_sdiff,mem_filter,← h.supp]
    omega
  constructor
  · intro i
    rw [hl,down]
    omega
  · intro i hi j hj he
    apply h.indep _ (mem_sdiff.mp hi).1 _ (mem_sdiff.mp hj).1
    rw [hl] at hi hj
    rw [down,down] at he
    omega
  · intro i hi
    have hg := (hl i).mp hi
    rcases h.parent i (mem_sdiff.mp hi).1 with he|⟨j,hj,he,hr⟩
    · exact (ne_of_gt hg he.1).elim
    by_cases hj' : f j = 1
    · exact .inl ⟨by rw [down]; omega,j,mem_filter.mpr ⟨hj,hj'⟩,hr⟩
    · exact .inr ⟨j,(hl j).mpr (by omega),by rw [down,down]; omega,hr⟩

theorem Suffix.restore (h : Suffix R P S f) : up S (down f) = f := by
  funext i
  by_cases hi : i ∈ S
  · exact (if_pos hi).trans (Nat.sub_add_cancel ((h.supp i).mpr hi))
  · simp [up,hi,h.outside i hi]

theorem Suffix.increase (h : Suffix R T (S \ T) f) (ht : T ⊆ S) (hp : next R P T) :
    Suffix R P S (up S f) := by
  constructor
  · intro i
    by_cases hi : i ∈ S <;> simp [up,hi]
  · intro i hi j hj he
    simp only [up,if_pos hi,if_pos hj,Nat.add_right_cancel_iff] at he
    have eq : i ∈ T ↔ j ∈ T := by
      have h₁ := h.supp i
      have h₂ := h.supp j
      simp only [he,mem_sdiff,hi,hj,true_and] at h₁ h₂
      exact not_iff_not.mp (h₁.symm.trans h₂)
    by_cases hb : i ∈ T
    · exact hp.2.1 i hb j (eq.mp hb)
    · exact h.indep _ (mem_sdiff.mpr ⟨hi,hb⟩) _ (mem_sdiff.mpr ⟨hj,mt eq.mpr hb⟩) he
  · intro i hi
    by_cases hb : i ∈ T
    · have hi' : i ∉ S \ T := fun hm => (mem_sdiff.mp hm).2 hb
      exact .inl ⟨by simp [up,hi,h.outside _ hi'],hp.2.2 i hb⟩
    rcases h.parent i (mem_sdiff.mpr ⟨hi,hb⟩) with ⟨he,j,hj,hr⟩|⟨j,hj,he,hr⟩
    · have hj' : j ∉ S \ T := fun hm => (mem_sdiff.mp hm).2 hj
      exact .inr ⟨j,ht hj,by simp [up,hi,ht hj,he,h.outside _ hj'],hr⟩
    · exact .inr ⟨j,(mem_sdiff.mp hj).1,by simp [up,hi,(mem_sdiff.mp hj).1,he],hr⟩

theorem Suffix.recover_first (h : Suffix R T (S \ T) f) (ht : T ⊆ S) :
    first S (up S f) = T := by
  ext i
  rw [first,mem_filter]
  by_cases hi : i ∈ S
  · have h₁ := h.supp i
    simp only [mem_sdiff,hi,true_and] at h₁
    simp only [hi,up,ite_true,true_and, Nat.add_eq_right]
    exact ⟨fun h₀ => by_contra fun hn => (h₁.mpr hn).ne' h₀,
      fun h₂ => Nat.eq_zero_of_not_pos fun h₀ => (h₁.mp h₀) h₂⟩
  · simp [hi,mt (@ht i) hi]

theorem Suffix.recover_tail (h : Suffix R T (S \ T) f) : down (up S f) = f := by
  funext i
  by_cases hi : i ∈ S
  · simp [down,up,hi]
  · simp [down,up,hi,h.outside i (mt (fun h => (mem_sdiff.mp h).1) hi)]

end AKSChecks.Layers
end
