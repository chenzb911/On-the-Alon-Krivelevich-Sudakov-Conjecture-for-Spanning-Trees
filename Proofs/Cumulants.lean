import Transfer

/- Finite triangular inversion of the moment identity on disjoint
supports. The unique summand involving the full edge set is the
one-part partition. -/
open Finset
noncomputable section
namespace AKSChecks.Sampling
open Polymer
variable {n : ℕ} {E F : Edges n} {D : Finset (Finset (Fin n))}

theorem component_subset {f : D → Edges n} (he : joined f = F) (i : D) : f i ⊆ F := by
  rw [← he]
  exact fun _ h => mem_biUnion.mpr ⟨_,mem_univ i,h⟩

theorem support_nonempty (h : F.Nonempty) : (vertices F).Nonempty := by
  obtain ⟨e,he⟩ := h
  exact ⟨_,(edge_support F e he).1⟩

theorem nonempty_piece (hD : D ∈ families univ) {f : D → Edges n}
    (hf : f ∈ assignments E D) (i : D) : (f i).Nonempty := by
  have h := (mem_fam.mp hD).2.1 i i.property
  rw [← (parts hf i).2] at h
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn] at h
  simp [vertices] at h

theorem only_piece (hD : D ∈ families univ) {f : D → Edges n}
    (hf : f ∈ assignments E D) (he : joined f = F) (i : D)
    (h : ¬(f i).card < F.card) : D = {vertices F} ∧ f = fun _ => F := by
  have eq := eq_of_subset_of_card_le (component_subset he i) (le_of_not_gt h)
  have uni (j : D) : j = i := by
    by_contra ne
    have hd := (mem_fam.mp hD).2.2 _ j.property _ i.property (fun h => ne (Subtype.ext h))
    obtain ⟨e,hj⟩ := nonempty_piece hD hf j
    have hi : e ∈ f i := eq.symm ▸ component_subset he j hj
    have h₁ := (edge_support _ _ hj).1
    have h₂ := (edge_support _ _ hi).1
    rw [(parts hf j).2] at h₁
    rw [(parts hf i).2] at h₂
    exact disjoint_left.mp hd h₁ h₂
  have hv := (parts hf i).2
  rw [eq] at hv
  refine ⟨?_,funext fun j => (congrArg f (uni j)).trans eq⟩
  ext S
  rw [mem_singleton,hv]
  exact ⟨fun hs => congrArg Subtype.val (uni ⟨_,hs⟩),fun h' => h'.symm ▸ i.property⟩

def truncate (K : Edges n → ℂ) (F A : Edges n) : ℂ := if A.card < F.card then K A else 0

theorem partition_split (K : Edges n → ℂ) (hF : F ⊆ E) (hn : F.Nonempty) :
    partitionSum E K F - partitionSum E (truncate K F) F = K F := by
  classical
  let D₀ : Finset (Finset (Fin n)) := {vertices F}
  have hd : D₀ ∈ families univ := by
    simp [D₀,mem_fam,support_nonempty hn]
  let f₀ : D₀ → Edges n := fun _ => F
  have hf : f₀ ∈ assignments E D₀ := by
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_filter.mpr ⟨mem_powerset.mpr hF,(mem_singleton.mp i.property).symm⟩
  let i₀ : D₀ := ⟨_,mem_singleton_self _⟩
  have h₀ : joined f₀ = F := by
    ext e
    exact ⟨fun h => by obtain ⟨i,_,hi⟩ := mem_biUnion.mp h; exact hi,
      fun h => mem_biUnion.mpr ⟨i₀,mem_univ _,h⟩⟩
  have small (D : Finset (Finset (Fin n))) (hD : D ∈ families univ)
      (f : D → Edges n) (hf : f ∈ assignments E D)
      (hn' : ¬(D = D₀ ∧ f = fun _ => F)) :
      (if joined f = F then ∏ i : D, K (f i) else 0) -
      (if joined f = F then ∏ i : D, truncate K F (f i) else 0) = 0 := by
    split
    next hj =>
      apply sub_eq_zero.mpr
      exact prod_congr rfl fun i _ => (if_pos (show (f i).card < F.card from
        by_contra fun h => hn' (only_piece hD hf hj i h))).symm
    · exact sub_self _
  rw [partitionSum,partitionSum,← sum_sub_distrib,sum_eq_single_of_mem D₀ hd]
  · rw [← sum_sub_distrib,sum_eq_single_of_mem f₀ hf]
    · simp only [if_pos h₀,f₀,prod_const,prod_const,card_univ,Fintype.card_coe]
      simp [D₀,truncate]
    · exact fun f h ne => small _ hd f h (fun he => ne he.2)
  · intro D hD hne
    rw [← sum_sub_distrib]
    exact sum_eq_zero fun f h => small D hD f h (fun he => hne he.1)

theorem partition_empty (E : Edges n) (K : Edges n → ℂ) : partitionSum E K ∅ = 1 := by
  classical
  rw [partitionSum,sum_eq_single_of_mem ∅ (by simp [mem_fam])]
  · have hi : IsEmpty (↥(∅ : Finset (Finset (Fin n)))) := inferInstance
    have hh (f : ↥(∅ : Finset (Finset (Fin n))) → Edges n) : joined f = ∅ := by
      simp [joined]
    have he : assignments E ∅ = univ := by
      ext f; simp [assignments,Fintype.mem_piFinset]
    simp [he,hh]
  · intro D hD hne
    obtain ⟨S,hS⟩ := nonempty_iff_ne_empty.mpr hne
    apply sum_eq_zero
    intro f hf
    apply if_neg
    intro he
    obtain ⟨i,hi⟩ := nonempty_piece hD hf ⟨S,hS⟩
    have hm := component_subset he ⟨S,hS⟩ hi
    simp at hm

def cumulant (E : Edges n) (M : Edges n → ℂ) (F : Edges n) : ℂ :=
  M F - partitionSum E (fun A => if _h : A.card < F.card then cumulant E M A else 0) F
termination_by F.card

theorem moment_identity (E : Edges n) (M : Edges n → ℂ) (h : M ∅ = 1)
    (F : Edges n) (hF : F ∈ E.powerset) :
    M F = partitionSum E (cumulant E M) F := by
  by_cases hn : F.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn,h,partition_empty]
  have he : cumulant E M F = M F - partitionSum E (truncate (cumulant E M) F) F := by
    rw [cumulant.eq_def E M F]
    simp only [dite_eq_ite]
    rfl
  have hp := partition_split (cumulant E M) (mem_powerset.mp hF) hn
  rw [he] at hp
  exact (sub_left_inj.mp hp).symm

theorem moment_empty (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (d : ℕ) :
    moment H d ∅ = 1 := by
  have h (f : vertices (∅ : Edges n) ↪ Fin n) : injWeight H d ∅ f = 1 := by
    simp [injWeight]
  simp only [moment,h,sum_const,card_univ,Fintype.card_embedding_eq,Fintype.card_coe]
  simp [vertices]

theorem forest_identity (E : Edges n) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (d : ℕ) (F : Edges n) (hF : F ∈ E.powerset) :
    moment H d F = partitionSum E (cumulant E (moment H d)) F :=
  moment_identity E _ (moment_empty H d) F hF

theorem cumulant_unique (E : Edges n) (M K : Edges n → ℂ) (h : M ∅ = 1)
    (hm : ∀ F ∈ E.powerset, M F = partitionSum E K F) :
    ∀ F ∈ E.powerset, F.Nonempty → K F = cumulant E M F := by
  intro F
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro hF hn
    rw [← partition_split K (mem_powerset.mp hF) hn,
      ← partition_split (cumulant E M) (mem_powerset.mp hF) hn,
      ← hm F hF,← moment_identity E M h F hF]
    apply congrArg (M F - ·)
    apply sum_congr rfl
    intro D hD
    apply sum_congr rfl
    intro f hf
    split
    next he =>
      apply prod_congr rfl
      intro i _
      unfold truncate
      split
      next hlt =>
        have hs := component_subset he i
        exact ih _ ⟨hs,fun hh => not_le_of_gt hlt (card_le_card hh)⟩ (mem_powerset.mpr (parts hf i).1)
          (nonempty_piece hD hf i)
      · rfl
    · rfl

end AKSChecks.Sampling
end
