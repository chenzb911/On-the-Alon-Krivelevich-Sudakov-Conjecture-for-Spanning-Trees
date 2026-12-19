import AKSChecks

/- Section 5. A direct finite proof of the subset nonvanishing criterion.
The sum is over unordered families of disjoint nonempty supports. -/
open Finset
noncomputable section
namespace AKSChecks.Polymer
variable {V : Type*} [DecidableEq V]

def families (U : Finset V) : Finset (Finset (Finset V)) := by
  classical
  exact U.powerset.powerset.filter (fun F =>
    (∀ S ∈ F, S.Nonempty) ∧ ∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T)

def through (U : Finset V) (x : V) := U.powerset.filter fun S => x ∈ S

def Xi (ρ : Finset V → ℂ) (U : Finset V) := ∑ F ∈ families U, ∏ S ∈ F, ρ S

variable {U S T : Finset V} {x : V} {F : Finset (Finset V)}

theorem mem_fam : F ∈ families U ↔
    (∀ S ∈ F, S ⊆ U) ∧ (∀ S ∈ F, S.Nonempty) ∧
      ∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T := by
  classical
  unfold families
  rw [mem_filter,mem_powerset]
  simp only [Finset.subset_iff,mem_powerset]

theorem mem_through : S ∈ through U x ↔ S ⊆ U ∧ x ∈ S := by
  rw [through,mem_filter,mem_powerset]

theorem erase_family : F ∈ families (U.erase x) ↔ F ∈ families U ∧ ∀ S ∈ F, x ∉ S := by
  rw [mem_fam,mem_fam]
  simp only [subset_erase]
  aesop

theorem isolate (hF : F ∈ families U) (hS : S ∈ F) :
    F.erase S ∈ families (U \ S) := by
  obtain ⟨hs,hn,hd⟩ := mem_fam.mp hF
  apply mem_fam.mpr
  refine ⟨?_,fun A ha => hn A (mem_erase.mp ha).2,
    fun A ha B hb => hd A (mem_erase.mp ha).2 B (mem_erase.mp hb).2⟩
  intro A ha
  obtain ⟨hne,hmem⟩ := mem_erase.mp ha
  exact subset_sdiff.mpr ⟨hs A hmem, hd A hmem S hS hne⟩

theorem avoids (hF : F ∈ families (U \ S)) (hx : x ∈ S) : S ∉ F := by
  intro hS
  exact (mem_sdiff.mp ((mem_fam.mp hF).1 S hS hx)).2 hx

theorem reinsert (hF : F ∈ families (U \ S)) (hS : S ∈ through U x) :
    insert S F ∈ families U := by
  obtain ⟨hs,hn,hd⟩ := mem_fam.mp hF
  obtain ⟨hsu,hx⟩ := mem_through.mp hS
  refine mem_fam.mpr ⟨?_,?_,?_⟩
  · intro A ha
    rcases mem_insert.mp ha with rfl | h
    · exact hsu
    · exact (hs _ h).trans sdiff_subset
  · intro A ha
    rcases mem_insert.mp ha with rfl | h
    · exact ⟨x,hx⟩
    · exact hn _ h
  · intro A ha B hb hne
    rcases mem_insert.mp ha with rfl | h
    · have hB := (mem_insert.mp hb).resolve_left (Ne.symm hne)
      exact (subset_sdiff.mp (hs B hB)).2.symm
    · rcases mem_insert.mp hb with rfl | h'
      · exact (subset_sdiff.mp (hs A h)).2
      · exact hd _ h _ h' hne

theorem family_containing (hS : S ∈ through U x) (ρ : Finset V → ℂ) :
    (∑ F ∈ (families U).filter (fun F => S ∈ F), ∏ T ∈ F, ρ T) =
      ρ S * Xi ρ (U \ S) := by
  unfold Xi
  rw [mul_sum]
  symm
  refine sum_bij' (fun F _ => insert S F) (fun F _ => F.erase S) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    exact mem_filter.mpr ⟨reinsert hF hS,mem_insert_self _ _⟩
  · intro F hF
    exact isolate (mem_filter.mp hF).1 (mem_filter.mp hF).2
  · intro F hF
    exact erase_insert (avoids hF (mem_through.mp hS).2)
  · intro F hF
    exact insert_erase (mem_filter.mp hF).2
  · intro F hF
    exact (prod_insert (avoids hF (mem_through.mp hS).2)).symm

theorem deletion (ρ : Finset V → ℂ) (U : Finset V) (x : V) :
    Xi ρ U = Xi ρ (U.erase x) + ∑ S ∈ through U x, ρ S * Xi ρ (U \ S) := by
  classical
  have hem : families (U.erase x) =
      (families U).filter (fun F => ∀ S ∈ F, x ∉ S) := by
    ext F
    rw [erase_family,mem_filter]
  have hsum : ∑ S ∈ through U x, ρ S * Xi ρ (U \ S) =
      ∑ F ∈ families U, ∑ S ∈ through U x, if S ∈ F then (∏ T ∈ F, ρ T) else 0 := by
    rw [sum_comm (s := families U)]
    apply sum_congr rfl
    intro S hS
    rw [← sum_filter]
    exact (family_containing hS ρ).symm
  rw [hsum,Xi,Xi,hem,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro F hF
  by_cases hnone : ∀ S ∈ F, x ∉ S
  · rw [if_pos hnone, sum_eq_zero, add_zero]
    intro S hS
    exact if_neg (fun h => hnone S h (mem_through.mp hS).2)
  · rw [if_neg hnone,zero_add]
    push_neg at hnone
    obtain ⟨S,hs,hx⟩ := hnone
    obtain ⟨hsub,_,hd⟩ := mem_fam.mp hF
    have hhit := mem_through.mpr ⟨hsub _ hs,hx⟩
    rw [sum_eq_single_of_mem S hhit,if_pos hs]
    intro T ht hne
    exact if_neg (fun hm => disjoint_left.mp (hd T hm S hs hne) (mem_through.mp ht).2 hx)

theorem Xi_empty (ρ : Finset V → ℂ) : Xi ρ ∅ = 1 := by
  have h : families (∅ : Finset V) = {∅} := by
    ext F
    rw [mem_fam,mem_singleton]
    constructor
    · rintro ⟨hs,hn,_⟩
      apply eq_empty_of_forall_not_mem
      intro S hS
      obtain ⟨x,hx⟩ := hn _ hS
      exact not_mem_empty _ (hs S hS hx)
    · rintro rfl; simp
  simp [Xi,h]

theorem multiple_erasure (ρ : Finset V → ℂ) {a : ℝ} (ha : 1 ≤ a) (U : Finset V)
    (step : ∀ A ⊂ U, ∀ x ∈ A, ‖Xi ρ (A.erase x)‖ ≤ a * ‖Xi ρ A‖)
    (D A : Finset V) (hA : A ⊂ U) (hD : D ⊆ A) :
    ‖Xi ρ (A \ D)‖ ≤ a^D.card * ‖Xi ρ A‖ := by
  have ha0 : 0 ≤ a := by linarith
  induction D using Finset.induction_on generalizing A with
  | empty => simp
  | @insert i D hi ih =>
    obtain ⟨him,hd⟩ := insert_subset_iff.mp hD
    have he : A \ insert i D = (A.erase i) \ D := by
      ext y
      simp only [mem_sdiff,mem_insert,mem_erase]; tauto
    have hlt : A.erase i ⊂ U :=
      ⟨(erase_subset _ _).trans hA.1, fun hs => hA.2 (hs.trans (erase_subset _ _))⟩
    rw [he,card_insert_of_not_mem hi,pow_succ,mul_assoc]
    apply (ih _ hlt (subset_erase.mpr ⟨hd,hi⟩)).trans
    exact mul_le_mul_of_nonneg_left (step A hA i him) (pow_nonneg ha0 _)

theorem subset_induction (ρ : Finset V → ℂ) {a : ℝ} (ha : 1 ≤ a)
    (W : Finset V)
    (bound : ∀ x ∈ W, ∑ S ∈ through W x, ‖ρ S‖ * a^S.card ≤ a-1)
    (U : Finset V) (hU : U ⊆ W) :
    Xi ρ U ≠ 0 ∧ ∀ x ∈ U, ‖Xi ρ (U.erase x)‖ ≤ a * ‖Xi ρ U‖ := by
  have ha0 : 0 < a := by linarith
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have ratio (x : V) (hx : x ∈ U) : ‖Xi ρ (U.erase x)‖ ≤ a * ‖Xi ρ U‖ := by
      have hl : U.erase x ⊂ U := erase_ssubset hx
      have hsingle : ∀ A ⊂ U, ∀ y ∈ A, ‖Xi ρ (A.erase y)‖ ≤ a * ‖Xi ρ A‖ :=
        fun A h => (ih A h (h.1.trans hU)).2
      have hterm (S : Finset V) (hs : S ∈ through U x) :
          a * ‖ρ S * Xi ρ (U \ S)‖ ≤ ‖ρ S‖ * a^S.card * ‖Xi ρ (U.erase x)‖ := by
        obtain ⟨hsub,hm⟩ := mem_through.mp hs
        have hdel := multiple_erasure ρ ha U hsingle (S.erase x) (U.erase x) hl
          (erase_subset_erase _ hsub)
        have he : (U.erase x) \ (S.erase x) = U \ S := by
          ext y
          by_cases hy : y = x
          · subst y; simp [hm]
          · simp [hy]
        rw [he] at hdel
        rw [norm_mul, ← card_erase_add_one hm, pow_succ]
        apply le_trans _ (le_of_eq (show
          a * (‖ρ S‖ * (a^(S.erase x).card * ‖Xi ρ (U.erase x)‖)) = _ by ring))
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdel (norm_nonneg _)) ha0.le
      have hc : through U x ⊆ through W x := by
        intro S hs
        obtain ⟨hsub,hm⟩ := mem_through.mp hs
        exact mem_through.mpr ⟨hsub.trans hU,hm⟩
      have hbound : ∑ S ∈ through U x, ‖ρ S‖ * a^S.card ≤ a-1 :=
        (sum_le_sum_of_subset_of_nonneg hc (fun _ _ _ => by positivity)).trans (bound x (hU hx))
      have heq : Xi ρ U - Xi ρ (U.erase x) =
          ∑ S ∈ through U x, ρ S * Xi ρ (U \ S) := by
        exact sub_eq_iff_eq_add'.mpr (deletion ρ U x)
      have htail : a * ‖Xi ρ U - Xi ρ (U.erase x)‖ ≤ (a-1) * ‖Xi ρ (U.erase x)‖ := by
        rw [heq]
        apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) ha0.le).trans
        rw [mul_sum]
        apply (sum_le_sum hterm).trans
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
      have hlower := norm_sub_norm_le (Xi ρ (U.erase x)) (Xi ρ U)
      rw [norm_sub_rev] at hlower
      linarith [mul_le_mul_of_nonneg_left hlower ha0.le]
    refine ⟨?_,ratio⟩
    rcases U.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · rw [he, Xi_empty]; exact one_ne_zero
    · have hn := (ih _ (erase_ssubset hx) ((erase_subset x U).trans hU)).1
      intro he
      have hr := ratio x hx
      rw [he,norm_zero,mul_zero] at hr
      exact (not_le.mpr (norm_pos_iff.mpr hn)) hr

/-- The exact criterion invoked in Section 5, proved by deletion. -/
theorem subset_criterion (ρ : Finset V → ℂ) (W : Finset V)
    (bound : ∀ x ∈ W, ∑ S ∈ through W x, ‖ρ S‖ * Real.exp (S.card : ℝ) ≤ Real.exp 1 - 1) :
    Xi ρ W ≠ 0 := by
  have he (S : Finset V) : Real.exp (S.card : ℝ) = Real.exp 1 ^ S.card := by
    rw [← Real.exp_nat_mul, mul_one]
  simp_rw [he] at bound
  exact (subset_induction ρ (by linarith [Real.add_one_le_exp 1] : 1 ≤ Real.exp 1)
    W bound W Subset.rfl).1
end AKSChecks.Polymer
end
