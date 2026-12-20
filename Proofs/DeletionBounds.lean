import Polymer

/- Lemma 3. Deterministic bounds for a signed deletion recurrence. -/
open Finset
noncomputable section
namespace AKSChecks.Singletons
open Polymer
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {k F : Finset V → ℝ} {s : ℝ}

def Recurrence (k F : Finset V → ℝ) (s : ℝ) : Prop :=
  ∀ U, ∀ x ∈ U, F U = s * F (U.erase x) + ∑ S ∈ through U x, k S * F (U \ S)

def Budget (k : Finset V → ℝ) : Prop :=
  ∀ x, ∑ S ∈ through univ x, |k S| * 16^S.card ≤ 1

omit [Fintype V] in
theorem erase_many (F : Finset V → ℝ) {U : Finset V}
    (h : ∀ A ⊂ U, ∀ x ∈ A, F (A.erase x) ≤ 16 * F A)
    (D A : Finset V) (ha : A ⊂ U) (hd : D ⊆ A) : F (A \ D) ≤ 16^D.card * F A := by
  induction D using Finset.induction_on generalizing A with
  | empty => simp
  | @insert i D hi ih =>
    obtain ⟨him,hd⟩ := insert_subset_iff.mp hd
    have he : A \ insert i D = (A.erase i) \ D := by
      ext y
      simp only [mem_sdiff,mem_insert,mem_erase]; tauto
    have hlt : A.erase i ⊂ U :=
      ⟨(erase_subset _ _).trans ha.1, fun hs => ha.2 (hs.trans (erase_subset _ _))⟩
    rw [he,card_insert_of_not_mem hi,pow_succ,mul_assoc]
    exact (ih _ hlt (subset_erase.mpr ⟨hd,hi⟩)).trans
      (mul_le_mul_of_nonneg_left (h A ha i him) (by positivity))

theorem error_bound (hk : Budget k) {U : Finset V} {x : V} {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ S ∈ through U x, |F (U \ S)| ≤ 16^(S.erase x).card * M) :
    |∑ S ∈ through U x, k S * F (U \ S)| ≤ M / 16 := by
  have hs : through U x ⊆ through univ x :=
    fun S hS => mem_through.mpr ⟨subset_univ _,(mem_through.mp hS).2⟩
  have hb := (sum_le_sum_of_subset_of_nonneg hs (fun S _ _ => by positivity)).trans (hk x)
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (show (∑ S ∈ through U x, |k S| * 16^S.card) * (M/16) ≤ M/16 from
    mul_le_of_le_one_left (by positivity) hb)
  rw [sum_mul]
  apply sum_le_sum
  intro S hS
  rw [abs_mul, ← card_erase_add_one (mem_through.mp hS).2, pow_succ]
  exact (mul_le_mul_of_nonneg_left (h S hS) (abs_nonneg _)).trans_eq (by ring)

omit [Fintype V] in
theorem deleted {U S : Finset V} {x : V} (hx : x ∈ U) (hS : S ∈ through U x) :
    U \ S ⊂ U ∧ (U \ S).card + (S.erase x).card = (U.erase x).card := by
  obtain ⟨hs,hm⟩ := mem_through.mp hS
  refine ⟨sdiff_ssubset hs ⟨x,hm⟩,?_⟩
  have hu := card_erase_add_one hx
  have hv := card_erase_add_one hm
  have he := card_sdiff_add_card_eq_card hs
  omega

theorem small_bound (hk : Budget k) (h0 : F ∅ = 1)
    (hr : Recurrence k F s) (hs : 0 ≤ s) (U : Finset V) :
    |F U| ≤ (s+1/16)^U.card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp [h0]
    let b := s+1/16
    have hb : 0 < b := by unfold b; positivity
    have hm : ∀ S ∈ through U x, |F (U \ S)| ≤ 16^(S.erase x).card * b^(U.erase x).card := by
      intro S hS
      obtain ⟨hlt,he⟩ := deleted hx hS
      apply (ih _ hlt).trans
      rw [← he,pow_add,mul_left_comm,← mul_pow]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by unfold b; linarith))
    have he := error_bound hk (by positivity) hm
    rw [hr U x hx,← card_erase_add_one hx,pow_succ]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hs]
    apply (add_le_add (mul_le_mul_of_nonneg_left (ih _ (erase_ssubset hx)) hs) he).trans
    unfold b
    exact le_of_eq (by ring)

theorem ratio_bound (hk : Budget k) (h0 : F ∅ = 1)
    (hr : Recurrence k F s) (hs : 1/8 ≤ s) (U : Finset V) :
    (s-1/16)^U.card ≤ F U ∧ ∀ x ∈ U, F (U.erase x) ≤ 16 * F U := by
  have hp : 0 < s-1/16 := by linarith
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have step (x : V) (hx : x ∈ U) : (s-1/16)*F (U.erase x) ≤ F U ∧
        F (U.erase x) ≤ 16 * F U := by
      have hx' := erase_ssubset hx
      have h₀ : 0 ≤ F (U.erase x) := (pow_nonneg hp.le _).trans (ih _ hx').1
      have hm : ∀ S ∈ through U x, |F (U \ S)| ≤ 16^(S.erase x).card * F (U.erase x) := by
        intro S hS
        obtain ⟨hsub,hm⟩ := mem_through.mp hS
        have he : (U.erase x) \ (S.erase x) = U \ S := by
          ext y
          by_cases hy : y = x
          · subst y; simp [hm]
          · simp [hy]
        rw [abs_of_nonneg ((pow_nonneg hp.le _).trans (ih _ (deleted hx hS).1).1),← he]
        exact erase_many F (fun A ha => (ih A ha).2) _ _ hx' (erase_subset_erase _ hsub)
      have he := (abs_le.mp (error_bound hk h₀ hm)).1
      rw [hr U x hx]
      constructor <;> nlinarith
    refine ⟨?_,fun x hx => (step x hx).2⟩
    rcases U.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp [h0]
    rw [← card_erase_add_one hx,pow_succ']
    exact (mul_le_mul_of_nonneg_left (ih _ (erase_ssubset hx)).1 hp.le).trans (step x hx).1

end AKSChecks.Singletons
end
