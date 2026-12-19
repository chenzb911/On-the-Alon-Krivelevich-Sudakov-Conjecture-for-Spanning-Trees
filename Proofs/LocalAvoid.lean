import Seeds
import Mathlib.Analysis.SpecialFunctions.Exp

/- The conditional local lemma on a finite product space. The cost of an
event is minus the logarithm of its retention factor. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.ProductLaw
open Paired.Seeds
variable {I B X : Type*} [DecidableEq I] [Fintype I] [Fintype B]
variable (p : I → B → ℝ)

def mass (E : (I → B) → Prop) := ∑ w ∈ univ.filter E, wt p w

theorem nonneg (h₀ : ∀ i b, 0 ≤ p i b) (E : (I → B) → Prop) : 0 ≤ mass p E :=
  sum_nonneg fun w _ => prod_nonneg fun i _ => h₀ i (w i)

theorem mono (h₀ : ∀ i b, 0 ≤ p i b) {E F : (I → B) → Prop}
    (h : ∀ w, E w → F w) : mass p E ≤ mass p F :=
  sum_le_sum_of_subset_of_nonneg (fun w hw => mem_filter.mpr ⟨mem_univ _, h w (mem_filter.mp hw).2⟩)
    fun w _ _ => prod_nonneg fun i _ => h₀ i (w i)

theorem split (E F : (I → B) → Prop) :
    mass p E = mass p (fun w => E w ∧ F w) + mass p (fun w => E w ∧ ¬ F w) := by
  simp only [mass,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  by_cases h : E w <;> by_cases g : F w <;> simp [h,g]

theorem factored (hp : ∀ i, ∑ b, p i b = 1) {E F : (I → B) → Prop}
    {s t : Finset I} (hs : Reads s E) (ht : Reads t F) (h : Disjoint s t) :
    mass p (fun w => E w ∧ F w) = mass p E * mass p F := by
  have hh := independent p hp s t h (fun w => if E w then 1 else 0)
    (fun w => if F w then 1 else 0)
    (fun u v ha => by simp only [hs u v ha]) (fun u v ha => by simp only [ht u v ha])
  simp only [mass,sum_filter]
  simp only [mul_ite_zero,mul_one,ite_mul,zero_mul,ite_and] at hh ⊢
  apply Eq.trans _ hh
  apply sum_congr rfl
  intro w _
  by_cases h : E w <;> by_cases g : F w <;> simp [h,g]

variable (bad : X → (I → B) → Prop) (scope : X → Finset I) (c : X → ℝ)

def avoid (A : Finset X) (w : I → B) := ∀ x ∈ A, ¬bad x w

def near (A : Finset X) (s : Finset I) := A.filter fun x => ¬Disjoint s (scope x)

omit [Fintype I] [Fintype B] in
theorem reads_avoid (hs : ∀ x, Reads (scope x) (bad x)) (A : Finset X) :
    Reads (A.biUnion scope) (avoid bad A) := by
  intro u v h
  apply propext
  exact forall_congr' fun x => forall_congr' fun hx => by
    rw [hs x u v (fun _ hi => h _ (mem_biUnion.mpr ⟨x,hx,hi⟩))]

omit [Fintype I] [Fintype B] [DecidableEq I] in
theorem chain {P : Finset X → ℝ} {A : Finset X}
    (step : ∀ T ⊆ A, ∀ x ∈ T, Real.exp (-c x) * P (T.erase x) ≤ P T)
    (V : Finset X) (hv : V ⊆ A) :
    Real.exp (-(∑ x ∈ A \ V, c x)) * P V ≤ P A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases (A \ V).eq_empty_or_nonempty with he|⟨x,hx⟩
    · have h := Subset.antisymm (sdiff_eq_empty_iff_subset.mp he) hv
      simp [he,h]
    obtain ⟨ha,hv'⟩ := mem_sdiff.mp hx
    have hs := erase_ssubset ha
    have hle := ih _ hs (fun _ h => step _ (h.trans hs.1)) (subset_erase.mpr ⟨hv,hv'⟩)
    have hd : A.erase x \ V = (A \ V).erase x := by ext; simp [and_assoc]
    rw [hd] at hle
    rw [← add_sum_erase (A \ V) c hx,neg_add,Real.exp_add,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans (step A Subset.rfl x ha)

theorem cut (hp : ∀ i, ∑ b, p i b = 1) (h₀ : ∀ i b, 0 ≤ p i b)
    (hs : ∀ x, Reads (scope x) (bad x)) (A : Finset X) {s : Finset I}
    {E : (I → B) → Prop} (he : Reads s E)
    (step : ∀ T ⊆ A, ∀ x ∈ T, Real.exp (-c x) * mass p (avoid bad (T.erase x)) ≤
      mass p (avoid bad T)) :
    mass p (fun w => avoid bad A w ∧ E w) ≤
      mass p E * Real.exp (∑ x ∈ near scope A s, c x) * mass p (avoid bad A) := by
  let V := A \ near scope A s
  have hv : V ⊆ A := sdiff_subset
  have hd : Disjoint s (V.biUnion scope) := by
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨x,hx,hi''⟩ := mem_biUnion.mp hi'
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
    exact hn (mem_filter.mpr ⟨ha,fun h => disjoint_left.mp h hi hi''⟩)
  have ht := chain (P := fun T => mass p (avoid bad T)) c step V hv
  have hu : A \ V = near scope A s := Finset.sdiff_sdiff_eq_self (filter_subset _ _)
  rw [hu,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at ht
  apply (mono p h₀ (E := fun w => avoid bad A w ∧ E w) (F := fun w => E w ∧ avoid bad V w)
    (fun _ h => ⟨h.2,fun x hx => h.1 x (hv hx)⟩)).trans
  rw [factored p hp he (reads_avoid bad scope hs V) hd,mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (nonneg p h₀ E)


theorem retention (hp : ∀ i, ∑ b, p i b = 1) (h₀ : ∀ i b, 0 ≤ p i b)
    (hs : ∀ x, Reads (scope x) (bad x)) (U : Finset X)
    (hc : ∀ x ∈ U, 0 ≤ c x)
    (hbad : ∀ x ∈ U, mass p (bad x) * Real.exp (∑ y ∈ near scope U (scope x), c y) ≤
      1 - Real.exp (-c x)) :
    ∀ A ⊆ U, ∀ x ∈ A, Real.exp (-c x) * mass p (avoid bad (A.erase x)) ≤
      mass p (avoid bad A) := by
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro ha x hx
    let T := A.erase x
    have ht : T ⊆ U := (erase_subset _ _).trans ha
    have step := cut p bad scope c hp h₀ hs T (hs x) (fun V hv =>
      ih _ (Finset.ssubset_of_subset_of_ssubset hv (erase_ssubset hx)) (hv.trans ht))
    have hn : near scope T (scope x) ⊆ near scope U (scope x) := filter_subset_filter _ ht
    have hsum : (∑ y ∈ near scope T (scope x), c y) ≤
        ∑ y ∈ near scope U (scope x), c y :=
      sum_le_sum_of_subset_of_nonneg hn (fun y hy _ => hc y (mem_filter.mp hy).1)
    have hb := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum)
      (nonneg p h₀ (bad x))).trans (hbad x (ha hx))
    have hle := step.trans (mul_le_mul_of_nonneg_right hb (nonneg p h₀ _))
    have he : (fun w => avoid bad T w ∧ ¬bad x w) = avoid bad A := by
      funext w
      apply propext
      constructor
      · rintro ⟨g,h⟩ y hy
        by_cases hxy : y = x
        · exact hxy.symm ▸ h
        exact g _ (mem_erase.mpr ⟨hxy,hy⟩)
      · exact fun g => ⟨fun _ h => g _ (mem_erase.mp h).2,g _ hx⟩
    have heq := split p (avoid bad T) (bad x)
    rw [he] at heq
    change Real.exp (-c x) * mass p (avoid bad T) ≤ _
    linarith

theorem local_lemma (hp : ∀ i, ∑ b, p i b = 1) (h₀ : ∀ i b, 0 ≤ p i b)
    (hs : ∀ x, Reads (scope x) (bad x)) (U : Finset X)
    (hc : ∀ x ∈ U, 0 ≤ c x)
    (hbad : ∀ x ∈ U, mass p (bad x) * Real.exp (∑ y ∈ near scope U (scope x), c y) ≤
      1 - Real.exp (-c x)) :
    Real.exp (-(∑ x ∈ U, c x)) ≤ mass p (avoid bad U) ∧
    ∀ (s : Finset I) (E : (I → B) → Prop), Reads s E →
      mass p (fun w => avoid bad U w ∧ E w) ≤
        mass p E * Real.exp (∑ x ∈ near scope U s, c x) * mass p (avoid bad U) := by
  have ht := retention p bad scope c hp h₀ hs U hc hbad
  refine ⟨?_,fun _ _ he => cut p bad scope c hp h₀ hs U he ht⟩
  have hh := chain (P := fun T => mass p (avoid bad T)) c ht ∅ (empty_subset _)
  have hm : mass p (avoid bad ∅) = 1 := by simp [mass,sum_filter,avoid,total p hp]
  simpa only [sdiff_empty,hm,mul_one] using hh

end AKSChecks.Arcs.ProductLaw
end
