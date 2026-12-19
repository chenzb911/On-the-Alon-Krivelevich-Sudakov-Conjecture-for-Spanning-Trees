import CutBlocks

/- A coupling stronger than cancellation in expectation. For fixed
random seeds the tests agree pointwise whenever the two sets of
uniform edges agree outside the cut. -/
open Finset
noncomputable section
namespace AKSChecks.Ports
open Geometry
variable {V : Type*} [DecidableEq V] (q : Eliminate.Tree V)
variable {n d : ℕ} (o : Fin n) (w : V → Seed n d)
variable {U U' S : Finset V}

theorem clean_lift (U : Finset V) (v : V) : clean (simulate q o U w v).2 := by
  induction v using (measure q.depth).wf.induction with
  | h v ih =>
    rw [simulate]
    split
    · exact trivial
    next hv =>
      split
      · exact trivial
      · exact move_clean _ _ (ih _ (q.up _ hv))

theorem root_unchanged (same : ∀ x ∉ S, x ∈ U ↔ x ∈ U') (v : V)
    (h : tag q U S v = none) : simulate q o U w v = simulate q o U' w v := by
  induction v using (measure q.depth).wf.induction with
  | h v ih =>
    rw [simulate.eq_def q o U w v,simulate.eq_def q o U' w v]
    split
    · rfl
    next hv =>
      rw [tag,dif_neg hv] at h
      split at h
      · contradiction
      next hs =>
        simp only [← same v hs]
        split
        · rfl
        next hu =>
          rw [if_neg hu] at h
          rw [ih _ (q.up _ hv) h]

def shift (l : List (Fin d)) (z : Lift n d) : Lift n d := (z.1,run l z.2)

theorem shift_eq (l m : List (Fin d)) (z : Lift n d) (hl : clean l) (hm : clean m) :
    shift l z = shift m z ↔ l = m := by
  constructor
  · intro h
    exact right_cancel z.2 hl hm (congrArg Prod.snd h)
  · intro h; rw [h]

/-- The word between the block root and v is independent of the
initial lift of the block and of the choices on all cut edges. -/
theorem relative_word (same : ∀ x ∉ S, x ∈ U ↔ x ∈ U') (v b : V)
    (h : tag q U S v = some b) :
    ∃ l : List (Fin d), clean l ∧
      simulate q o U w v = shift l (simulate q o U w b) ∧
      simulate q o U' w v = shift l (simulate q o U' w b) := by
  induction v using (measure q.depth).wf.induction with
  | h v ih =>
    rw [tag] at h
    split at h
    · contradiction
    next hv =>
      split at h
      next =>
        have he := Option.some.inj h
        subst b
        exact ⟨[],trivial,rfl,rfl⟩
      next hs =>
        split at h
        · contradiction
        next hu =>
          obtain ⟨l,hl,h₁,h₂⟩ := ih _ (q.up _ hv) h
          have hu' : v ∉ U' := fun he => hu ((same v hs).mpr he)
          refine ⟨move (w v).2 l,move_clean _ _ hl,?_,?_⟩
          · rw [simulate,dif_neg hv,if_neg hu,h₁]
            simp only [jump,shift,move_run _ _ _ (clean_lift q o w U b)]
          · rw [simulate,dif_neg hv,if_neg hu',h₂]
            simp only [jump,shift,move_run _ _ _ (clean_lift q o w U' b)]

theorem same_lifts (same : ∀ x ∉ S, x ∈ U ↔ x ∈ U') (v y b : V)
    (h : tag q U S v = some b) (h' : tag q U S y = some b) :
    simulate q o U w v = simulate q o U w y ↔ simulate q o U' w v = simulate q o U' w y := by
  obtain ⟨l,hl,h₁,h₂⟩ := relative_word q o w same v b h
  obtain ⟨m,hm,h₃,h₄⟩ := relative_word q o w same y b h'
  rw [h₁,h₃,h₂,h₄,shift_eq l m _ hl hm,shift_eq l m _ hl hm]

variable (a : Atlas n d)

def passes (a : Atlas n d) (U S : Finset V) (z : V → Lift n d) (x y : V) : Prop :=
  tag q U S x = tag q U S y →
    if tag q U S x = none then a.read (z x) ≠ a.read (z y) else z x ≠ z y

theorem passes_same (same : ∀ x ∉ S, x ∈ U ↔ x ∈ U') (v y : V) :
    passes q a U S (simulate q o U w) v y ↔ passes q a U' S (simulate q o U' w) v y := by
  unfold passes
  rw [← tag_same q same v,← tag_same q same y]
  refine imp_congr_right (fun hh => ?_)
  cases h : tag q U S v with
  | none =>
    rw [if_pos rfl,if_pos rfl,root_unchanged q o w same v h,root_unchanged q o w same y (hh.symm.trans h)]
  | some b =>
    simp only [Option.some_ne_none,if_false,ne_eq]
    exact not_congr (same_lifts q o w same v y b h (hh.symm.trans h))

variable [Fintype V]
open scoped Classical

def conflict (z : V → Lift n d) (p : V × V) : Conflict V :=
  ⟨p.1,p.2,decide (z p.1 ≠ z p.2)⟩

def conflicts (a : Atlas n d) (F : Finset (V × V)) (z : V → Lift n d) :=
  (F.filter (fun p => a.read (z p.1) = a.read (z p.2))).image (conflict z)

def regions (a : Atlas n d) (F : Finset (V × V)) (U : Finset V) (z : V → Lift n d) :=
  (conflicts a F z).image (tree q U).region

theorem component_test (F : Finset (V × V)) (z : V → Lift n d) (hs : S ⊆ edges q) :
    S ∈ cuts (edges q) (regions q a F U z) ↔ ∀ p ∈ F, passes q a U S z p.1 p.2 := by
  apply Iff.trans ((tree q U).cut_test S hs (conflicts a F z))
  simp only [conflicts,forall_mem_image,mem_filter,and_imp]
  apply forall_congr'
  rintro ⟨v,y⟩
  apply forall_congr'
  intro _
  simp only [Rooting.separated,conflict,decide_eq_true_eq,ne_eq,sig_empty q U S hs,
    sig_eq q U S hs,passes]
  by_cases he : z v = z y
  · simp [he]
  by_cases ht : tag q U S v = tag q U S y
  · simp [ht,he]
    tauto
  simp [ht,he]
  intro _; exact or_iff_not_imp_left.mpr (fun hx hy => ht ((not_not.mp hx).trans hy.symm))

theorem pointwise_switch (F : Finset (V × V)) (hs : S ⊆ edges q)
    (same : ∀ x ∉ S, x ∈ U ↔ x ∈ U') :
    S ∈ cuts (edges q) (regions q a F U (simulate q o U w)) ↔
    S ∈ cuts (edges q) (regions q a F U' (simulate q o U' w)) := by
  rw [component_test q a F _ hs,component_test q a F _ hs]
  exact forall_congr' fun p => forall_congr' fun _ => passes_same q o w a same p.1 p.2

end AKSChecks.Ports
end
