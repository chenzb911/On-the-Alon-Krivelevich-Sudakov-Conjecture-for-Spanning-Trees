import Geometry

/- Coverage by legal exposure schedules, prior to forgetting the
partners. R is the finite set of edges that remain to be exposed. -/
open Finset
noncomputable section
namespace AKSChecks.Geometry.Rooting
variable {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype V]
variable (Q : Rooting E V)

def front (R : Finset E) :=
  R.filter fun e => ∀ f ∈ R, ¬ Q.below e ⊂ Q.below f

def known (R : Finset E) :=
  univ.filter fun x => ∀ e ∈ R, x ∉ Q.below e

def path (R : Finset E) (x : V) := R.filter fun e => x ∈ Q.below e

variable {Q} {R T : Finset E}

omit [Fintype V] [DecidableEq E] in
theorem front_exists (hr : R.Nonempty) (Q : Rooting E V) : (Q.front R).Nonempty := by
  obtain ⟨e,he,hmax⟩ := exists_max_image R (fun e => (Q.below e).card) hr
  exact ⟨e,mem_filter.mpr ⟨he,fun f hf h => not_lt.mpr (hmax f hf) (card_lt_card h)⟩⟩

omit [DecidableEq E] in
theorem frontier_valid (hR : R ⊆ Q.edges) (hsep : Set.InjOn Q.below ↑Q.edges) :
    Q.Frontier (Q.front R) (Q.known R) := by
  refine ⟨(filter_subset _ _).trans hR,?_,?_,?_⟩
  · intro x hx
    have hp : (Q.path R x).Nonempty := by
      by_contra h
      apply hx
      exact mem_filter.mpr ⟨mem_univ _,fun e he hm => h ⟨e,mem_filter.mpr ⟨he,hm⟩⟩⟩
    obtain ⟨e,he,hmax⟩ := exists_max_image (Q.path R x) (fun e => (Q.below e).card) hp
    obtain ⟨he',hxe⟩ := mem_filter.mp he
    refine ⟨e,mem_filter.mpr ⟨he',?_⟩,hxe⟩
    intro f hf hsub
    exact not_lt.mpr (hmax f (mem_filter.mpr ⟨hf,hsub.1 hxe⟩)) (card_lt_card hsub)
  · intro e he f hf x hx hy
    obtain ⟨he',hemax⟩ := mem_filter.mp he
    obtain ⟨hf',hfmax⟩ := mem_filter.mp hf
    apply hsep (hR he') (hR hf')
    rcases Q.laminar e (hR he') f (hR hf') x hx hy with h | h
    · exact Subset.antisymm h (by by_contra hn; exact hemax f hf' ⟨h,hn⟩)
    · exact Subset.antisymm (by by_contra hn; exact hfmax e he' ⟨h,hn⟩) h
  · intro e he x hx hknown
    exact (mem_filter.mp hknown).2 e (mem_filter.mp he).1 hx

omit [Fintype V] [DecidableEq E] in
theorem path_order (hR : R ⊆ Q.edges) {x : V} {e : E} (he : e ∈ Q.front R)
    (hx : x ∈ Q.below e) {a : E} (ha : a ∈ Q.path R x) : Q.below a ⊆ Q.below e := by
  obtain ⟨he',hm⟩ := mem_filter.mp he
  obtain ⟨ha',hx'⟩ := mem_filter.mp ha
  rcases Q.laminar a (hR ha') e (hR he') x hx' hx with h | h
  · exact h
  · by_contra hn
    exact hm a ha' ⟨h,hn⟩

omit [Fintype V] [DecidableEq E] in
theorem paths_apart (hR : R ⊆ Q.edges) (hsep : Set.InjOn Q.below ↑Q.edges)
    {x y : V} {e f : E} (he : e ∈ Q.front R) (hf : f ∈ Q.front R) (hne : f ≠ e)
    (hx : x ∈ Q.below f) (hy : y ∈ Q.below e) :
    Disjoint (Q.path R x) (Q.path R y) := by
  apply disjoint_left.mpr
  intro a ha hb
  have hx' := path_order hR he hy hb (mem_filter.mp ha).2
  obtain ⟨he',hemax⟩ := mem_filter.mp he
  obtain ⟨hf',hfmax⟩ := mem_filter.mp hf
  apply hne
  apply hsep (hR hf') (hR he')
  rcases Q.laminar f (hR hf') e (hR he') _ hx hx' with h | h
  · exact Subset.antisymm h (by by_contra hn; exact hfmax e he' ⟨h,hn⟩)
  · exact Subset.antisymm (by by_contra hn; exact hemax f hf' ⟨h,hn⟩) h

/-- Priority is independent of the hidden labels. The choice made by
Classical.choose below depends only on Q, T, the factors and R. -/
def priority (Q : Rooting E V) (T : Finset E) (γ : E → ℝ) (e : E) :=
  if γ e = 1 then T.card+1 else (Q.block T e).card

omit [Fintype V] [DecidableEq E] in
theorem exists_pick (Q : Rooting E V) (T : Finset E) (γ : E → ℝ) (hr : R.Nonempty) :
    ∃ e ∈ Q.front R, ∀ f ∈ Q.front R, Q.priority T γ f ≤ Q.priority T γ e :=
  exists_max_image _ _ (front_exists hr Q)

def pick (Q : Rooting E V) (T : Finset E) (γ : E → ℝ) (hr : R.Nonempty) :=
  Classical.choose (Q.exists_pick T γ hr)

omit [Fintype V] [DecidableEq E] in
theorem priority_rule (Q : Rooting E V) (T : Finset E) (γ : E → ℝ) (hr : R.Nonempty)
    (hg : ∀ a ∈ Q.edges, γ a ≤ 1) (hR : R ⊆ Q.edges) :
    Q.pick T γ hr ∈ Q.front R ∧
    (γ (Q.pick T γ hr) = 1 ∨ (∀ f ∈ Q.front R, γ f < 1 ∧
      (Q.block T f).card ≤ (Q.block T (Q.pick T γ hr)).card)) := by
  obtain ⟨he,hmax⟩ := Classical.choose_spec (Q.exists_pick T γ hr)
  generalize hp : Q.pick T γ hr = e
  change Q.pick T γ hr ∈ Q.front R at he
  change ∀ f ∈ Q.front R, Q.priority T γ f ≤ Q.priority T γ (Q.pick T γ hr) at hmax
  rw [hp] at he hmax
  refine ⟨he,?_⟩
  by_cases h : γ e = 1
  · exact .inl h
  right
  intro f hf
  have hi := hmax f hf
  rw [priority,priority,if_neg h] at hi
  have hc : (Q.block T e).card ≤ T.card := card_le_card (filter_subset _ _)
  by_cases h' : γ f = 1
  · rw [if_pos h'] at hi; omega
  rw [if_neg h'] at hi
  exact ⟨lt_of_le_of_ne (hg f (hR (mem_filter.mp hf).1)) h',hi⟩

/-- One step reveals exactly a singleton, a fork, one segment to a
known endpoint, or two disjoint segments. -/
inductive Step (Q : Rooting E V) (T : Finset E) (γ : E → ℝ)
    (C : Finset (Conflict V)) (R : Finset E) (e : E) : Finset E → Prop
  | singleton (h : γ e = 1) : Step Q T γ C R e {e}
  | fork {w} (hw : w ∈ C) (hg : γ e < 1) (hf : w.fork = true)
      (hr : Q.block T e = ∅) (hl : w.left ∈ Q.below e) (hu : w.right ∈ Q.below e) :
      Step Q T γ C R e (Q.path R w.left ∪ Q.path R w.right)
  | target {w x y} (hw : w ∈ C) (hg : γ e < 1) (hxy : EitherEnd w x y)
      (hy : y ∈ Q.below e) (hx : x ∈ Q.known R)
      (hb : Q.signature T x = Q.block T e ∨
        ∃ s ∈ T, Q.signature T x = insert s (Q.block T e))
      (coord : w.fork = true → Q.block T e = ∅) :
      Step Q T γ C R e (Q.path R y)
  | pair {w x y f} (hw : w ∈ C) (hg : γ e < 1) (hxy : EitherEnd w x y)
      (hy : y ∈ Q.below e) (hf : f ∈ Q.front R) (hf0 : γ f < 1)
      (hx : x ∈ Q.below f) (hne : f ≠ e) (hb : Q.block T f = Q.block T e)
      (hd : Disjoint (Q.path R x) (Q.path R y))
      (coord : w.fork = true → Q.block T e = ∅) :
      Step Q T γ C R e (Q.path R x ∪ Q.path R y)

inductive Schedule (Q : Rooting E V) (T : Finset E) (γ : E → ℝ)
    (C : Finset (Conflict V)) : Finset E → Prop
  | done : Schedule Q T γ C ∅
  | move {R J} (hr : R.Nonempty) (step : Step Q T γ C R (Q.pick T γ hr) J)
      (hj : J ⊆ R) (hn : J.Nonempty) (next : Schedule Q T γ C (R \ J)) :
      Schedule Q T γ C R

/-- Every nonzero signed multicut sum yields a complete sequence of
admissible moves. There is no assumption that such a sequence exists. -/
theorem successful_schedule (Q : Rooting E V) (γ : E → ℝ) (C : Finset (Conflict V))
    (hsep : Set.InjOn Q.below ↑Q.edges) (hg : ∀ e ∈ Q.edges, γ e ≤ 1)
    (hnz : (∑ S ∈ cuts Q.edges (C.image Q.region), (-1 : ℤ)^S.card) ≠ 0) :
    ∃ T ∈ cuts Q.edges (C.image Q.region), Schedule Q T γ C Q.edges := by
  classical
  obtain ⟨T,hT,hwit⟩ := geometric_witnesses Q C hnz
  have ht : T ⊆ Q.edges := mem_powerset.mp (mem_filter.mp hT).1
  refine ⟨T,hT,?_⟩
  suffices ∀ R ⊆ Q.edges, Schedule Q T γ C R from this Q.edges Subset.rfl
  intro R
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    intro hR
    by_cases hne : R.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hne]
      exact .done
    let e := Q.pick T γ hne
    obtain ⟨he,hrule⟩ := priority_rule Q T γ hne hg hR
    have her : e ∈ R := (mem_filter.mp he).1
    have take (J : Finset E) (hj : J ⊆ R) (hn : e ∈ J) (hs : Step Q T γ C R e J) :
        Schedule Q T γ C R :=
      .move hne hs hj ⟨e,hn⟩ (ih _ (sdiff_ssubset hj ⟨e,hn⟩) (sdiff_subset.trans hR))
    rcases hrule with h1 | hmax
    · exact take {e} (singleton_subset_iff.mpr her) (mem_singleton_self _) (.singleton h1)
    obtain ⟨w,hw,s,hs,hp,he',hr,_⟩ := hwit e (hR her)
    have coord : w.fork = true → Q.block T e = ∅ := fun hf =>
      (parent_block ht hp he' hr).trans (fork_at_root ht hp hf)
    have he0 : γ e < 1 := (hmax e he).1
    have hsub (x : V) : Q.path R x ⊆ R := filter_subset _ _
    have hmem (x : V) (hx : x ∈ Q.below e) : e ∈ Q.path R x := mem_filter.mpr ⟨her,hx⟩
    rcases frontier_move (frontier_valid hR hsep) ht hp he' hr he
        (fun f hf => (hmax f hf).2) with hfork | hpairs
    · obtain ⟨hfo,hb,hl,hu⟩ := hfork
      exact take _ (union_subset (hsub _) (hsub _)) (mem_union_left _ (hmem _ hl))
        (.fork hw he0 hfo hb hl hu)
    obtain ⟨x,y,hxy,hy,_,hcase⟩ := hpairs
    rcases hcase with ⟨hx,hb⟩ | ⟨f,hf,hfe,hx,hb⟩
    · exact take _ (hsub y) (hmem y hy)
        (.target hw he0 hxy hy hx (hb.imp_right fun heq => ⟨s,hs,heq⟩) coord)
    · exact take _ (union_subset (hsub x) (hsub y)) (mem_union_right _ (hmem y hy))
        (.pair hw he0 hxy hy hf (hmax f hf).1 hx hfe hb.symm (paths_apart hR hsep he hf hfe hx hy) coord)

end AKSChecks.Geometry.Rooting
end
