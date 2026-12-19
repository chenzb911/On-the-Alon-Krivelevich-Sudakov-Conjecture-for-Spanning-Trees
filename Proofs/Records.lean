import Schedule

/- The compressed record. An owner map identifies the first edge
of each part. It is recovered from the first-edge bits, not stored
as one edge name per edge. There is no pairing field. -/
open Finset
noncomputable section
namespace AKSChecks.Geometry.Rooting
variable {E V : Type*} [DecidableEq E] [DecidableEq V] {Q : Rooting E V}

/-- The owner of an edge is its closest ancestor in the set of starts.
Here the ancestor relation includes equality. -/
structure PartitionOK (Q : Rooting E V) (owner : E → E) : Prop where
  inside : ∀ e ∈ Q.edges, owner e ∈ Q.edges
  ancestor : ∀ e ∈ Q.edges, Q.below e ⊆ Q.below (owner e)
  fixed : ∀ e ∈ Q.edges, owner (owner e) = owner e
  convex : ∀ e ∈ Q.edges, ∀ x ∈ Q.edges, Q.below e ⊆ Q.below x →
    Q.below x ⊆ Q.below (owner e) → owner x = owner e
  outside : ∀ e ∉ Q.edges, owner e = e

def starts (Q : Rooting E V) (owner : E → E) :=
  Q.edges.filter fun e => owner e = e

omit [DecidableEq V] in
theorem owner_unique (nonempty : ∀ e ∈ Q.edges, (Q.below e).Nonempty)
    {f g : E → E} (hf : Q.PartitionOK f) (hg : Q.PartitionOK g)
    (hs : Q.starts f = Q.starts g) : f = g := by
  funext e
  by_cases he : e ∈ Q.edges
  · have he1 : f e ∈ Q.starts f := mem_filter.mpr ⟨hf.inside _ he,hf.fixed _ he⟩
    have he2 : g e ∈ Q.starts g := mem_filter.mpr ⟨hg.inside _ he,hg.fixed _ he⟩
    rw [hs] at he1
    rw [← hs] at he2
    obtain ⟨x,hx⟩ := nonempty e he
    rcases Q.laminar _ (hf.inside _ he) _ (hg.inside _ he) x
      (hf.ancestor _ he hx) (hg.ancestor _ he hx) with h | h
    · exact (mem_filter.mp he1).2.symm.trans
        (hg.convex _ he _ (hf.inside _ he) (hf.ancestor _ he) h)
    · exact (hf.convex _ he _ (hg.inside _ he) (hg.ancestor _ he) h).symm.trans
        (mem_filter.mp he2).2
  · exact (hf.outside e he).trans (hg.outside e he).symm

/-- The cut, owner, singleton and fork starts, and endpoint marks.
Every remaining start denotes a segment. -/
structure Record (E V : Type*) where
  cut : Finset E
  owner : E → E
  singles : Finset E
  forks : Finset E
  marks : Finset V

def fits (Q : Rooting E V) (r : Record E V) :=
  r.cut ⊆ Q.edges ∧ Q.PartitionOK r.owner ∧ r.singles ⊆ Q.edges ∧ r.forks ⊆ Q.edges

omit [DecidableEq V] in
theorem records_card [Fintype V] (nonempty : ∀ e ∈ Q.edges, (Q.below e).Nonempty)
    (hn : Fintype.card V ≤ 2 * Q.edges.card)
    (R : Finset (Record E V)) (valid : ∀ r ∈ R, Q.fits r) :
    R.card ≤ 64^Q.edges.card := by
  classical
  let encode := fun r : Record E V => (r.cut, Q.starts r.owner, r.singles, r.forks, r.marks)
  let P := Q.edges.powerset
  let L := P ×ˢ (P ×ˢ (P ×ˢ (P ×ˢ (univ : Finset V).powerset)))
  have hsub (r : Record E V) (hr : r ∈ R) : encode r ∈ L := by
    obtain ⟨hc,_,hs,hf⟩ := valid r hr
    simp only [L,P,encode,mem_product,mem_powerset]
    exact ⟨hc,filter_subset _ _,hs,hf,subset_univ _⟩
  have hinj : Set.InjOn encode ↑R := by
    rintro ⟨c,f,s,w,m⟩ hr ⟨c',g,s',w',m'⟩ hr' he
    simp only [encode,Prod.mk.injEq] at he
    obtain ⟨rfl,hst,rfl,rfl,rfl⟩ := he
    have hfg := owner_unique nonempty (valid _ hr).2.1 (valid _ hr').2.1 hst
    change f = g at hfg
    subst g
    rfl
  apply (card_le_card_of_injOn encode hsub hinj).trans
  simp only [L,P,card_product,card_powerset,card_univ]
  rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, show (64:ℕ) = 2^6 by norm_num, ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The invariant needed to turn a sequence of path removals into
a partition. No descendant is exposed before one of its ancestors. -/
def Closed (Q : Rooting E V) (R : Finset E) : Prop :=
  ∀ e ∈ R, ∀ a ∈ Q.edges, Q.below a ⊆ Q.below e → a ∈ R

omit [DecidableEq E] [DecidableEq V] in
theorem closed_initial (Q : Rooting E V) : Q.Closed Q.edges :=
  fun _ _ _ ha _ => ha

theorem remove_paths {R : Finset E} (hc : Q.Closed R) (Z : Finset V) :
    Q.Closed (R \ Z.biUnion (Q.path R)) := by
  intro e he a ha hsub
  obtain ⟨her,hen⟩ := mem_sdiff.mp he
  refine mem_sdiff.mpr ⟨hc e her a ha hsub,?_⟩
  intro h
  obtain ⟨x,hx,hax⟩ := mem_biUnion.mp h
  exact hen (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨her,hsub (mem_filter.mp hax).2⟩⟩)

theorem remove_single {R : Finset E} (hc : Q.Closed R) (sep : Set.InjOn Q.below ↑Q.edges)
    (hr : R ⊆ Q.edges) {e : E} (he : e ∈ Q.front R) :
    Q.Closed (R \ {e}) := by
  intro a ha b hb hsub
  obtain ⟨har,han⟩ := mem_sdiff.mp ha
  obtain ⟨her,hem⟩ := mem_filter.mp he
  refine mem_sdiff.mpr ⟨hc a har b hb hsub,?_⟩
  rw [mem_singleton]
  rintro rfl
  have hne : a ≠ b := by simpa using han
  have hnot : ¬Q.below a ⊆ Q.below b := fun h => hne (sep (hr har) hb (Subset.antisymm h hsub))
  exact hem a har ⟨hsub,hnot⟩

/-- A convex assignment on a subset R. The convexity test uses the
whole tree, so assignments on disjoint parts can be glued. -/
structure On (Q : Rooting E V) (R : Finset E) (f : E → E) : Prop where
  inside : ∀ a ∈ R, f a ∈ R
  ancestor : ∀ a ∈ R, Q.below a ⊆ Q.below (f a)
  fixed : ∀ a ∈ R, f (f a) = f a
  convex : ∀ a ∈ R, ∀ b ∈ Q.edges, Q.below a ⊆ Q.below b →
    Q.below b ⊆ Q.below (f a) → b ∈ R ∧ f b = f a

def glue (R : Finset E) (f g : E → E) (a : E) := if a ∈ R then f a else g a

omit [DecidableEq V] in
theorem on_union {R S : Finset E} {f g : E → E} (hf : Q.On R f) (hg : Q.On S g)
    (hd : Disjoint R S) : Q.On (R ∪ S) (glue R f g) := by
  have left (a : E) (ha : a ∈ R) : glue R f g a = f a := if_pos ha
  have right (a : E) (ha : a ∈ S) : glue R f g a = g a :=
    if_neg (disjoint_left.mp hd.symm ha)
  constructor
  · intro a ha
    rcases mem_union.mp ha with h | h
    · rw [left a h]; exact mem_union_left _ (hf.inside a h)
    · rw [right a h]; exact mem_union_right _ (hg.inside a h)
  · intro a ha
    rcases mem_union.mp ha with h | h
    · rw [left a h]; exact hf.ancestor a h
    · rw [right a h]; exact hg.ancestor a h
  · intro a ha
    rcases mem_union.mp ha with h | h
    · rw [left a h, left _ (hf.inside a h), hf.fixed a h]
    · rw [right a h, right _ (hg.inside a h), hg.fixed a h]
  · intro a ha b hb hs ht
    rcases mem_union.mp ha with h | h
    · rw [left a h] at ht ⊢
      obtain ⟨hbr,he⟩ := hf.convex a h b hb hs ht
      exact ⟨mem_union_left _ hbr,(left b hbr).trans he⟩
    · rw [right a h] at ht ⊢
      obtain ⟨hbs,he⟩ := hg.convex a h b hb hs ht
      exact ⟨mem_union_right _ hbs,(right b hbs).trans he⟩

theorem on_paths {R : Finset E} (hc : Q.Closed R) (hr : R ⊆ Q.edges)
    {e : E} (he : e ∈ Q.front R) (Z : Finset V) (hn : Z.Nonempty)
    (hz : ∀ z ∈ Z, z ∈ Q.below e) :
    Q.On (Z.biUnion (Q.path R)) (fun _ => e) := by
  have her := (mem_filter.mp he).1
  obtain ⟨x,hx⟩ := hn
  constructor
  · exact fun _ _ => mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨her,hz x hx⟩⟩
  · intro a ha
    obtain ⟨y,hy,hay⟩ := mem_biUnion.mp ha
    exact path_order hr he (hz y hy) hay
  · exact fun _ _ => rfl
  · intro a ha b hb hs ht
    obtain ⟨y,hy,hay⟩ := mem_biUnion.mp ha
    exact ⟨mem_biUnion.mpr ⟨y,hy,mem_filter.mpr
      ⟨hc e her b hb ht,hs (mem_filter.mp hay).2⟩⟩,rfl⟩

variable [Fintype V]

/-- A chosen pair is sent to two different owners. That pairing is
not represented in the final owner map. -/
def moveOwner (Q : Rooting E V) (R : Finset E) (a : E) : E := by
  classical
  exact if h : ∃ e ∈ Q.front R, Q.below a ⊆ Q.below e then h.choose else a

omit [Fintype V] [DecidableEq E] in
theorem owner_front (sep : Set.InjOn Q.below ↑Q.edges)
    (hn : ∀ e ∈ Q.edges, (Q.below e).Nonempty) {R : Finset E} (hr : R ⊆ Q.edges)
    {e a : E} (he : e ∈ Q.front R) (ha : a ∈ R)
    (hsub : Q.below a ⊆ Q.below e) : Q.moveOwner R a = e := by
  have hc : ∃ f ∈ Q.front R, Q.below a ⊆ Q.below f := ⟨e,he,hsub⟩
  unfold moveOwner
  rw [dif_pos hc]
  obtain ⟨hf,hfsub⟩ := hc.choose_spec
  obtain ⟨x,hx⟩ := hn _ (hr ha)
  obtain ⟨her,hem⟩ := mem_filter.mp he
  obtain ⟨hfr,hfm⟩ := mem_filter.mp hf
  apply sep (hr hfr) (hr her)
  rcases Q.laminar _ (hr hfr) _ (hr her) _ (hfsub hx) (hsub hx) with h | h
  · exact Subset.antisymm h (by by_contra hh; exact hfm e her ⟨h,hh⟩)
  · exact Subset.antisymm (by by_contra hh; exact hem _ hfr ⟨h,hh⟩) h

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem replace_on {R : Finset E} {f g : E → E} (hf : Q.On R f)
    (he : ∀ a ∈ R, g a = f a) : Q.On R g := by
  constructor
  · intro a ha; rw [he a ha]; exact hf.inside a ha
  · intro a ha; rw [he a ha]; exact hf.ancestor a ha
  · intro a ha; rw [he a ha,he _ (hf.inside _ ha),hf.fixed _ ha]
  · intro a ha b hb hs ht
    rw [he a ha] at ht ⊢
    obtain ⟨hm,hx⟩ := hf.convex a ha b hb hs ht
    exact ⟨hm,(he b hm).trans hx⟩

omit [Fintype V] in
theorem assign_paths (sep : Set.InjOn Q.below ↑Q.edges)
    (hn : ∀ e ∈ Q.edges, (Q.below e).Nonempty)
    {R : Finset E} (hc : Q.Closed R) (hr : R ⊆ Q.edges)
    {e : E} (he : e ∈ Q.front R) (Z : Finset V) (hne : Z.Nonempty)
    (hz : ∀ z ∈ Z, z ∈ Q.below e) :
    Q.On (Z.biUnion (Q.path R)) (Q.moveOwner R) := by
  apply replace_on (on_paths hc hr he Z hne hz)
  intro a ha
  obtain ⟨x,hx,hax⟩ := mem_biUnion.mp ha
  exact owner_front sep hn hr he (mem_filter.mp hax).1 (path_order hr he (hz x hx) hax)

theorem assign_step (sep : Set.InjOn Q.below ↑Q.edges)
    (hn : ∀ e ∈ Q.edges, (Q.below e).Nonempty)
    {R J T : Finset E} (hc : Q.Closed R) (hr : R ⊆ Q.edges)
    {e : E} (he : e ∈ Q.front R) {γ : E → ℝ} {C : Finset (Conflict V)}
    (step : Step Q T γ C R e J) :
    Q.On J (Q.moveOwner R) ∧ Q.Closed (R \ J) := by
  have singlePath (f : E) (hf : f ∈ Q.front R) (x : V) (hx : x ∈ Q.below f) :
      Q.On (Q.path R x) (Q.moveOwner R) := by
    simpa using assign_paths sep hn hc hr hf {x} (singleton_nonempty x) (by simpa)
  cases step with
  | singleton =>
    refine ⟨?_,remove_single hc sep hr he⟩
    have he' := (mem_filter.mp he).1
    have hon : Q.On {e} (fun _ => e) := by
      constructor
      · exact fun _ _ => mem_singleton_self _
      · intro a ha; rw [mem_singleton.mp ha]
      · exact fun _ _ => rfl
      · intro a ha b hb hs ht
        rw [mem_singleton.mp ha] at hs
        exact ⟨mem_singleton.mpr (sep hb (hr he') (Subset.antisymm ht hs)),rfl⟩
    apply replace_on hon
    intro a ha
    rw [mem_singleton.mp ha]
    exact owner_front sep hn hr he he' Subset.rfl
  | @fork w _ _ _ _ hl hu =>
    have h := assign_paths sep hn hc hr he {w.left,w.right} (by simp)
      (by simp [hl,hu])
    simpa using And.intro h (remove_paths hc {w.left,w.right})
  | @target w x y _ _ _ hy _ _ _ =>
    exact ⟨singlePath e he y hy,by simpa using remove_paths hc {y}⟩
  | @pair w x y f _ _ _ hy hf _ hx _ _ hd _ =>
    have hon := on_union (singlePath f hf x hx) (singlePath e he y hy) hd
    refine ⟨replace_on hon ?_,by simpa using remove_paths hc {x,y}⟩
    intro a _
    simp [glue]

inductive Assigned (Q : Rooting E V) (T : Finset E) (γ : E → ℝ)
    (C : Finset (Conflict V)) : Finset E → (E → E) → Prop
  | done : Assigned Q T γ C ∅ id
  | move {R J f} (hr : R.Nonempty) (step : Step Q T γ C R (Q.pick T γ hr) J)
      (hj : J ⊆ R) (hn : J.Nonempty) (next : Assigned Q T γ C (R \ J) f) :
      Assigned Q T γ C R (glue J (Q.moveOwner R) f)

theorem assign_schedule (sep : Set.InjOn Q.below ↑Q.edges)
    (hn : ∀ e ∈ Q.edges, (Q.below e).Nonempty) {γ : E → ℝ} (hg : ∀ e ∈ Q.edges, γ e ≤ 1)
    {C : Finset (Conflict V)} {R T : Finset E} (sc : Schedule Q T γ C R)
    (hc : Q.Closed R) (hr : R ⊆ Q.edges) :
    ∃ f, Assigned Q T γ C R f ∧ Q.On R f ∧ ∀ a ∉ R, f a = a := by
  induction sc with
  | done =>
    refine ⟨id,.done,?_,fun _ _ => rfl⟩
    constructor <;> simp
  | @move R J hne hs hj hjn _ ih =>
    have he := (priority_rule Q T γ hne hg hr).1
    obtain ⟨hon,hrest⟩ := assign_step sep hn hc hr he hs
    obtain ⟨f,hf,hon',hout⟩ := ih hrest (sdiff_subset.trans hr)
    refine ⟨_,.move hne hs hj hjn hf,?_,?_⟩
    · have h := on_union hon hon' disjoint_sdiff
      rw [union_comm J, sdiff_union_of_subset hj] at h
      exact h
    · intro a ha
      rw [glue, if_neg (show a ∉ J from fun hm => ha (hj hm))]
      exact hout a (fun hm => ha (mem_sdiff.mp hm).1)

theorem partition_from_nonzero (Q : Rooting E V) (γ : E → ℝ) (C : Finset (Conflict V))
    (sep : Set.InjOn Q.below ↑Q.edges) (hn : ∀ e ∈ Q.edges, (Q.below e).Nonempty)
    (hg : ∀ e ∈ Q.edges, γ e ≤ 1)
    (hnz : (∑ S ∈ cuts Q.edges (C.image Q.region), (-1 : ℤ)^S.card) ≠ 0) :
    ∃ T ∈ cuts Q.edges (C.image Q.region), ∃ f,
      Assigned Q T γ C Q.edges f ∧ Q.PartitionOK f := by
  obtain ⟨T,hT,hsc⟩ := successful_schedule Q γ C sep hg hnz
  obtain ⟨f,hf,hon,hout⟩ := assign_schedule sep hn hg hsc (closed_initial Q) Subset.rfl
  exact ⟨T,hT,f,hf,hon.inside,hon.ancestor,hon.fixed,
    fun a ha b hb h1 h2 => (hon.convex a ha b hb h1 h2).2,hout⟩

end AKSChecks.Geometry.Rooting
end
