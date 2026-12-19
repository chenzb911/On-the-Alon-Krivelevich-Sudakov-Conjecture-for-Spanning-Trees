import AKSChecks

/- Section 3. Represent the edge leading to a vertex by its descendant
cluster. Clusters in a rooted tree are laminar. A block is represented
by the cut edges strictly above it, so its depth is the cardinality of
this signature. -/
open Finset
noncomputable section
namespace AKSChecks.Geometry

variable {E V : Type*} [DecidableEq E] [DecidableEq V]

structure Rooting (E V : Type*) where
  edges : Finset E
  below : E → Finset V
  rank : E → ℕ
  inj : Function.Injective rank
  laminar : ∀ a ∈ edges, ∀ b ∈ edges, ∀ x ∈ below a, x ∈ below b →
    below a ⊆ below b ∨ below b ⊆ below a
  postorder : ∀ a ∈ edges, ∀ b ∈ edges, below a ⊂ below b → rank a < rank b

structure Conflict (V : Type*) where
  left : V
  right : V
  fork : Bool

namespace Rooting
variable (Q : Rooting E V)
def crosses (e : E) (w : Conflict V) : Prop :=
  (w.left ∈ Q.below e ∨ w.right ∈ Q.below e) ∧
    (w.fork = true ∨ ¬(w.left ∈ Q.below e ∧ w.right ∈ Q.below e))

def region (w : Conflict V) := Q.edges.filter fun a =>
  (w.left ∈ Q.below a ∨ w.right ∈ Q.below a) ∧
    (w.fork = true ∨ ¬(w.left ∈ Q.below a ∧ w.right ∈ Q.below a))

def block (T : Finset E) (e : E) := T.filter fun a => Q.below e ⊂ Q.below a
def signature (T : Finset E) (x : V) := T.filter fun a => x ∈ Q.below a
def common (T : Finset E) (w : Conflict V) (s : E) :=
  T.filter fun a => a ≠ s ∧ w.left ∈ Q.below a ∧ w.right ∈ Q.below a

variable {Q} {T : Finset E} {w : Conflict V} {s e : E}

omit [DecidableEq E] in
theorem region_mem : e ∈ Q.region w ↔ e ∈ Q.edges ∧ Q.crosses e w := mem_filter

theorem private_edge (hp : Q.region w ∩ T = {s}) : s ∈ Q.region w ∧ s ∈ T :=
  mem_inter.mp (hp.symm ▸ mem_singleton_self s : s ∈ Q.region w ∩ T)

theorem private_only (hp : Q.region w ∩ T = {s}) {a : E}
    (ha : a ∈ T) (hr : a ∈ Q.region w) : a = s := by
  have hm := mem_inter.mpr ⟨hr,ha⟩
  rw [hp,mem_singleton] at hm
  exact hm

omit [DecidableEq E] [DecidableEq V] in
theorem above_two (ha : e ∈ Q.edges) {a : E} (hb : a ∈ Q.edges)
    {x y : V} (hx : x ∈ Q.below e) (hy : y ∉ Q.below e)
    (hax : x ∈ Q.below a) (hay : y ∈ Q.below a) :
    Q.below e ⊂ Q.below a := by
  have hn : ¬ Q.below a ⊆ Q.below e := fun h => hy (h hay)
  exact ⟨(Q.laminar _ ha _ hb _ hx hax).resolve_right hn, hn⟩

theorem private_common (hT : T ⊆ Q.edges) (hp : Q.region w ∩ T = {s}) {a : E}
    (ha : a ∈ T) (hne : a ≠ s) (hx : w.left ∈ Q.below a ∨ w.right ∈ Q.below a) :
    w.left ∈ Q.below a ∧ w.right ∈ Q.below a ∧ w.fork = false := by
  have hn : ¬ (w.fork = true ∨ ¬(w.left ∈ Q.below a ∧ w.right ∈ Q.below a)) :=
    fun h => hne (private_only hp ha (region_mem.mpr ⟨hT ha,hx,h⟩))
  cases hf : w.fork <;> simp [hf] at hn ⊢
  tauto

/-- Every edge of a private conflict which comes no earlier than the
private cut has the same parent-block signature as that cut. -/
theorem parent_block (hT : T ⊆ Q.edges) (hp : Q.region w ∩ T = {s})
    (he : e ∈ Q.region w) (hr : Q.rank s ≤ Q.rank e) :
    Q.block T e = Q.common T w s := by
  obtain ⟨he',hc,heither⟩ := region_mem.mp he
  have hs := (region_mem.mp (private_edge hp).1).1
  ext a
  rw [block, common, mem_filter, mem_filter]
  constructor
  · rintro ⟨ha,hsub⟩
    have hne : a ≠ s := by
      rintro rfl
      exact (not_lt.mpr hr) (Q.postorder e he' a hs hsub)
    have hx := hc.imp (@hsub.1 w.left) (@hsub.1 w.right)
    obtain ⟨hl,hrr,_⟩ := private_common hT hp ha hne hx
    exact ⟨ha,hne,hl,hrr⟩
  · rintro ⟨ha,hne,hl,hrr⟩
    have hf := (private_common hT hp ha hne (.inl hl)).2.2
    have hnot := heither.resolve_left (by simp [hf])
    refine ⟨ha,?_⟩
    rcases hc with hx | hx
    · exact above_two he' (hT ha) hx (fun hy => hnot ⟨hx,hy⟩) hl hrr
    · exact above_two he' (hT ha) hx (fun hy => hnot ⟨hy,hx⟩) hrr hl

theorem endpoint (hT : T ⊆ Q.edges) (hp : Q.region w ∩ T = {s}) {x : V}
    (hx : x = w.left ∨ x = w.right) :
    Q.signature T x = Q.common T w s ∨ Q.signature T x = insert s (Q.common T w s) := by
  have hs := (private_edge hp).2
  have hiff (a : E) (hne : a ≠ s) :
      a ∈ Q.signature T x ↔ a ∈ Q.common T w s := by
    rw [signature, common, mem_filter, mem_filter]
    constructor
    · rintro ⟨ha,hm⟩
      have hh : w.left ∈ Q.below a ∨ w.right ∈ Q.below a := by
        rcases hx with rfl | rfl <;> tauto
      obtain ⟨hl,hr,_⟩ := private_common hT hp ha hne hh
      exact ⟨ha,hne,hl,hr⟩
    · rintro ⟨ha,_,hl,hr⟩
      rcases hx with rfl | rfl <;> tauto
  by_cases hm : x ∈ Q.below s
  · right
    ext a
    by_cases heq : a = s
    · subst a; simp [signature,hs,hm]
    · rw [mem_insert, or_iff_right heq, hiff a heq]
  · left
    ext a
    by_cases heq : a = s
    · subst a; simp [signature,common,hm]
    · exact hiff _ heq

theorem fork_at_root (hT : T ⊆ Q.edges) (hp : Q.region w ∩ T = {s})
    (hf : w.fork = true) : Q.common T w s = ∅ := by
  apply Finset.eq_empty_of_forall_not_mem
  intro a ha
  obtain ⟨ha',hne,hl,_⟩ := mem_filter.mp ha
  have he := (private_common hT hp ha' hne (.inl hl)).2.2
  simp [hf] at he

/-- For a second frontier subtree containing the other endpoint,
maximal block depth forces equality of the two parent blocks. -/
theorem partner_block (hT : T ⊆ Q.edges) (hp : Q.region w ∩ T = {s})
    (he : e ∈ Q.region w) (hr : Q.rank s ≤ Q.rank e)
    {f : E} (hf : f ∈ Q.edges)
    (sep : (w.left ∈ Q.below f ∧ w.right ∉ Q.below f) ∨
      (w.right ∈ Q.below f ∧ w.left ∉ Q.below f))
    (hmax : (Q.block T f).card ≤ (Q.block T e).card) :
    Q.block T e = Q.block T f := by
  apply eq_of_subset_of_card_le _ hmax
  rw [parent_block hT hp he hr]
  intro a ha
  obtain ⟨ha',_,hl,hr'⟩ := mem_filter.mp ha
  apply mem_filter.mpr
  refine ⟨ha',?_⟩
  rcases sep with h | h
  · exact above_two hf (hT ha') h.1 h.2 hl hr'
  · exact above_two hf (hT ha') h.1 h.2 hr' hl

/-- A nonzero multicut sum supplies private conflicts for all edges. -/
theorem geometric_witnesses (Q : Rooting E V) (F : Finset (Conflict V))
    (hnz : (∑ S ∈ cuts Q.edges (F.image Q.region), (-1 : ℤ)^S.card) ≠ 0) :
    ∃ T ∈ cuts Q.edges (F.image Q.region),
      ∀ e ∈ Q.edges, ∃ w ∈ F, ∃ s ∈ T, Q.region w ∩ T = {s} ∧ e ∈ Q.region w ∧
        Q.rank s ≤ Q.rank e ∧ Q.block T e = Q.block T s := by
  classical
  obtain ⟨T,hT,hsel,hfree⟩ :=
    ordered_multicut_witness Q.edges (F.image Q.region) Q.inj hnz
  have ht : T ⊆ Q.edges := mem_powerset.mp (mem_filter.mp hT).1
  refine ⟨T,hT,?_⟩
  intro e he
  by_cases hm : e ∈ T
  · obtain ⟨D,hD,hpriv⟩ := hsel e hm
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hD
    exact ⟨w,hw,e,hm,hpriv,(private_edge hpriv).1,le_rfl,rfl⟩
  · obtain ⟨s,hs,hr,D,hD,hpriv,hed⟩ := hfree e he hm
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hD
    exact ⟨w,hw,s,hs,hpriv,hed,hr.le,(parent_block ht hpriv hed hr.le).trans
      (parent_block ht hpriv (private_edge hpriv).1 le_rfl).symm⟩

/-- The frontier partitions the unexposed vertices into disjoint
descendant subtrees. Z is the set of already exposed vertices. -/
structure Frontier (Q : Rooting E V) (F : Finset E) (Z : Finset V) : Prop where
  edges : F ⊆ Q.edges
  cover : ∀ x, x ∉ Z → ∃ f ∈ F, x ∈ Q.below f
  unique : ∀ e ∈ F, ∀ f ∈ F, ∀ x ∈ Q.below e, x ∈ Q.below f → e = f
  fresh : ∀ e ∈ F, ∀ x ∈ Q.below e, x ∉ Z

def EitherEnd (w : Conflict V) (x y : V) : Prop :=
  (x = w.left ∧ y = w.right) ∨ (x = w.right ∧ y = w.left)

theorem frontier_move {F : Finset E} {Z : Finset V} (hf : Q.Frontier F Z)
    (hT : T ⊆ Q.edges) (hp : Q.region w ∩ T = {s})
    (he : e ∈ Q.region w) (hr : Q.rank s ≤ Q.rank e) (hfr : e ∈ F)
    (hmax : ∀ f ∈ F, (Q.block T f).card ≤ (Q.block T e).card) :
    (w.fork = true ∧ Q.block T e = ∅ ∧ w.left ∈ Q.below e ∧ w.right ∈ Q.below e) ∨
    ∃ x y, EitherEnd w x y ∧ y ∈ Q.below e ∧ x ∉ Q.below e ∧
      ((x ∈ Z ∧ (Q.signature T x = Q.block T e ∨
                   Q.signature T x = insert s (Q.block T e))) ∨
       ∃ f ∈ F, f ≠ e ∧ x ∈ Q.below f ∧ Q.block T e = Q.block T f) := by
  obtain ⟨_,hc,hd⟩ := region_mem.mp he
  by_cases hb : w.left ∈ Q.below e ∧ w.right ∈ Q.below e
  · have hfork := hd.resolve_right (not_not.mpr hb)
    exact .inl ⟨hfork,(parent_block hT hp he hr).trans (fork_at_root hT hp hfork),hb⟩
  have hor : ∃ x y, EitherEnd w x y ∧ y ∈ Q.below e ∧ x ∉ Q.below e := by
    rcases hc with hl | hright
    · exact ⟨w.right,w.left,.inr ⟨rfl,rfl⟩,hl,fun h => hb ⟨hl,h⟩⟩
    · exact ⟨w.left,w.right,.inl ⟨rfl,rfl⟩,hright,fun h => hb ⟨h,hright⟩⟩
  obtain ⟨x,y,hxy,hy,hx⟩ := hor
  refine .inr ⟨x,y,hxy,hy,hx,?_⟩
  by_cases hz : x ∈ Z
  · left
    rw [parent_block hT hp he hr]
    exact ⟨hz,endpoint hT hp (x := x) (by unfold EitherEnd at hxy; tauto)⟩
  · obtain ⟨f,hf',hm⟩ := hf.cover x hz
    have hne : f ≠ e := fun h => hx (h ▸ hm)
    have hny : y ∉ Q.below f := fun h => hne (hf.unique f hf' e hfr y h hy)
    refine .inr ⟨f,hf',hne,hm,partner_block hT hp he hr (hf.edges hf') ?_ (hmax f hf')⟩
    rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto

end Rooting
end AKSChecks.Geometry
end
