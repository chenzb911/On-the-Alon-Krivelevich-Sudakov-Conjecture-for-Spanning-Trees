import Bridge
import SwitchLaw

/- The unexposed set is a union of whole parts. Endpoint marks can
be read locally even when one marked endpoint is above the other. -/
open Finset
noncomputable section
namespace AKSChecks.Geometry.Rooting
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {Q : Rooting V V} {T R J s f v : Finset V} {e : V}
variable {γ : V → ℝ} {C : Finset (Conflict V)}

omit [Fintype V] in
theorem in_rest (h : e ∈ Q.front R) : e ∈ R := (mem_filter.mp h).1

theorem TaggedStep.forget (h : Q.TaggedStep T γ C R e J s f v) : Q.Step T γ C R e J := by
  cases h with
  | single h => exact .singleton h
  | fork hw hg hf hr hl hu => exact .fork hw hg hf hr hl hu
  | target hw hg hxy hy hx hb hc => exact .target hw hg hxy hy hx hb hc
  | pair hw hg hxy hy hf hf0 hx hne hb hd hc => exact .pair hw hg hxy hy hf hf0 hx hne hb hd hc

def Respects (Q : Rooting V V) (r : Record V V) (R : Finset V) (t : Record V V) : Prop :=
  (∀ i ∈ R, r.owner i = t.owner i ∧ (i ∈ r.singles ↔ i ∈ t.singles) ∧
    (i ∈ r.forks ↔ i ∈ t.forks) ∧ (i ∈ r.marks ↔ i ∈ t.marks)) ∧
  ∀ i ∈ R, ∀ j ∈ Q.edges, r.owner j = i → j ∈ R

end AKSChecks.Geometry.Rooting
namespace AKSChecks.Ports
open Geometry Geometry.Rooting
variable {V : Type*} [DecidableEq V] [Fintype V] (q : Eliminate.Tree V) (U : Finset V)
variable {R T J s f v : Finset V} {e x : V} {γ : V → ℝ} {C : Finset (Conflict V)}
local notation "Q" => tree q U

theorem separates : Set.InjOn (tree q U).below ↑(tree q U).edges :=
  (q.move U).distinct.injOn

theorem contains (e : V) : e ∈ (tree q U).below e :=
  (q.move U).mem_group.mpr (.refl _)

theorem inhabited_groups : ∀ e ∈ (tree q U).edges, ((tree q U).below e).Nonempty :=
  fun e _ => ⟨_,contains q U e⟩

theorem endpoint (hR : R ⊆ (Q).edges) (hc : (Q).Closed R)
    (he : e ∈ R) (hx : x ∈ (Q).below e) : x ∈ (Q).path R x := by
  have hu := (q.move U).mem_group.mp hx
  have hne : x ≠ q.root := by
    rintro rfl
    exact (mem_erase.mp (hR he)).1 (root_up (p := q.move U) hu)
  have hxr := hc e he x (mem_erase.mpr ⟨hne,mem_univ _⟩) ((q.move U).nested hu)
  exact mem_filter.mpr ⟨hxr,contains q U x⟩

theorem local_tags (hR : R ⊆ (Q).edges) (hc : (Q).Closed R) (he : e ∈ (Q).front R)
    (st : (Q).TaggedStep T γ C R e J s f v) : s ⊆ J ∧ f ⊆ J ∧ v ⊆ J := by
  have her := in_rest he
  cases st with
  | single => exact ⟨Subset.rfl,empty_subset _,empty_subset _⟩
  | fork hw hg hf hr hl hu =>
    exact ⟨empty_subset _,singleton_subset_iff.mpr (mem_union_left _ (mem_filter.mpr ⟨her,hl⟩)),
      insert_subset (mem_union_left _ (endpoint q U hR hc her hl))
        (singleton_subset_iff.mpr (mem_union_right _ (endpoint q U hR hc her hu)))⟩
  | target | pair => exact ⟨empty_subset _,empty_subset _,empty_subset _⟩

theorem supported {t : Record V V} (tagged : (Q).Tagged T γ C R t)
    (hR : R ⊆ (Q).edges) (hc : (Q).Closed R) :
    (∀ i ∈ R, t.owner i ∈ R) ∧ t.singles ⊆ R ∧ t.forks ⊆ R ∧ t.marks ⊆ R := by
  induction tagged with
  | done => exact ⟨fun _ hi => hi,Subset.rfl,Subset.rfl,Subset.rfl⟩
  | @move R J t s f v hr st hj _ _ ih =>
    have he := (Classical.choose_spec ((Q).exists_pick T γ hr)).1
    obtain ⟨hs,hf,hv⟩ := local_tags q U hR hc he st
    obtain ⟨hon,hcl⟩ := assign_step (separates q U) (inhabited_groups q U) hc hR he st.forget
    obtain ⟨ho,hs',hf',hv'⟩ := ih (sdiff_subset.trans hR) hcl
    refine ⟨?_,union_subset (hs.trans hj) (hs'.trans sdiff_subset),
      union_subset (hf.trans hj) (hf'.trans sdiff_subset),
      union_subset (hv.trans hj) (hv'.trans sdiff_subset)⟩
    intro i hi
    simp only [glue]
    split
    next h => exact hj (hon.inside _ h)
    next h => exact (mem_sdiff.mp (ho i (mem_sdiff.mpr ⟨hi,h⟩))).1

def part (r : Record V V) (e : V) := (edges q).filter fun i => r.owner i = e

def attachStep (T J s f v : Finset V) (b : V → V) (t : Record V V) : Record V V :=
  ⟨T,glue J b t.owner,s ∪ t.singles,f ∪ t.forks,v ∪ t.marks⟩

theorem restrict_record {r t : Record V V} (hR : R ⊆ (Q).edges) (hc : (Q).Closed R)
    (he : e ∈ (Q).front R) (st : (Q).TaggedStep T γ C R e J s f v)
    (hj : J ⊆ R) (nt : (Q).Tagged T γ C (R \ J) t)
    (keep : (Q).Respects r R (attachStep T J s f v ((Q).moveOwner R) t)) :
    (Q).Closed (R \ J) ∧ (Q).Respects r (R \ J) t ∧
    (∀ i ∈ J, part q r i = J.filter (fun j => (Q).moveOwner R j = i)) ∧
    (∀ i ∈ J, (i ∈ r.singles ↔ i ∈ s) ∧ (i ∈ r.forks ↔ i ∈ f) ∧
      (i ∈ r.marks ↔ i ∈ v)) := by
  obtain ⟨hs,hf,hv⟩ := local_tags q U hR hc he st
  obtain ⟨hon,hcl⟩ := assign_step (separates q U) (inhabited_groups q U) hc hR he st.forget
  obtain ⟨ho,hs',hf',hv'⟩ := supported q U nt (sdiff_subset.trans hR) hcl
  have hin (i : V) (hi : i ∈ J) : r.owner i = (Q).moveOwner R i := by
    simpa only [attachStep,glue,if_pos hi] using (keep.1 i (hj hi)).1
  have hout (i : V) (hi : i ∈ R \ J) : r.owner i = t.owner i := by
    simpa only [attachStep,glue,if_neg (mem_sdiff.mp hi).2] using (keep.1 i (mem_sdiff.mp hi).1).1
  refine ⟨hcl,⟨?_,?_⟩,?_,?_⟩
  · intro i hi
    obtain ⟨hir,hij⟩ := mem_sdiff.mp hi
    refine ⟨hout i hi,?_⟩
    simpa only [attachStep,mem_union,show i ∉ s from mt (@hs i) hij,
      show i ∉ f from mt (@hf i) hij,show i ∉ v from mt (@hv i) hij,false_or]
      using (keep.1 i hir).2
  · intro i hi j hj' ho'
    refine mem_sdiff.mpr ⟨keep.2 i (mem_sdiff.mp hi).1 j hj' ho',?_⟩
    intro hm
    exact (mem_sdiff.mp hi).2 (ho' ▸ hin j hm ▸ hon.inside _ hm)
  · intro i hi
    ext j
    rw [part,mem_filter,mem_filter]
    constructor
    · rintro ⟨hje,heq⟩
      have hjr := keep.2 i (hj hi) j hje heq
      by_cases h : j ∈ J
      · exact ⟨h,(hin j h).symm.trans heq⟩
      have hrj := mem_sdiff.mpr ⟨hjr,h⟩
      have hno := (mem_sdiff.mp (ho j hrj)).2
      exact (hno (((hout j hrj).symm.trans heq).symm ▸ hi)).elim
    · rintro ⟨h,eq⟩
      exact ⟨hR (hj h),(hin j h).trans eq⟩
  · intro i hi
    have no {X : Finset V} (hX : X ⊆ R \ J) : i ∉ X :=
      fun h => (mem_sdiff.mp (hX h)).2 hi
    simpa only [attachStep,mem_union,no hs',no hf',no hv',or_false] using (keep.1 i (hj hi)).2

end AKSChecks.Ports
end
