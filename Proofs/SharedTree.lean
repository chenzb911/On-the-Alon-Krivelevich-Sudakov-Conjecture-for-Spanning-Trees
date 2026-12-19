import PairedTheorem
import Layered

/- Use exactly the same tree for both product estimates. Edge indices
in the messages are identified with their child vertices in the
exposure experiment. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Messages.Realizes
open Data Data.TreeTypes Eliminate
variable {V E X T : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable {d : Data X T} {t : d.TreeTypes} {l : Layout V E} {q : Eliminate.Tree V}
variable (a : Realizes q l t)

include a in
theorem reindex {R : Type*} [CommMonoid R] (g : V → R) :
    ∏ v ∈ Ports.edges q, g v = ∏ e, g (a.vertex e) := by
  symm
  apply prod_bij (fun e _ => a.vertex e)
  · exact fun e _ => mem_erase.mpr ⟨a.nonroot e,mem_univ _⟩
  · exact fun _ _ _ _ h => a.inj h
  · intro u hu
    obtain ⟨e,he⟩ := a.onto u (mem_erase.mp hu).1
    exact ⟨e,mem_univ e,he⟩
  · exact fun _ _ => rfl

include a in
theorem number : (Ports.edges q).card = Fintype.card E := by
  have he : (univ.image a.vertex) = Ports.edges q := by
    ext v
    constructor
    · rintro h
      obtain ⟨e,_,rfl⟩ := mem_image.mp h
      exact mem_erase.mpr ⟨a.nonroot _,mem_univ _⟩
    · intro h
      obtain ⟨e,rfl⟩ := a.onto _ (mem_erase.mp h).1
      exact mem_image_of_mem _ (mem_univ _)
  rw [← he,card_image_of_injective _ a.inj,card_univ]

omit [Fintype E] in
theorem child_index (v : V) (h : v ≠ q.root) :
    a.ht v < a.ht (q.parent v) ∧ a.inc v ∈ a.layers (q.parent v) := by
  have hv : v ∈ q.kids (q.parent v) := mem_filter.mpr ⟨mem_univ _,h,rfl⟩
  obtain ⟨s,hs⟩ := (a.slot (q.parent v)).surjective ⟨v,hv⟩
  have hx := a.indexed (q.parent v) s
  simp only [hs] at hx
  have hu : s.1.val ≤ t.width (a.kind (q.parent v)) := Nat.le_of_lt_succ s.1.isLt
  have hp := (t.below _ _ _ (a.eligible (q.parent v)) s.1 hu).2 _ (List.get_mem _ s.2)
  rw [hx.2.2] at hp
  refine ⟨hp.1,?_⟩
  rw [layers,mem_Icc,hx.1]
  omega

omit [Fintype E] in
theorem height_chain {x v : V} (h : q.Up x v) : x = v ∨ a.ht x < a.ht v := by
  induction h with
  | refl => exact .inl rfl
  | @step x v hx _ ih =>
    have hh := (a.child_index x hx).1
    rcases ih with h | h
    · exact .inr (h ▸ hh)
    · exact .inr (hh.trans h)

omit [Fintype E] in
theorem exposure_height : Ports.height_ok q a.ht := by
  intro e _ x _
  let S := (q.group e).filter (fun i => x ∈ q.group i)
  have hinj : Set.InjOn a.ht ↑S := by
    intro i hi j hj eq
    have hu := q.mem_group.mp (mem_filter.mp hi).2
    have hv := q.mem_group.mp (mem_filter.mp hj).2
    rcases q.chain hu hv with h | h
    · exact (a.height_chain h).resolve_right (not_lt_of_ge eq.ge)
    · exact ((a.height_chain h).resolve_right (not_lt_of_ge eq.le)).symm
  have hsub : S.image a.ht ⊆ range (a.ht e+1) := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    have hu := q.mem_group.mp (mem_filter.mp hv).1
    rw [mem_range]
    rcases a.height_chain hu with rfl | h <;> omega
  simpa only [card_image_of_injOn hinj,card_range] using card_le_card hsub

def sameList (v : V) := (Ports.edges q).filter fun i =>
    q.parent i = q.parent v ∧ a.inc i = a.inc v

theorem sameList_card (e : E) :
    (a.sameList (a.vertex e)).card = (Positions.block (index l) (index l e)).card := by
  symm
  apply card_bij (fun i _ => a.vertex i)
  · intro i hi
    have hh := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨a.nonroot _,mem_univ _⟩,
      by rw [a.par,a.par]; exact congrArg Prod.fst hh,
      by rw [a.layer,a.layer]; exact congrArg Prod.snd hh⟩
  · exact fun _ _ _ _ h => a.inj h
  · intro v hv
    obtain ⟨h,hh,h'⟩ := mem_filter.mp hv
    obtain ⟨i,rfl⟩ := a.onto _ (mem_erase.mp h).1
    rw [a.par,a.par] at hh
    rw [a.layer,a.layer] at h'
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,Prod.ext hh h'⟩,rfl⟩

end AKSChecks.Messages.Realizes
end
