import SpliceChains

/- Splicing removes one vertex per nonroot component. A cut avoiding
all original edges is constant along every component and also along
the links to the preceding layers. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest.Splices
open Trees
variable {n : ℕ} {F : Edges n} (a : Splices F)

theorem root_free : a.root ∉ a.chosen := by
  intro h
  have := a.step _ h
  rw [a.root_zero] at this
  omega

def origin : ↥a.bases := ⟨a.root,mem_sdiff.mpr ⟨a.root_mem,a.root_free⟩⟩

theorem chosen_image : a.chosen.image (part F) = (pieces F).erase (part F a.root) := by
  ext A
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    refine mem_erase.mpr ⟨?_,mem_image_of_mem _ (a.source hx)⟩
    intro he
    have h0 := a.uniform x (a.source hx) _ a.root_mem he
    have h1 := a.step _ hx
    rw [h0,a.root_zero] at h1
    omega
  · intro h
    obtain ⟨hn,hA⟩ := mem_erase.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
    exact mem_image.mpr (a.active x hx (fun hz => hn (a.first _ hx hz)))

theorem chosen_card : a.chosen.card + 1 = (pieces F).card := by
  rw [← card_image_of_injOn a.once,a.chosen_image]
  exact card_erase_add_one (mem_image_of_mem _ a.root_mem)

theorem order_eq {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (ht : T.IsTree)
    (hs : F ⊆ edges T) : a.bases.card = F.card + 1 := by
  have h : a.bases.card + a.chosen.card = (vertices F).card := card_sdiff_add_card_eq_card a.source
  have hh := a.chosen_card
  rw [forest_size ht hs] at h
  omega

theorem constancy {P : Fin n → Prop} (hp : ∀ e : ↥F, P e.val.1 ↔ P e.val.2)
    {x y : Fin n} (h : connected F x y) : P x ↔ P y := by
  induction h with
  | rel i j h => exact hp ⟨(i,j),h⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

theorem conn_of_eq {x y : Fin n} (hx : x ∈ vertices F) (he : part F x = part F y) :
    connected F x y := by
  have hi := (support F x x).mpr ⟨hx,.refl _⟩
  rw [he] at hi
  exact rev ((support F y x).mp hi).2

theorem stable (P : Fin n → Prop) (hp : ∀ e : ↥F, P (a.rep e.val.1) ↔ P (a.rep e.val.2))
    (x : Fin n) (hx : x ∈ vertices F) : P (a.rep x) ↔ P a.root := by
  by_cases h : a.level x = 0
  · have he := constancy (P := fun t => P (a.rep t)) hp (conn_of_eq hx (a.first x hx h))
    dsimp only at he
    rw [a.free a.root_free] at he
    exact he
  obtain ⟨y,hy,he⟩ := a.active x hx h
  have h' := constancy (P := fun t => P (a.rep t)) hp (conn_of_eq (a.source hy) he)
  dsimp only at h'
  rw [a.linked hy] at h'
  exact h'.symm.trans (stable P hp (a.partner y) (a.target _ hy))
termination_by a.level x
decreasing_by
  rw [← a.uniform _ (a.source hy) _ hx he]
  exact a.down hy

def start (e : ↥F) := a.point (fstV e)
def finish (e : ↥F) := a.point (sndV e)

theorem same_level (e : ↥F) : a.level e.val.1 = a.level e.val.2 :=
  a.uniform _ (edge_support _ _ e.property).1 _ (edge_support _ _ e.property).2 (same (edge e.property))

theorem crossing_out {S : Finset ↥a.bases} (hs : a.origin ∈ S) (hn : S ≠ univ) :
    ∃ x ∉ S, ∃ y ∈ S, ∃ e : ↥F, s(y,x) = s(a.start e,a.finish e) := by
  by_contra hh
  have he (e : ↥F) : a.start e ∈ S ↔ a.finish e ∈ S := by
    constructor
    · intro h
      by_contra hx
      exact hh ⟨_,hx,_,h,e,rfl⟩
    · intro h
      by_contra hx
      exact hh ⟨_,hx,_,h,e,Sym2.eq_swap⟩
  let P := fun t : Fin n => ∃ x ∈ S, (x : ↥a.bases).val = t
  have hi (v : ↥a.bases) : P v.val ↔ v ∈ S := by
    exact ⟨fun ⟨_,hx,heq⟩ => (show _ = v from Subtype.ext heq) ▸ hx,fun h => ⟨v,h,rfl⟩⟩
  have hj (e : ↥F) : P (a.rep e.val.1) ↔ P (a.rep e.val.2) :=
    (hi (a.start e)).trans ((he e).trans (hi (a.finish e)).symm)
  apply hn
  exact eq_univ_of_forall fun v => (hi v).mp (by
    have hc := a.stable P hj _ (a.first_mem v)
    rw [a.fixed v] at hc
    exact hc.mpr ((hi a.origin).mpr hs))

end AKSChecks.Sampling.Forest.Splices
end
