import QuotientTerm
import Ordered

/- A nonempty connected edge subset of the original tree can be rooted
without choosing any additional structure on the host graph. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest
open Trees Messages
variable {n : ℕ} {F : Edges n} {r : Fin n} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]

def Ranks (F : Edges n) (r : Fin n) (S : Finset (Fin n)) (d : Fin n → ℕ) :=
  ∀ x ∈ S, x ≠ r → ∃ y ∈ S, ∃ e ∈ F, d y < d x ∧ s(y,x) = s(e.1,e.2)

theorem earlier {S : Finset (Fin n)} {x : Fin n} (h : Crosses F S x) :
    ∃ y ∈ S, ∃ e ∈ F, s(y,x) = s(e.1,e.2) := by
  obtain ⟨e,he⟩ := h.2
  obtain ⟨ha,hb⟩ := mem_filter.mp he
  obtain ⟨ha,hc⟩ := mem_filter.mp ha
  rcases hb with h₁|h₂
  · have hy := hc.resolve_left (fun hi => h.1 (h₁ ▸ hi))
    exact ⟨e.2,hy,e,ha,by rw [← h₁,Sym2.eq_swap]⟩
  · have hy := hc.resolve_right (fun hi => h.1 (h₂ ▸ hi))
    exact ⟨e.1,hy,e,ha,by rw [← h₂]⟩

theorem grow_ranks (hf : full F) {S : Finset (Fin n)} (hs : S ⊆ vertices F) (hr : r ∈ S)
    (d : Fin n → ℕ) (h : Ranks F r S d) : ∃ g, Ranks F r (vertices F) g := by
  by_cases he : S = vertices F
  · exact ⟨d,he ▸ h⟩
  obtain ⟨w,hw,hno⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hs,he⟩)
  obtain ⟨v,hv⟩ := crossing (hf.2 _ (hs hr) _ hw) hr hno
  obtain ⟨y,hy,e,he',hxy⟩ := earlier hv
  let g := Function.update d v (d y + 1)
  have hg (z : Fin n) (hz : z ∈ S) : g z = d z :=
    Function.update_of_ne (fun (eq : z = v) => hv.1 (eq ▸ hz)) _ _
  have hu := insert_subset (cross_vertex hv) hs
  apply grow_ranks hf hu (mem_insert_of_mem hr) g
  intro x hx hn
  rcases mem_insert.mp hx with rfl|hx
  · exact ⟨y,mem_insert_of_mem hy,e,he',by rw [hg y hy]; simp [g],hxy⟩
  obtain ⟨z,hz,p,hp,hd,hend⟩ := h x hx hn
  exact ⟨z,mem_insert_of_mem hz,p,hp,by rw [hg z hz,hg x hx]; exact hd,hend⟩
termination_by (vertices F).card - S.card
decreasing_by
  have := card_le_card hu
  rw [card_insert_of_not_mem hv.1] at this ⊢
  omega

theorem parents (tree : T.IsTree) (hF : F ⊆ edges T) (hf : full F) (hr : r ∈ vertices F) :
    ∃ (q : Eliminate.Tree ↥(vertices F)) (v : ↥F → ↥(vertices F)),
      (∀ e, v e ≠ q.root) ∧ Function.Injective v ∧ (∀ u, u ≠ q.root → ∃ e, v e = u) ∧
      ∀ e, s((q.parent (v e)).val,(v e).val) = s(e.val.1,e.val.2) := by
  obtain ⟨d,hd⟩ := grow_ranks hf (singleton_subset_iff.mpr hr) (mem_singleton_self r)
    (fun _ => 0) (by intro x hx hn; exact (hn (mem_singleton.mp hx)).elim)
  let U := (vertices F).erase r
  have h (u : ↥U) : ∃ y : ↥(vertices F), ∃ e : ↥F, d y < d u ∧ s(y.val,u.val) = s(e.val.1,e.val.2) := by
    obtain ⟨hn,hu⟩ := mem_erase.mp u.property
    obtain ⟨y,hy,e,he,h₁,h₂⟩ := hd u hu hn
    exact ⟨⟨y,hy⟩,⟨e,he⟩,h₁,h₂⟩
  choose p e he using h
  have hin : Function.Injective e := by
    intro x y eq
    have hi := (he x).2
    rw [eq,← (he y).2] at hi
    rcases Sym2.eq_iff.mp hi with hh|hh
    · exact Subtype.ext hh.2
    · have hx := (he x).1
      have hy := (he y).1
      rw [hh.1] at hx
      rw [← hh.2] at hy
      omega
  have hcard : Fintype.card ↥U = Fintype.card ↥F := by
    rw [Fintype.card_coe,Fintype.card_coe]
    exact Nat.add_right_cancel ((card_erase_add_one hr).trans (full_size tree hF hf))
  let b := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨hin,hcard⟩)
  let v := fun a : ↥F => (⟨(b.symm a).val,(mem_erase.mp (b.symm a).property).2⟩ : ↥(vertices F))
  let par := fun x : ↥(vertices F) => if hn : x.val ≠ r then p ⟨x.val,mem_erase.mpr ⟨hn,x.property⟩⟩ else x
  have up (x : ↥(vertices F)) (hn : x ≠ ⟨r,hr⟩) : d (par x) < d x := by
    have hh : x.val ≠ r := fun h => hn (Subtype.ext h)
    simp only [par,dif_pos hh]
    exact (he ⟨x.val,mem_erase.mpr ⟨hh,x.property⟩⟩).1
  refine ⟨⟨⟨r,hr⟩,par,fun x => d x,up⟩,v,?_,?_,?_,?_⟩
  · intro a eq
    exact (mem_erase.mp (b.symm a).property).1 (congrArg Subtype.val eq)
  · intro a c eq
    exact b.symm.injective (Subtype.ext (congrArg (fun z : ↥(vertices F) => z.val) eq))
  · intro u hu
    let x : ↥U := ⟨u.val,mem_erase.mpr ⟨fun eq => hu (Subtype.ext eq),u.property⟩⟩
    exact ⟨b x,Subtype.ext (congrArg (fun z : ↥U => z.val) (b.symm_apply_apply x))⟩
  · intro a
    have heq : par (v a) = p (b.symm a) := by
      have hn : (v a).val ≠ r := (mem_erase.mp (b.symm a).property).1
      simp only [par,dif_pos hn]
      rfl
    change s((par (v a)).val,(v a).val) = _
    rw [heq]
    have hh := (he (b.symm a)).2
    rw [show e (b.symm a) = a from b.apply_symm_apply a] at hh
    exact hh

end AKSChecks.Sampling.Forest
end
