import ChildOrder

/- A quotient term has no parameter from the analytic estimates. A
vertex in a layer is identified with one original vertex of F, and an
edge with its original pair of endpoints, in either orientation. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest
open Messages Messages.Realizes
variable {n k : ℕ} {F : Edges n} {V : Type} [Fintype V] [DecidableEq V]

def occurrences (a : IntervalTree V ↥F) :=
  univ.biUnion fun v => (Icc (a.lo v) (a.lo v + a.width v)).image (fun i => (v,i))

theorem occurs (a : IntervalTree V ↥F) (v : V) (i : ℤ) :
    (v,i) ∈ occurrences a ↔ a.lo v ≤ i ∧ i ≤ a.lo v + a.width v := by
  simp [occurrences]

theorem number_occurrences (a : IntervalTree V ↥F) :
    (occurrences a).card = ∑ u, (a.width u + 1) := by
  unfold occurrences
  rw [card_biUnion]
  · apply sum_congr rfl
    intro u _
    rw [card_image_of_injective _ (fun i j h => (Prod.mk.inj h).2),Int.card_Icc]
    omega
  · intro u _ v _ h
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,he⟩ := mem_image.mp hy
    exact h (Prod.mk.inj he).1.symm

structure QuotientMap (a : IntervalTree V ↥F) (p : V × ℤ → Fin n) : Prop where
  bij : Set.BijOn p ↑(occurrences a) ↑(vertices F)
  ends : ∀ e : ↥F, s(p (a.q.parent (a.vertex e),a.inc (a.vertex e)),
    p (a.vertex e,a.inc (a.vertex e))) = s(e.val.1,e.val.2)

theorem from_occurrences {a : IntervalTree V ↥F} {p : V × ℤ → Fin n} (h : QuotientMap a p) :
    tracks F a.layout p ∧ ∑ u, (a.width u + 1) = (vertices F).card := by
  have hi : univ.image (index a.layout) ⊆ occurrences a := by
    intro i hk
    obtain ⟨e,_,rfl⟩ := mem_image.mp hk
    exact (occurs _ _ _).mpr (a.above _ (a.nonroot e))
  refine ⟨⟨h.bij.injOn.mono (fun _ hx => hi hx),?_⟩,?_⟩
  · intro e
    rcases Sym2.eq_iff.mp (h.ends e) with he|he
    · exact .inl he.1.symm
    · exact .inr he.1.symm
  · rw [← number_occurrences]
    exact card_bij (fun x _ => p x) (fun _ hx => h.bij.mapsTo hx)
      (fun _ hx _ hy => h.bij.injOn hx hy) (fun _ hy => by obtain ⟨u,hu,he⟩ := h.bij.surjOn hy; exact ⟨u,hu,he⟩)

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

def geometricTerm (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) (F : Edges n) (z : ℂ) :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (a : IntervalTree V ↥F) (p : V × ℤ → Fin n),
    QuotientMap a p ∧ z = a.layout.legalSum (univ : Finset (V → Fin n))
      (fun f => ∏ e, W G k (f (a.q.parent (a.vertex e))) (f (a.vertex e)))

theorem geometric_term {z : ℂ} (h : geometricTerm G k F z) (ρ : ℝ) :
    Term G k ρ F z := by
  obtain ⟨V,fin,dec,a,p,hp,hz⟩ := h
  obtain ⟨ht,hm⟩ := from_occurrences hp
  let b := a.ordered
  refine ⟨V,Signature,fin,dec,b.data (W G k) ρ,b.types (W G k) ρ,a.layout,a.q,
    b.realize (W G k) ρ,_,_,_,p,b.covers _ _,?_,ht,rfl,rfl,b.same_density _ _,hz⟩
  exact (b.same_mass _ _).trans hm

end AKSChecks.Sampling.Forest
end
