import SpliceConnect

/- Grow a spanning tree of the quotient along crossing edges. Its
cardinality forces every original edge to be used exactly once. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest.Splices
open Trees
variable {n : ℕ} {F : Edges n} (a : Splices F)

def ranked (S : Finset ↥a.bases) (g : ↥a.bases → ℕ) :=
  ∀ x ∈ S, x ≠ a.origin → ∃ y ∈ S, ∃ e : ↥F,
    g y < g x ∧ s(y,x) = s(a.start e,a.finish e)

theorem grow {S : Finset ↥a.bases} (hr : a.origin ∈ S)
    (d : ↥a.bases → ℕ) (h : a.ranked S d) : ∃ g, a.ranked univ g := by
  by_cases he : S = univ
  · exact ⟨d,he ▸ h⟩
  obtain ⟨v,hv,y,hy,e,he'⟩ := a.crossing_out hr he
  let g := Function.update d v (d y + 1)
  have hg (z : ↥a.bases) (hz : z ∈ S) : g z = d z :=
    Function.update_of_ne (fun (eq : z = v) => hv (eq ▸ hz)) _ _
  apply grow (mem_insert_of_mem hr) g
  intro x hx hn
  rcases mem_insert.mp hx with rfl|hx
  · exact ⟨y,mem_insert_of_mem hy,e,by rw [hg y hy]; simp [g],he'⟩
  obtain ⟨z,hz,p,hd,hend⟩ := h x hx hn
  exact ⟨z,mem_insert_of_mem hz,p,by rw [hg z hz,hg x hx]; exact hd,hend⟩
termination_by Fintype.card ↥a.bases - S.card
decreasing_by
  have := card_le_univ (insert v S)
  rw [card_insert_of_not_mem hv] at this ⊢
  omega

structure Frame where
  q : Eliminate.Tree ↥a.bases
  vertex : ↥F → ↥a.bases
  nonroot : ∀ e, vertex e ≠ q.root
  inj : Function.Injective vertex
  onto : ∀ u, u ≠ q.root → ∃ e, vertex e = u
  ends : ∀ e, s(q.parent (vertex e),vertex e) = s(a.start e,a.finish e)

theorem frame {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (tree : T.IsTree)
    (hF : F ⊆ edges T) : Nonempty a.Frame := by
  obtain ⟨d,hd⟩ := a.grow (mem_singleton_self _) (fun _ => 0)
    (by intro x hx hn; exact (hn (mem_singleton.mp hx)).elim)
  let U := univ.erase a.origin
  have h (u : ↥U) : ∃ y : ↥a.bases, ∃ e : ↥F,
      d y < d u ∧ s(y,u.val) = s(a.start e,a.finish e) := by
    obtain ⟨hn,hu⟩ := mem_erase.mp u.property
    obtain ⟨y,_,e,h₁,h₂⟩ := hd u hu hn
    exact ⟨y,e,h₁,h₂⟩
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
    have hu : U.card + 1 = Fintype.card ↥a.bases :=
      (card_erase_add_one (mem_univ a.origin)).trans card_univ
    rw [Fintype.card_coe,a.order_eq tree hF] at hu
    exact Nat.add_right_cancel hu
  let b := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨hin,hcard⟩)
  let v := fun x : ↥F => (b.symm x).val
  let par := fun x : ↥a.bases => if hn : x ≠ a.origin then p ⟨x,mem_erase.mpr ⟨hn,mem_univ _⟩⟩ else x
  have up (x : ↥a.bases) (hn : x ≠ a.origin) : d (par x) < d x := by
    simp only [par,dif_pos hn]
    exact (he ⟨x,mem_erase.mpr ⟨hn,mem_univ _⟩⟩).1
  refine ⟨⟨⟨a.origin,par,d,up⟩,v,?_,?_,?_,?_⟩⟩
  · exact fun x => (mem_erase.mp (b.symm x).property).1
  · exact fun _ _ eq => b.symm.injective (Subtype.ext eq)
  · intro u hu
    let x : ↥U := ⟨u,mem_erase.mpr ⟨hu,mem_univ _⟩⟩
    exact ⟨b x,congrArg (fun z : ↥U => z.val) (b.symm_apply_apply x)⟩
  · intro x
    have heq : par (v x) = p (b.symm x) := by
      have hn : v x ≠ a.origin := (mem_erase.mp (b.symm x).property).1
      simp only [par,dif_pos hn]
      rfl
    change s(par (v x),v x) = _
    rw [heq]
    have hh := (he (b.symm x)).2
    rw [show e (b.symm x) = x from b.apply_symm_apply x] at hh
    exact hh

end AKSChecks.Sampling.Forest.Splices
end
