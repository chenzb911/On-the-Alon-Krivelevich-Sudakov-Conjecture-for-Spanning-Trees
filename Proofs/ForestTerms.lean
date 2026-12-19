import Products
import ForestCodes

/- Bounds for individual summands indexed by the original forest edges.
The incidence condition refers only to the endpoints of these edges. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest
open Messages Messages.Realizes Routes
variable {n k : ℕ} {F : Edges n} {V : Type} [Fintype V] [DecidableEq V]

def tracks (F : Edges n) (l : Layout V ↥F) (p : V × ℤ → Fin n) :=
  Set.InjOn p ↑(univ.image (index l)) ∧
  ∀ e : ↥F, e.val.1 = p (index l e) ∨ e.val.2 = p (index l e)

def degrees (F : Edges n) (p : V × ℤ → Fin n) (i : V × ℤ) :=
  (incident F (p i)).card

omit [Fintype V] in
theorem tracked_degree {l : Layout V ↥F} {p : V × ℤ → Fin n} (hp : tracks F l p)
    (i : V × ℤ) : (Positions.block (index l) i).card ≤ degrees F p i := by
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro e he
  rw [← (mem_filter.mp he).2]
  exact mem_filter.mpr ⟨e.property,hp.2 e⟩

omit [Fintype V] in
theorem tracked_weight {l : Layout V ↥F} {p : V × ℤ → Fin n} (hp : tracks F l p) :
    majorant l (degrees F p) ≤ weight F := by
  let s := (univ.image (index l)).image p
  have hs : s ⊆ vertices F := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨e,_,rfl⟩ := mem_image.mp hi
    obtain ⟨ha,hb⟩ := edge_support _ _ e.property
    rcases hp.2 e with h|h
    · rwa [← h]
    · rwa [← h]
  let f := fun x => ((incident F x).card.factorial : ℝ)
  have he : majorant l (degrees F p) = ∏ x ∈ s, f x := (prod_image (f := f) hp.1).symm
  rw [he,weight,← prod_sdiff hs]
  apply le_mul_of_one_le_left (prod_nonneg fun _ _ => Nat.cast_nonneg _)
  apply le_trans (le_of_eq (show (1:ℝ) = ∏ _i ∈ (vertices F) \ s, (1:ℝ) by simp))
  exact prod_le_prod (by intros; norm_num) (fun i _ => by exact_mod_cast Nat.factorial_pos (incident F i).card)

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The input to this predicate is an equality of finite sums together
with the incidence, type and mass data. It contains no estimates. -/
def Term (k : ℕ) (ρ : ℝ) (F : Edges n) (z : ℂ) : Prop :=
  ∃ (V T : Type) (_ : Fintype V) (_ : DecidableEq V)
    (d : Data (Fin n) T) (t : d.TreeTypes) (l : Layout V ↥F)
    (q : Eliminate.Tree V) (a : Realizes q l t) (Z J : Finset ℤ) (h : ℕ) (p : V × ℤ → Fin n),
    t.Covers Z J h ∧ a.mass = (vertices F).card ∧ tracks F l p ∧ d.W = W G k ∧
    d.δ = ρ ∧ (∀ j, d.u j = Profile.smooth a.support a.count j / n) ∧
    z = l.legalSum univ a.raw

variable {G} {δ C D : ℝ}
theorem term_bound (host : Host G k δ C D) (h1 : 3*δ ≤ 1) (hf : F.Nonempty)
    {z : ℂ} (h : Term G k (3*δ) F z) :
    ‖z‖ ≤ n * (commonConstant C * Real.sqrt (3*δ))^F.card * weight F := by
  obtain ⟨V,T,fin,dec,d,t,l,q,a,Z,J,H,p,cov,hm,hp,hw,hd,hu,rfl⟩ := h
  obtain ⟨e,he⟩ := hf
  have hv : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr
    ⟨_,_,a.nonroot ⟨e,he⟩⟩
  have hs : a.mass ≤ n := by rw [hm]; simpa using card_le_univ (vertices F)
  have he' : a.mass ≤ 2 * Fintype.card ↥F := by rw [hm,Fintype.card_coe]; exact vertex_bound F
  have hb := a.layered_bound host cov hv hs he' hw hd (hd ▸ h1) hu (degrees F p) (tracked_degree hp)
  rw [hd,Fintype.card_coe] at hb
  have hc := common_pos C
  exact hb.trans (mul_le_mul_of_nonneg_left (tracked_weight hp) (by positivity))

end AKSChecks.Sampling.Forest
end
