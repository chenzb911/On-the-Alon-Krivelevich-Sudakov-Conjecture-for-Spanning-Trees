import BranchLaw
import PairEstimate

/- The common stem ends at the smallest descendant cluster containing
both marks. Removing it leaves disjoint paths consisting of local
steps only. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports
open Geometry Geometry.Rooting Paired Paired.Seeds
variable {V : Type*} [DecidableEq V] [Fintype V] (q : Eliminate.Tree V) (U : Finset V)
variable {n d : ℕ} {e t x y : V} {R : Finset V}
local notation "Q" => tree q U
local notation "p" => q.move U

theorem path_below (R : Finset V) (hx : x ∈ (Q).below t) : (Q).path R t ⊆ (Q).path R x := by
  intro i hi
  obtain ⟨hir,ht⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hir,(p).nested ((p).mem_group.mp ht) hx⟩

theorem common_stem (hR : R ⊆ edges q) (he : e ∈ R)
    (hx : x ∈ (Q).below e) (hy : y ∈ (Q).below e) :
    ∃ t ∈ R, x ∈ (Q).below t ∧ y ∈ (Q).below t ∧
      (Q).path R t = (Q).path R x ∩ (Q).path R y := by
  let S := (Q).path R x ∩ (Q).path R y
  have hn : S.Nonempty := ⟨e,mem_inter.mpr ⟨mem_filter.mpr ⟨he,hx⟩,mem_filter.mpr ⟨he,hy⟩⟩⟩
  obtain ⟨t,ht,hmin⟩ := exists_min_image S (Q).rank hn
  obtain ⟨htx,hty⟩ := mem_inter.mp ht
  obtain ⟨htr,hxt⟩ := mem_filter.mp htx
  have hyt := (mem_filter.mp hty).2
  refine ⟨t,htr,hxt,hyt,Subset.antisymm
    (subset_inter (path_below q U R hxt) (path_below q U R hyt)) ?_⟩
  intro i hi
  obtain ⟨hir,hxi⟩ := mem_filter.mp (mem_inter.mp hi).1
  have hs : (Q).below t ⊆ (Q).below i := by
    rcases (Q).laminar _ (hR htr) _ (hR hir) _ hxt hxi with h | h
    · exact h
    by_contra hh
    exact not_lt_of_ge (hmin i hi) ((Q).postorder _ (hR hir) _ (hR htr) ⟨h,hh⟩)
  exact mem_filter.mpr ⟨hir,hs (contains q U _)⟩

theorem tail_list (o : Fin n) (hR : R ⊆ edges q) (hc : (Q).Closed R)
    (ht : t ∈ R) (hx : (p).Up x t) :
    ∃ l : List V, l.Nodup ∧ l.toFinset = (Q).path R x \ (Q).path R t ∧
      ∀ w : V → Seed n d, simulate q o U w x = shift (roll w l) (simulate q o U w t) := by
  induction hx with
  | refl => exact ⟨[],List.nodup_nil,by simp,fun _ => rfl⟩
  | @step v t hv h ih =>
    obtain ⟨l,hl,he,hz⟩ := ih ht
    have hvt : (p).Up v t := .step hv h
    have hne : v ≠ t := by
      intro eq
      have hd := ((p).lower h).trans_lt ((p).up v hv)
      exact (ne_of_lt hd) (congrArg (p).depth eq.symm)
    have hu : v ∉ U := by
      intro hu
      have hp : (p).parent v = (p).root := if_pos hu
      rw [hp] at h
      exact (mem_erase.mp (hR ht)).1 ((q.move U).anti ((q.move U).top t) h)
    have hparent : (p).parent v = q.parent v := if_neg hu
    have hvr := hc t ht v (mem_erase.mpr ⟨hv,mem_univ _⟩) ((p).nested hvt)
    have nmem : v ∉ (Q).path R t := fun hm =>
      hne ((p).anti hvt ((p).mem_group.mp (mem_filter.mp hm).2))
    have hnot : v ∉ (Q).path R ((p).parent v) := by
      intro hm
      exact not_lt_of_ge ((p).lower ((p).mem_group.mp (mem_filter.mp hm).2)) ((p).up _ hv)
    have head : (Q).path R v = insert v ((Q).path R ((p).parent v)) := by
      ext i
      simp only [path,mem_filter,mem_insert]
      constructor
      · rintro ⟨hi,hm⟩
        cases (p).mem_group.mp hm with
        | refl => exact .inl rfl
        | step _ h' => exact .inr ⟨hi,(p).mem_group.mpr h'⟩
      · rintro (rfl | ⟨hi,h'⟩)
        · exact ⟨hvr,contains q U _⟩
        · exact ⟨hi,(p).mem_group.mpr (.step hv ((p).mem_group.mp h'))⟩
    refine ⟨v::l,List.nodup_cons.mpr ⟨?_,hl⟩,?_,?_⟩
    · rw [← List.mem_toFinset,he]
      exact fun h' => hnot (mem_sdiff.mp h').1
    · rw [List.toFinset_cons,he,head]
      ext i
      by_cases h' : i = v
      · subst i; simp [nmem]
      · simp [h']
    · intro w
      rw [simulate,dif_neg (show v ≠ q.root from hv),if_neg hu,← hparent,hz,roll]
      simp only [shift,jump,move_run _ _ _ (clean_lift q o w U t)]

theorem separated_tails (h : (Q).path R t = (Q).path R x ∩ (Q).path R y) :
    Disjoint ((Q).path R x \ (Q).path R t) ((Q).path R y \ (Q).path R t) := by
  apply disjoint_left.mpr
  intro i hi hj
  exact (mem_sdiff.mp hi).2 (h.symm ▸ mem_inter.mpr ⟨(mem_sdiff.mp hi).1,(mem_sdiff.mp hj).1⟩)

end AKSChecks.Ports
end
