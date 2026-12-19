import SharedTree

/- The forbidden pairs in the exposure problem are precisely the
unequal pairs forbidden by the polynomial sieve. The doubled sites
handle the marked consecutive case. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Messages.Realizes
open Data Data.TreeTypes Eliminate
variable {V E X T : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable {d : Data X T} {t : d.TreeTypes} {l : Layout V E} {q : Eliminate.Tree V}
variable (a : Realizes q l t)

def exclusions (l : Layout V E) := univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ l.forbidden p.1 p.2)

omit [Fintype E] in
theorem legal_exclusions {n : ℕ} (f : V → Fin n) :
    Ports.valid (exclusions l) f ↔ l.Legal f := by
  simp only [Ports.valid,exclusions,Layout.Legal,mem_filter,mem_univ,true_implies,
    Prod.forall,and_imp]
  constructor
  · intro h u v h' he
    exact by_contra fun hne => h u v hne h' he
  · intro h u v hne hf he
    exact hne (h u v hf he)

omit [Fintype E] in
theorem sites_rule (x y : V) :
    l.forbidden x y ↔
      (t.lo (a.kind x) ≤ t.lo (a.kind y) + t.width (a.kind y) ∧
        t.lo (a.kind y) ≤ t.lo (a.kind x) + t.width (a.kind x)) ∨
      (t.lo (a.kind x) + t.width (a.kind x) + 1 = t.lo (a.kind y) ∧ t.mark (a.kind y) = true) ∨
      (t.lo (a.kind y) + t.width (a.kind y) + 1 = t.lo (a.kind x) ∧ t.mark (a.kind x) = true) := by
  have he : l.forbidden x y ↔ ∃ i, i ∈ l.sites x ∧ i ∈ l.sites y :=
    (doubled_intersection _ _ _ _ _ _).symm
  rw [he,a.sites,a.sites,doubled_intersection]

omit [Fintype E] in
theorem neighbours {x y : V} (h : l.forbidden x y) :
    ∃ i ∈ a.layers x, ∃ j ∈ a.layers y, (i-j).natAbs ≤ 1 := by
  simp only [layers,mem_Icc]
  rcases (a.sites_rule x y).mp h with ⟨hx,hy⟩ | ⟨he,_⟩ | ⟨he,_⟩
  · refine ⟨max (t.lo (a.kind x)) (t.lo (a.kind y)),by omega,
      max (t.lo (a.kind x)) (t.lo (a.kind y)),by omega,by omega⟩
  · exact ⟨t.lo (a.kind x) + t.width (a.kind x),by omega,t.lo (a.kind y),by omega,by omega⟩
  · exact ⟨t.lo (a.kind x),by omega,t.lo (a.kind y) + t.width (a.kind y),by omega,by omega⟩

def layout : Ports.Layout V where
  q := q
  F := exclusions l
  levels := a.layers
  tier := a.inc
  H := a.ht
  size := fun e => (a.sameList e).card
  heights := a.exposure_height
  child := fun e _ => mem_Icc.mpr (t.incoming _ _ _ (a.eligible e))
  parent := fun e he => (a.child_index e (mem_erase.mp he).1).2
  width := by
    intro v i hi j hj
    simp only [layers,mem_Icc,Int.card_Icc] at *
    omega
  conflict := by
    intro x y h
    rcases h with h | h
    · exact a.neighbours (mem_filter.mp h).2.2
    · obtain ⟨i,hi,j,hj,hd⟩ := a.neighbours (mem_filter.mp h).2.2
      exact ⟨j,hj,i,hi,by omega⟩
  forbidden := by
    intro x y hn i hi hj
    left
    refine mem_filter.mpr ⟨mem_univ _,hn,(a.sites_rule x y).mpr (.inl ?_)⟩
    simp only [layers,mem_Icc] at hi hj
    exact ⟨hi.1.trans hj.2,hj.1.trans hi.2⟩
  size1 := by
    intro e he
    have hm : e ∈ a.sameList e := mem_filter.mpr ⟨he,rfl,rfl⟩
    exact_mod_cast card_pos.mpr (show (a.sameList e).Nonempty from ⟨e,hm⟩)
  list := fun _ _ => le_rfl

omit [Fintype E] in
theorem widths_sum : ∑ v, Ports.widths a.layers v = a.mass := by
  apply sum_congr rfl
  intro v _
  rw [Ports.widths,layers,Int.card_Icc]
  omega

omit [Fintype E] in
theorem same_counts : Ports.countAt a.layers = a.count := by
  funext j
  simp only [Ports.countAt,Ports.layerAt,count,sum_boole]

theorem list_estimate (deg : V × ℤ → ℕ)
    (hg : ∀ i, (Positions.block (index l) i).card ≤ deg i) :
    ∏ i ∈ Ports.edges q, a.layout.size i ≤ Real.exp (Ports.edges q).card * majorant l deg := by
  obtain ⟨hp,hd⟩ := a.position_control deg hg
  rw [a.reindex,a.number]
  change (∏ e, ((a.sameList (a.vertex e)).card:ℝ)) ≤ _
  simp_rw [a.sameList_card]
  exact hp.trans (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le)

end AKSChecks.Messages.Realizes
end
