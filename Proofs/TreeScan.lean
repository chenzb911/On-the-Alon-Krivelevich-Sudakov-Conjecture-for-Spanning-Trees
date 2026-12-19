import ForestSize

/- Explore all edges incident to the next vertex. The common data
within a class are the processed set P, the revealed edges B, and
the current vertex x. No order on the children is assumed. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest
open Trees
variable {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
  {A B U : Edges n} {P : Finset (Fin n)} {x y : Fin n} {l h : ℕ}

theorem local_degree (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (x : Fin n) :
    (incident (edges T) x).card ≤ T.degree x := by
  rw [← T.card_incidenceFinset_eq_degree]
  apply card_le_card_of_injOn (fun e => s(e.1,e.2))
  · intro e he
    obtain ⟨ha,hx⟩ := mem_filter.mp he
    rw [T.mem_incidenceFinset]
    exact ⟨T.mem_edgeSet.mpr (edges_adj T ha),Sym2.mem_iff.mpr (hx.imp Eq.symm Eq.symm)⟩
  · have left (e : Fin n × Fin n) (he : e ∈ incident (edges T) x) : s(e.1,e.2).out = e := by
      obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_filter.mp he).1
      rw [representative]
    intro e he f hf eq
    exact (left e he).symm.trans ((congrArg Quot.out eq).trans (left f hf))

def nextEdges (B : Edges n) (x : Fin n) (A : Edges n) := incident A x \ B

def remaining (P : Finset (Fin n)) (A : Edges n) : ℝ :=
  ∏ v ∈ vertices A \ P, ((incident A v).card.factorial:ℝ)

structure Scan (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (P : Finset (Fin n))
    (B : Edges n) (x : Fin n) (l h : ℕ) (A : Edges n) : Prop where
  sub : A ⊆ edges T
  conn : full A
  visited : P ⊆ vertices A
  current : x ∈ vertices A \ P
  revealed : rim A P = B
  size : (vertices A \ P).card = l+1
  budget : (A \ B).card = h
  internal : (inside A (insert x P)).card = P.card
  old : (incident B x).card ≤ 1

namespace Scan
variable (a : Scan T P B x l h A)
include a

theorem known : B ⊆ A := a.revealed ▸ filter_subset _ _

theorem advance : rim A (insert x P) = B ∪ nextEdges B x A := by
  rw [← a.revealed]
  ext e
  simp only [rim,nextEdges,incident,mem_filter,mem_insert,mem_union,mem_sdiff]
  tauto

theorem possible : nextEdges B x A ⊆ incident (edges T) x := by
  intro e he
  obtain ⟨ha,hx⟩ := mem_filter.mp (mem_sdiff.mp he).1
  exact mem_filter.mpr ⟨a.sub ha,hx⟩

theorem budget_step : (A \ (B ∪ nextEdges B x A)).card + (nextEdges B x A).card = h := by
  have hs : nextEdges B x A ⊆ A \ B := by
    intro e he
    exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp he).1).1,(mem_sdiff.mp he).2⟩
  rw [← a.budget,← card_sdiff_add_card_eq_card hs,sdiff_sdiff_left]
  rfl

theorem incident_bound : (incident A x).card ≤ (nextEdges B x A).card + 1 := by
  have hs : incident A x ⊆ nextEdges B x A ∪ incident B x := by
    intro e he
    by_cases hb : e ∈ B
    · exact mem_union_right _ (mem_filter.mpr ⟨hb,(mem_filter.mp he).2⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨he,hb⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left a.old _))

theorem split : remaining P A =
    ((incident A x).card.factorial : ℝ) * remaining (insert x P) A := by
  have he : vertices A \ insert x P = (vertices A \ P).erase x := by
    ext i
    simp only [mem_sdiff,mem_insert,mem_erase]
    tauto
  rw [remaining,remaining,he,mul_prod_erase _ (fun v => ((incident A v).card.factorial : ℝ)) a.current]

theorem pending : (vertices A \ insert x P).card = l := by
  have h := (mem_sdiff.mp a.current)
  have hx := card_sdiff_add_card_eq_card (insert_subset h.1 a.visited)
  rw [card_insert_of_not_mem h.2] at hx
  have := card_sdiff_add_card_eq_card a.visited
  have := a.size
  omega

theorem another (hl : 0 < l) : ∃ y, Crosses (B ∪ nextEdges B x A) (insert x P) y := by
  obtain ⟨y,hy⟩ := card_pos.mp (hl.trans_eq a.pending.symm)
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  obtain ⟨z,hz⟩ := crossing (a.conn.2 x (mem_sdiff.mp a.current).1 y hy) (mem_insert_self x P) hn
  refine ⟨z,hz.1,?_⟩
  rw [← a.advance]
  simpa [rim,filter_filter] using hz.2

theorem step (tree : T.IsTree) (hl : 0 < l) (hy : Crosses (B ∪ nextEdges B x A) (insert x P) y) :
    Scan T (insert x P) (B ∪ nextEdges B x A) y (l-1) (h-(nextEdges B x A).card) A := by
  have hx := mem_sdiff.mp a.current
  have hr : Crosses A (insert x P) y := by
    rw [← a.advance] at hy
    exact ⟨hy.1,by simpa [rim,filter_filter] using hy.2⟩
  have hi := increment A hr.1
  have hs := sparse tree a.sub (insert_nonempty y (insert x P))
  rw [card_insert_of_not_mem hr.1,card_insert_of_not_mem hx.2] at hs
  have hp := card_pos.mpr hr.2
  rw [a.internal] at hi
  refine ⟨a.sub,a.conn,insert_subset hx.1 a.visited,mem_sdiff.mpr ⟨cross_vertex hr,hr.1⟩,
    a.advance,by rw [a.pending]; omega,?_,?_,?_⟩
  · have := a.budget_step
    omega
  · rw [card_insert_of_not_mem hx.2]
    omega
  · rw [← a.advance]
    omega

theorem last (hl : l = 0) : A = B := by
  apply Subset.antisymm _ a.known
  intro e he
  rw [← a.revealed]
  refine mem_filter.mpr ⟨he,?_⟩
  by_contra! hh
  have hv := edge_support _ _ he
  have hle := card_le_one.mp (show (vertices A \ P).card ≤ 1 by rw [a.size,hl])
  exact (edges_adj T (a.sub he)).ne (hle _ (mem_sdiff.mpr ⟨hv.1,hh.1⟩) _ (mem_sdiff.mpr ⟨hv.2,hh.2⟩))

theorem final_weight (hl : l = 0) : remaining P A ≤ 1 := by
  have hv : vertices A \ P = {x} := by
    apply eq_of_subset_of_card_le _ (by rw [card_singleton,a.size,hl])
    exact fun y hy => mem_singleton.mpr (card_le_one.mp (by rw [a.size,hl]) y hy x a.current)
  rw [remaining,hv,prod_singleton,a.last hl]
  exact_mod_cast (show (incident B x).card.factorial ≤ 1 from Nat.factorial_le a.old)

end Scan
end AKSChecks.Sampling.Forest
end
