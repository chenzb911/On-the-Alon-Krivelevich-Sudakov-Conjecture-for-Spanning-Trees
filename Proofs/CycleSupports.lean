import Routes

/- A rooted cycle uses one independent coordinate for each underlying
undirected edge. Changing its starting vertex preserves that set. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Rings
open Routes
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r x y : Fin n} {s : ℕ}
  {w : List (Fin n)}

abbrev Edges (n : ℕ) := Finset (Sym2 (Fin n))

def edgeSet (r : Fin n) : List (Fin n) → Edges n
  | [] => ∅
  | x::v => insert s(x,tip r v) (edgeSet r v)

theorem departures (h : s(x,y) ∈ edgeSet r w) : x ∈ w ∨ y ∈ w := by
  induction w with
  | nil => simp [edgeSet] at h
  | cons i v ih =>
    rcases mem_insert.mp h with h|h
    · rcases Sym2.eq_iff.mp h with h|h
      · exact .inl (List.mem_cons.mpr (.inl h.1))
      · exact .inr (List.mem_cons.mpr (.inl h.2))
    · exact (ih h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

theorem fresh (r x : Fin n) (w : List (Fin n)) (h : (x::w).Nodup)
    (hs : x ≠ r ∨ 2 ≤ w.length) : s(x,tip r w) ∉ edgeSet r w := by
  cases w with
  | nil => simp [edgeSet]
  | cons y v =>
    obtain ⟨hx,hy⟩ := List.nodup_cons.mp h
    obtain ⟨hxy,hxv⟩ := not_or.mp (mt List.mem_cons.mpr hx)
    intro he
    rcases mem_insert.mp he with he|he
    · have eq := ((Sym2.eq_iff.mp he).resolve_left (fun h => hxy h.1)).1
      cases v with
      | nil => exact (hs.resolve_right (by simp)) eq
      | cons z vs => exact hxv (List.mem_cons.mpr (.inl eq))
    · exact (departures he).elim hxv (List.nodup_cons.mp hy).1

theorem edgeSet_length (r : Fin n) (w : List (Fin n)) (h : w.Nodup)
    (hs : r ∉ w ∨ (tip r w = r ∧ 3 ≤ w.length)) : (edgeSet r w).card = w.length := by
  induction w with
  | nil => simp [edgeSet]
  | cons x w ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp h
    have hr : r ∉ w := by
      rcases hs with hs|⟨hs,_⟩
      · exact fun hw => hs (List.mem_cons_of_mem _ hw)
      · exact fun hw => hx ((show x = r from hs).symm ▸ hw)
    have hl : x ≠ r ∨ 2 ≤ w.length := by
      rcases hs with hs|⟨_,hs⟩
      · exact .inl (fun he => hs (List.mem_cons.mpr (.inl he.symm)))
      · exact .inr (by simp at hs; omega)
    rw [edgeSet,card_insert_of_not_mem (fresh r x w h hl),ih hn (.inl hr),List.length_cons]

theorem edgeSet_size (hw : w ∈ cycles G r s) : (edgeSet r w).card = s := by
  obtain ⟨hr,hn,h3⟩ := mem_filter.mp hw
  obtain ⟨⟨hl,_⟩,ht⟩ := (mem_runs G r).mp hr
  exact (edgeSet_length r w hn (.inr ⟨ht,hl.symm ▸ h3⟩)).trans hl

theorem trace_iff [DecidableRel G.Adj] (v : List (Fin n)) :
    trace G r v ↔ edgeSet r v ⊆ G.edgeFinset := by
  induction v with
  | nil => simp [trace,edgeSet]
  | cons x v ih => rw [trace,edgeSet,insert_subset_iff,ih,SimpleGraph.mem_edgeFinset,G.mem_edgeSet]

theorem edgeSet_sub [DecidableRel G.Adj] (hw : w ∈ cycles G r s) : edgeSet r w ⊆ G.edgeFinset :=
  (trace_iff w).mp ((mem_runs G r).mp (mem_filter.mp hw).1).1.2

theorem edgeSet_join (r : Fin n) (v w : List (Fin n)) :
    edgeSet r (v ++ w) = edgeSet (tip r w) v ∪ edgeSet r w := by
  induction v with
  | nil => simp [edgeSet]
  | cons x v ih => simp [edgeSet,tip_join,ih]

theorem root_again (hw : w ∈ cycles G r s) (hx : x ∈ w) :
    ∃ v ∈ cycles G x s, edgeSet x v = edgeSet r w := by
  obtain ⟨v,t,rfl⟩ := List.mem_iff_append.mp hx
  obtain ⟨hr,hn,h3⟩ := mem_filter.mp hw
  obtain ⟨⟨hl,ht⟩,he⟩ := (mem_runs G r).mp hr
  rw [tip_join] at he
  change tip x v = r at he
  obtain ⟨hv,ht⟩ := (trace_join G r _ _).mp ht
  refine ⟨(x::t) ++ v,mem_filter.mpr ⟨(mem_runs G x).mpr
    ⟨⟨?_,?_⟩,rfl⟩,List.nodup_append_comm.mp hn,h3⟩,?_⟩
  · rw [List.length_append,Nat.add_comm,← List.length_append,hl]
  · rw [trace_join,he]
    exact ⟨ht,hv⟩
  · rw [edgeSet_join,edgeSet_join,he,union_comm]
    rfl

theorem endpoints (h : trace G r w) {e : Sym2 (Fin n)} (he : e ∈ edgeSet r w)
    (hx : x ∈ e) : x ∈ w ∨ x = r := by
  induction w with
  | nil => simp [edgeSet] at he
  | cons y v ih =>
    rcases mem_insert.mp he with h₁|h₁
    · rw [h₁,Sym2.mem_iff] at hx
      rcases hx with rfl|h₂
      · exact .inl (List.mem_cons_self)
      · cases v with
        | nil => exact .inr h₂
        | cons z v => exact .inl (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl h₂)))
    · exact (ih h.2 h₁).imp_left (List.mem_cons_of_mem _)

theorem touched (hw : w ∈ cycles G r s) {e : Sym2 (Fin n)} (he : e ∈ edgeSet r w)
    (hx : x ∈ e) : x ∈ w := by
  obtain ⟨hr,_,h3⟩ := mem_filter.mp hw
  obtain ⟨⟨hl,ht⟩,he'⟩ := (mem_runs G r).mp hr
  rcases endpoints ht he hx with h|rfl
  · exact h
  · cases w with
    | nil => simp at hl; omega
    | cons y v => exact List.mem_cons.mpr (.inl he'.symm)

theorem ends_mem (hw : w ∈ cycles G r s) {x y : Fin n} (he : s(x,y) ∈ edgeSet r w) :
    x ∈ w ∧ y ∈ w :=
  ⟨touched hw he (Sym2.mem_iff.mpr (.inl rfl)),touched hw he (Sym2.mem_iff.mpr (.inr rfl))⟩

end AKSChecks.Arcs.Rings
end
