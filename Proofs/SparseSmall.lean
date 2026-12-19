import DrawEvents

/- The support of a small cut is acyclic on the conditioning event.
Removing an endpoint loses at most two directed arcs. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw
open Sampling Routes
variable {n : ℕ} {H : SimpleGraph (Fin n)} {A : Edges n}

theorem extend_straight (X : Finset (Fin n)) {r : Fin n} (hr : r ∈ X)
    (h : ∀ x ∈ X, ∀ y, ∃ z ∈ X, H.Adj x z ∧ z ≠ y) (k : ℕ) :
    ∃ w : List (Fin n), w.length = k ∧ trace H r w ∧ straight r w ∧ ∀ x ∈ w, x ∈ X := by
  induction k with
  | zero => exact ⟨[],rfl,trivial,trivial,by simp⟩
  | succ k ih =>
    obtain ⟨w,hl,ht,hs,hw⟩ := ih
    have hm : tip r w ∈ X := by
      cases w with
      | nil => exact hr
      | cons a w => exact hw a (List.mem_cons_self)
    obtain ⟨z,hz,ha,hn⟩ := h _ hm (tip r w.tail)
    refine ⟨z::w,by simp [hl],⟨ha.symm,ht⟩,⟨.inr hn,hs⟩,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hz
    · exact hw x hx

theorem thin_vertex (X : Finset (Fin n)) (hx : X.Nonempty)
    (h : ∀ y s, (cycles H y s).Nonempty → X.card < s) :
    ∃ x ∈ X, ∃ y, ∀ z ∈ X, H.Adj x z → z = y := by
  by_contra! hn
  obtain ⟨r,hr⟩ := hx
  obtain ⟨w,hl,ht,hs,hw⟩ := extend_straight X hr hn X.card
  have hu : ¬(w ++ [r]).Nodup := by
    intro hu
    have he : (w ++ [r]).toFinset ⊆ X := by
      intro x hm
      rcases List.mem_append.mp (List.mem_toFinset.mp hm) with h|h
      · exact hw x h
      · exact (List.mem_singleton.mp h).symm ▸ hr
    have hh := card_le_card he
    rw [List.toFinset_card_of_nodup hu,List.length_append,List.length_singleton,hl] at hh
    omega
  obtain ⟨a,b,c,he,_,_,hc,h₃,hp,hq⟩ := delete_cycle H r w ht hs hu
  have hcycle : c ∈ cycles H (tip r b) c.length :=
    mem_filter.mpr ⟨(mem_runs _ _).mpr ⟨⟨rfl,hp⟩,hq⟩,hc,h₃⟩
  have hh := h _ _ ⟨c,hcycle⟩
  rw [he,List.length_append,List.length_append] at hl
  omega

theorem sparse_arcs (ha : ∀ e ∈ A, H.Adj e.1 e.2)
    (X : Finset (Fin n)) (h : ∀ y s, (cycles H y s).Nonempty → X.card < s) :
    (block A X X).card ≤ 2*X.card := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with he|hx
    · simp [he,block]
    obtain ⟨x,hx,y,hy⟩ := thin_vertex X hx h
    have hs : block A X X ⊆ block A (X.erase x) (X.erase x) ∪ {(x,y),(y,x)} := by
      rintro ⟨u,v⟩ hin
      obtain ⟨he,hu,hv⟩ := mem_filter.mp hin
      change u ∈ X at hu
      change v ∈ X at hv
      have he' : H.Adj u v := ha _ he
      by_cases h₁ : u = x
      · subst u
        exact mem_union_right _ (by simp [hy v hv he'])
      by_cases h₂ : v = x
      · subst v
        exact mem_union_right _ (by simp [hy u hu he'.symm])
      exact mem_union_left _ (mem_filter.mpr ⟨he,mem_erase.mpr ⟨h₁,hu⟩,mem_erase.mpr ⟨h₂,hv⟩⟩)
    have hlt := card_lt_card (erase_ssubset hx)
    have hi := ih _ (erase_ssubset hx) (fun y s he => hlt.trans (h y s he))
    have hcard : ({(x,y),(y,x)} : Edges n).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    apply (card_le_card hs).trans
    apply (card_union_le _ _).trans
    omega

theorem sparse_small (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] {D : ℝ}
    (hd : 1 ≤ D) (w : Ω n) (hw : good F D w) (red : Bool) (X Y : Finset (Fin n))
    (hs : (240*D)^(X ∪ Y).card ≤ (n:ℝ)) :
    ((block (arcs F red w) X Y).card:ℝ) ≤ 2*((X.card:ℝ)+Y.card) := by
  have hg (v : Fin n) (s : ℕ) (ht : (cycles (unionGraph F w) v s).Nonempty) :
      (X ∪ Y).card < s := by
    by_contra! h
    exact (not_le_of_gt (good_cycles F hw v s ht))
      ((pow_le_pow_right₀ (by linarith : 1 ≤ 240*D) h).trans hs)
  have ha (e) (he : e ∈ arcs F red w) : (unionGraph F w).Adj e.1 e.2 := by
    obtain ⟨hxy,he⟩ := (mem_filter.mp he).2
    exact ⟨hxy,fun h => code_ne_zero _ _ (he.symm.trans h)⟩
  have hsub : block (arcs F red w) X Y ⊆ block (arcs F red w) (X ∪ Y) (X ∪ Y) := by
    intro e he
    obtain ⟨ha,hx,hy⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨ha,mem_union_left _ hx,mem_union_right _ hy⟩
  have hh := (card_le_card hsub).trans ((sparse_arcs ha _ hg).trans
    (Nat.mul_le_mul_left _ (card_union_le X Y)))
  exact_mod_cast hh

end AKSChecks.Arcs.Draw
end
