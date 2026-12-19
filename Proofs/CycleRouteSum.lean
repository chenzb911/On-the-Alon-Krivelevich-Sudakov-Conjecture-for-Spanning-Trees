import CycleDegrees

/- Count simple cycles with a factor 8p on each fresh edge. The enlarged
sum over all walks is the corresponding diagonal kernel entry. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Rings
open Routes Paired Paired.Fork
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
  {q D : ℝ}

def step (q D : ℝ) (Q : Edges n) (i j : Fin n) := 8 * D * basis G q i j + hit Q i j

theorem step_pos (h : Prepared G q D) (Q : Edges n) (i j : Fin n) :
    0 ≤ step G q D Q i j := add_nonneg
  (mul_nonneg (mul_nonneg (by norm_num) h.dpos.le) (basis_nonneg G h.qpos _ _)) (hit_pos _ _ _)

def cost (K : Fin n → Fin n → ℝ) (r : Fin n) : List (Fin n) → ℝ
  | [] => 1
  | x::v => K x (tip r v) * cost K r v

theorem cost_nonneg {K : Fin n → Fin n → ℝ} (hp : ∀ i j, 0 ≤ K i j)
    (r : Fin n) (v : List (Fin n)) : 0 ≤ cost K r v := by
  induction v with
  | nil => simp [cost]
  | cons _ _ ih => exact mul_nonneg (hp _ _) ih

omit [DecidableRel G.Adj] in
theorem cost_iter {K : Fin n → Fin n → ℝ} (hp : ∀ i j, 0 ≤ K i j)
    (r : Fin n) (s : ℕ) (x : Fin n) :
    ∑ w ∈ runs G r s x, cost K r w ≤ iter K (point r) s x := by
  induction s generalizing x with
  | zero =>
    have he : runs G r 0 x = if x = r then {[]} else ∅ := by
      ext w
      cases w <;> by_cases hx : x = r <;> simp [mem_runs,hx,tip,trace,Ne.symm]
    rw [he]
    split <;> simp_all [iter,point,cost]
  | succ s ih =>
    have hs : runs G r (s+1) x ⊆ (paths G r s).image (List.cons x) := by
      intro w hw
      obtain ⟨⟨hl,ht⟩,he⟩ := (mem_runs G r).mp hw
      cases w with
      | nil => simp at hl
      | cons y v =>
        change y = x at he
        exact mem_image.mpr ⟨v,(mem_paths G r).mpr ⟨Nat.succ.inj hl,ht.2⟩,by rw [he]⟩
    apply (sum_le_sum_of_subset_of_nonneg hs (fun w _ _ => cost_nonneg hp r w)).trans
    rw [sum_image (fun _ _ _ _ h => (List.cons.inj h).2),iter,op]
    apply (sum_fiberwise (paths G r s) (tip r) (fun w => cost K r (x::w))).symm.le.trans
    apply sum_le_sum
    intro y _
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih y) (hp x y))
    rw [mul_sum]
    apply sum_le_sum
    intro w hw
    rw [cost,(mem_filter.mp hw).2]

theorem cost_simple (h : Prepared G q D) (Q : Edges n)
    (r : Fin n) (w : List (Fin n)) (ht : trace G r w) (hn : w.Nodup)
    (hs : r ∉ w ∨ (tip r w = r ∧ 3 ≤ w.length)) :
    (8*(D/q))^(edgeSet r w \ Q).card ≤ cost (step G q D Q) r w := by
  induction w with
  | nil => simp [edgeSet,cost]
  | cons x w ih =>
    obtain ⟨hx,hw⟩ := List.nodup_cons.mp hn
    have hr : r ∉ w := by
      rcases hs with hs|⟨hs,_⟩
      · exact fun h' => hs (List.mem_cons_of_mem _ h')
      · exact fun h' => hx ((show x = r from hs).symm ▸ h')
    have hl : x ≠ r ∨ 2 ≤ w.length := by
      rcases hs with hs|⟨_,hs⟩
      · exact .inl (fun he => hs (List.mem_cons.mpr (.inl he.symm)))
      · exact .inr (by simp at hs; omega)
    specialize ih ht.2 hw (.inl hr)
    have hd := h.dpos
    have hq := h.qpos
    rw [cost,edgeSet,step,basis,SimpleGraph.adjMatrix_apply,if_pos ht.1,hit]
    by_cases he : s(x,tip r w) ∈ Q
    · rw [if_pos he,show insert s(x,tip r w) (edgeSet r w) \ Q = edgeSet r w \ Q by
        ext e
        by_cases h' : e = s(x,tip r w) <;> simp [h',he]]
      exact ih.trans (le_mul_of_one_le_left (cost_nonneg (step_pos G h Q) r w)
        (le_add_of_nonneg_left (by positivity)))
    · rw [if_neg he,add_zero,show insert s(x,tip r w) (edgeSet r w) \ Q =
        insert s(x,tip r w) (edgeSet r w \ Q) by
          ext e
          by_cases h' : e = s(x,tip r w) <;> simp [h',he],
        card_insert_of_not_mem (fun he' => fresh r x w hn hl (mem_sdiff.mp he').1),
        pow_succ',show 8 * D * (1/q) = 8 * (D/q) by ring]
      exact mul_le_mul_of_nonneg_left ih (by positivity)

theorem fresh_cycle_sum (h : Prepared G q D) (Q : Edges n) (r : Fin n) (s : ℕ) :
    ∑ w ∈ cycles G r s, (8*(D/q))^(edgeSet r w \ Q).card ≤
      iter (step G q D Q) (point r) s r := by
  apply le_trans _ (cost_iter G (step_pos G h Q) r s r)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show cycles G r s ⊆ runs G r s r
    from filter_subset _ _) (fun w _ _ => cost_nonneg (step_pos G h Q) r w))
  apply sum_le_sum
  intro w hw
  obtain ⟨hr,hn,h3⟩ := mem_filter.mp hw
  obtain ⟨⟨hl,ht⟩,he⟩ := (mem_runs G r).mp hr
  exact cost_simple G h Q r w ht hn (.inr ⟨he,hl.symm ▸ h3⟩)

end AKSChecks.Arcs.Rings
end
