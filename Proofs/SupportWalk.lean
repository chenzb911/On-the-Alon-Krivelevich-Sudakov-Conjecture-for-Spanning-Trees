import SupportDefs

/- Inserting an excursion of length two extends a tour by one vertex. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Support
open Routes
variable {n : ℕ} (G : SimpleGraph (Fin n))

def visit (v : Fin n) (w : List (Fin n)) := (w ++ [v]).toFinset

theorem tour {S : Finset (Fin n)} (hc : Joined G S) {v : Fin n} (hv : v ∈ S) :
    ∃ w ∈ paths G v (2*(S.card-1)), visit v w = S := by
  suffices ∀ k : ℕ, k ≤ S.card - 1 → ∃ w ∈ paths G v (2*k),
      visit v w ⊆ S ∧ (visit v w).card = k+1 by
    obtain ⟨w,hw,hs,hm⟩ := this _ le_rfl
    have := card_pos.mpr (show S.Nonempty from ⟨v,hv⟩)
    exact ⟨w,hw,eq_of_subset_of_card_le hs (by omega)⟩
  intro k
  induction k with
  | zero => intro _; exact ⟨[],by simp [mem_paths,trace],by simp [visit,hv],by simp [visit]⟩
  | succ k ih =>
    intro hk
    obtain ⟨w,hw,hs,hm⟩ := ih (by omega)
    obtain ⟨hl,ht⟩ := (mem_paths G v).mp hw
    obtain ⟨x,hx,y,hy,he⟩ := hc _ hs (card_pos.mp (by omega)) (fun h => by rw [h] at hm; omega)
    obtain ⟨hyS,hn⟩ := mem_sdiff.mp hy
    obtain ⟨a,b,hb,hx',_⟩ := split_hit v w x (List.mem_toFinset.mp hx)
    subst w
    obtain ⟨ha,hb⟩ := (trace_join G v a b).mp ht
    have ht' : trace G v (a++x::y::b) := by
      apply (trace_join G v _ _).mpr
      rw [tip,← hx']
      rw [← hx'] at he
      exact ⟨ha,he,he.symm,hb⟩
    have heq : visit v (a++x::y::b) = insert y (visit v (a++b)) := by
      ext z
      simp [visit] at hx ⊢
      aesop
    refine ⟨a++x::y::b,(mem_paths G v).mpr ⟨?_,ht'⟩,?_,?_⟩
    · simp only [List.length_append,List.length_cons] at hl ⊢
      omega
    · rw [heq]; exact insert_subset hyS hs
    · rw [heq,card_insert_of_not_mem hn,hm]

variable [DecidableRel G.Adj] {q : ℝ}

theorem walk_count (hq : 1 ≤ q) (hd : ∀ v, (G.degree v:ℝ) ≤ 2*q) (v : Fin n) (k : ℕ) :
    ((paths G v k).card:ℝ) ≤ (2*q)^k := by
  induction k with
  | zero =>
    have he : paths G v 0 = {[]} := by ext w; cases w <;> simp [mem_paths,trace]
    simp [he]
  | succ k ih =>
    let T (w : List (Fin n)) := (G.neighborFinset (tip v w)).image (fun x => x::w)
    have hs : paths G v (k+1) ⊆ (paths G v k).biUnion T := by
      intro w hw
      obtain ⟨hl,ht⟩ := (mem_paths G v).mp hw
      cases w with
      | nil => simp at hl
      | cons x w =>
        exact mem_biUnion.mpr ⟨w,(mem_paths G v).mpr ⟨Nat.succ.inj hl,ht.2⟩,
          mem_image.mpr ⟨x,(G.mem_neighborFinset _ _).mpr ht.1.symm,rfl⟩⟩
    apply (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans
    rw [Nat.cast_sum,pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 2*q))
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro w _
    apply (Nat.cast_le.mpr (card_image_le (s := G.neighborFinset (tip v w)))).trans
    rw [G.card_neighborFinset_eq_degree]
    exact hd _

theorem count (hq : 1 ≤ q) (hd : ∀ v, (G.degree v:ℝ) ≤ 2*q) (v : Fin n) (m : ℕ) :
    ((sets G v m).card:ℝ) ≤ (2*q)^(2*m) := by
  have hs : sets G v m ⊆ (paths G v (2*(m-1))).image (visit v) := by
    intro S hS
    obtain ⟨hm,hv,hc⟩ := mem_filter.mp hS
    rw [← (mem_powersetCard.mp hm).2]
    exact mem_image.mpr (tour G hc hv)
  apply (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans
  exact (walk_count G hq hd _ _).trans (pow_le_pow_right₀ (by linarith) (by omega))

end AKSChecks.Arcs.Support
end
