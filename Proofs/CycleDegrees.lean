import CycleShort

/- The adjacency indicator of the union of l cycle supports has row sums
at most 2l. The endpoint correction cancels for each closed route. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Rings
open Routes
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n} {s : ℕ}
  {w : List (Fin n)}

def hit (Q : Edges n) (i j : Fin n) : ℝ := if s(i,j) ∈ Q then 1 else 0
def tick (i j : Fin n) : ℝ := if i = j then 1 else 0

theorem hit_pos (Q : Edges n) (i j : Fin n) : 0 ≤ hit Q i j := by
  unfold hit
  split <;> norm_num

theorem hit_symm (Q : Edges n) (i j : Fin n) : hit Q i j = hit Q j i := by
  unfold hit
  rw [Sym2.eq_swap]

theorem hit_union (Q R : Edges n) (i : Fin n) :
    ∑ j, hit (Q ∪ R) i j ≤ ∑ j, hit Q i j + ∑ j, hit R i j := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases h : s(i,j) ∈ Q <;> by_cases h' : s(i,j) ∈ R <;> norm_num [hit,h,h']

theorem hit_single (x y i : Fin n) :
    ∑ j, hit {s(x,y)} i j ≤ tick i x + tick i y := by
  calc
    _ ≤ ∑ j, (tick i x * tick j y + tick i y * tick j x) := by
      apply sum_le_sum
      intro j _
      unfold hit
      split
      next he =>
        rcases Sym2.eq_iff.mp (mem_singleton.mp he) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
          by_cases h : i = j <;> norm_num [tick,h,Ne.symm]
      next =>
        unfold tick
        split_ifs <;> norm_num
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      simp [tick]

theorem hit_path (i r : Fin n) (w : List (Fin n)) (hw : w.Nodup) :
    ∑ j, hit (edgeSet r w) i j ≤ 2 * (∑ x ∈ w.toFinset, tick i x) + tick i r - tick i (tip r w) := by
  induction w with
  | nil => simp [edgeSet,hit,tip]
  | cons x v ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hw
    rw [edgeSet,show insert s(x,tip r v) (edgeSet r v) = {s(x,tip r v)} ∪ edgeSet r v by ext; simp,List.toFinset_cons,
      sum_insert (by simpa only [List.mem_toFinset] using hx),tip]
    apply (hit_union _ _ _).trans
    linarith [hit_single x (tip r v) i,ih hn]

theorem hit_cycle (hw : w ∈ cycles G r s) (i : Fin n) :
    ∑ j, hit (edgeSet r w) i j ≤ 2 := by
  obtain ⟨hr,hn,_⟩ := mem_filter.mp hw
  have he := ((mem_runs G r).mp hr).2
  apply (hit_path i r w hn).trans
  rw [he,add_sub_cancel_right]
  unfold tick
  rw [sum_ite_eq]
  split <;> norm_num

end AKSChecks.Arcs.Rings
end
