import DrawMoments

/- Rewriting directed degrees as sums of independent single-symbol tests. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw
open Sampling Paired.Seeds ProductLaw
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def star (v : Fin n) := (G.neighborFinset v).image fun y => s(v,y)

def other (v : Fin n) : Sym2 (Fin n) → Fin n :=
  letI : Nonempty (Fin n) := ⟨v⟩
  Function.invFun (fun y => s(v,y))

theorem star_inj (v : Fin n) : Function.Injective (fun y => s(v,y)) := by
  intro x y h
  rcases Sym2.eq_iff.mp h with h|h
  · exact h.2
  · exact h.2.trans h.1

theorem other_eq (v y : Fin n) : other v s(v,y) = y := by
  letI : Nonempty (Fin n) := ⟨v⟩
  exact Function.leftInverse_invFun (star_inj v) y

theorem card_star (v : Fin n) : (star G v).card = G.degree v := by
  rw [star,card_image_of_injective _ (star_inj v),G.card_neighborFinset_eq_degree]

def choice (v : Fin n) (red out : Bool) : Choice n :=
  fun e => code red (if out then decide (v < other v e) else decide (other v e < v))

def deg (w : Ω n) (v : Fin n) (red out : Bool) :=
  hits (star G v) (choice v red out) w

theorem deg_reads (v : Fin n) (red out : Bool) :
    Reads (star G v) (fun w => deg G w v red out) := by
  intro u w h
  change hits _ _ _ = hits _ _ _
  unfold hits
  rw [filter_congr (s := star G v) (q := fun i => w i = choice v red out i)
    (p := fun i => u i = choice v red out i) (by intro i hi; simp only [h i hi])]

theorem deg_sum (w : Ω n) (v : Fin n) (red out : Bool) :
    deg G w v red out = ∑ y, if out then mat (arcs G red w) v y else mat (arcs G red w) y v := by
  unfold deg hits
  rw [← sum_boole]
  unfold star
  rw [sum_image (star_inj v).injOn]
  have ht : G.neighborFinset v = univ.filter (fun y => G.Adj v y) := by ext; simp
  rw [ht,sum_filter]
  apply sum_congr rfl
  intro y _
  have he : s(y,v) = s(v,y) := Sym2.eq_swap
  cases out <;> by_cases h : G.Adj v y <;>
    simp [choice,other_eq,arcs,mat,he,G.adj_comm y v,h]

theorem deg_row (w : Ω n) (v : Fin n) (red : Bool) :
    deg G w v red true = ((row (arcs G red w) v).card:ℝ) := by
  simpa [entry_row] using deg_sum G w v red true

theorem deg_col (w : Ω n) (v : Fin n) (red : Bool) :
    deg G w v red false = ((col (arcs G red w) v).card:ℝ) := by
  simpa [entry_col] using deg_sum G w v red false

theorem deg_tail {p D : ℝ} (hp : 0 ≤ p) (hu : 4*p ≤ 1)
    (v : Fin n) (red out : Bool)
    (hm : 31*D/32 ≤ (G.degree v:ℝ)*p) (hM : (G.degree v:ℝ)*p ≤ 33*D/32) :
    prob p (fun w => ¬(7*D/8 ≤ deg G w v red out ∧ deg G w v red out ≤ 9*D/8)) ≤
      2 * Real.exp (-D/1000) :=
  tail_degrees hp hu (star G v) (choice v red out) (fun _ _ => code_ne_zero _ _)
    (by rw [card_star]; exact hm) (by rw [card_star]; exact hM)

theorem arcs_oriented (w : Ω n) : Oriented (arcs G true w ∪ arcs G false w) := by
  intro x y h g
  have hh (a b : Fin n) (ha : (a,b) ∈ arcs G true w ∪ arcs G false w) :
      G.Adj a b ∧ ∃ c, w s(a,b) = code c (decide (a < b)) := by
    rcases mem_union.mp ha with ha|ha
    · exact ⟨(mem_filter.mp ha).2.1,true,(mem_filter.mp ha).2.2⟩
    · exact ⟨(mem_filter.mp ha).2.1,false,(mem_filter.mp ha).2.2⟩
  obtain ⟨hxy,c,hc⟩ := hh x y h
  obtain ⟨_,d,hd⟩ := hh y x g
  rw [Sym2.eq_swap] at hd
  have he := hc.symm.trans hd
  rcases lt_or_gt_of_ne hxy.ne with ht|ht <;>
    cases c <;> cases d <;> simp [code,ht,not_lt.mpr ht.le] at he

theorem arcs_sub (w : Ω n) :
    graph (arcs G true w ∪ arcs G false w) (arcs_oriented G w) ≤ unionGraph G w := by
  have inner (x y : Fin n) {c : Bool} (h : (x,y) ∈ arcs G c w) : (unionGraph G w).Adj x y := by
    obtain ⟨hxy,he⟩ := (mem_filter.mp h).2
    exact ⟨hxy,fun h => code_ne_zero _ _ (he.symm.trans h)⟩
  intro x y h
  rcases h with h|h
  · exact (mem_union.mp h).elim (inner x y) (inner x y)
  · exact ((mem_union.mp h).elim (inner y x) (inner y x)).symm

end AKSChecks.Arcs.Draw
end
