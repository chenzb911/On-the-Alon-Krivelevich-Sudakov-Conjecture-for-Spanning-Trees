import DrawDegrees
import CycleShort

/- Short cycles are indexed by edge sets, with no choice of a starting
point or orientation. We can therefore charge them at any incident vertex. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw
open Sampling Paired.Seeds ProductLaw Routes Rings
variable {n : ℕ} {q D p : ℝ}

theorem charge_union {I : Type*} [DecidableEq I] (S T : Finset I) (f : I → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ S ∪ T, f i ≤ ∑ i ∈ S, f i + ∑ i ∈ T, f i := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => hf i)

theorem charge_cover {I J : Type*} [DecidableEq I] (S : Finset J) (T : J → Finset I)
    (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ S.biUnion T, f i ≤ ∑ j ∈ S, ∑ i ∈ T j, f i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [biUnion_insert,sum_insert hj]
    exact (charge_union _ _ _ hf).trans (add_le_add_left ih _)

def short (n : ℕ) (D : ℝ) := (range (n+1)).filter fun s => 3 ≤ s ∧ (240*D)^s ≤ n

theorem tail_sum (n : ℕ) (D : ℝ) {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    ∑ s ∈ short n D, x^s ≤ x^3/(1-x) := by
  have hs : short n D ⊆ Ico 3 (n+3) := by
    intro s hs
    obtain ⟨hm,h₃,_⟩ := mem_filter.mp hs
    exact mem_Ico.mpr ⟨h₃,lt_of_lt_of_le (mem_range.mp hm) (by omega)⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun s _ _ => pow_nonneg hx s)).trans
  rw [sum_Ico_eq_sub _ (show 3 ≤ n+3 by omega),le_div_iff₀ (by linarith),sub_mul,
    geom_sum_mul_neg,geom_sum_mul_neg]
  linarith [pow_nonneg hx (n+3)]

theorem short_weight (n : ℕ) (D : ℝ) :
    ∑ s ∈ short n D, ((1/10:ℝ)^s + (8/50:ℝ)^s) ≤ 7/1000 := by
  rw [sum_add_distrib]
  exact (add_le_add (tail_sum n D (x := 1/10) (by norm_num) (by norm_num))
    (tail_sum n D (x := 8/50) (by norm_num) (by norm_num))).trans (by norm_num)

variable (G : SimpleGraph (Fin n))

def shortAt (D : ℝ) (v : Fin n) :=
  (short n D).biUnion fun s => (cycles G v s).image (edgeSet v)

theorem shortAt_iff {v : Fin n} {S : Finset (Sym2 (Fin n))} :
    S ∈ shortAt G D v ↔ ∃ s ∈ short n D, ∃ w ∈ cycles G v s, edgeSet v w = S := by
  simp only [shortAt,mem_biUnion,mem_image]

theorem shortAt_bound [DecidableRel G.Adj] (a : Prepared G q D) (v : Fin n) :
    ∑ S ∈ shortAt G D v, (8*(D/q))^S.card ≤ 7/1000 := by
  have hq := a.qpos
  have hd := a.dpos
  have hn := a.npos
  unfold shortAt
  apply (charge_cover _ _ _ (fun _ => by positivity)).trans
  apply le_trans _ (short_weight n D)
  apply sum_le_sum
  intro s hs
  apply (sum_image_le_of_nonneg (fun _ _ => by positivity)).trans
  have he : (∑ w ∈ cycles G v s, (8*(D/q))^(edgeSet v w).card) =
      ((cycles G v s).card:ℝ) * (8*(D/q))^s := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun _ hw => by rw [edgeSet_size hw]
  rw [he]
  apply (short_bound G q D v s a).trans
  apply add_le_add_right
  rw [div_le_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mem_filter.mp hs).2.2 (by positivity))
  rw [← mul_pow,show (1:ℝ)/10*(240*D) = 24*D by ring]

theorem shortAt_rebase {v x : Fin n} {S : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)}
    (h : S ∈ shortAt G D v) (he : e ∈ S) (hx : x ∈ e) : S ∈ shortAt G D x := by
  obtain ⟨s,hs,w,hw,rfl⟩ := (shortAt_iff G).mp h
  exact (shortAt_iff G).mpr ⟨s,hs,root_again hw (touched hw he hx)⟩

theorem shortAt_edge {v : Fin n} {S : Finset (Sym2 (Fin n))}
    (h : S ∈ shortAt G D v) :
    ∃ X : Finset (Fin n), X.card ≤ S.card ∧ ∀ e ∈ S, ∀ x ∈ e, x ∈ X := by
  obtain ⟨s,hs,w,hw,rfl⟩ := (shortAt_iff G).mp h
  refine ⟨w.toFinset,?_,fun e he x hx => List.mem_toFinset.mpr (touched hw he hx)⟩
  rw [edgeSet_size hw,← ((mem_runs G v).mp (mem_filter.mp hw).1).1.1]
  exact List.toFinset_card_le w

theorem good_girth (w : Ω n)
    (h : ∀ v, ∀ S ∈ shortAt G D v, ¬survive S w) :
    ∀ y s, (cycles (unionGraph G w) y s).Nonempty → (n:ℝ) < (240*D)^s := by
  rintro y s ⟨t,ht⟩
  by_contra! hs
  have hs' := length_bounds (unionGraph G w) y ht
  rw [Fintype.card_fin] at hs'
  have hsub : unionGraph G w ≤ G := fun _ _ he => he.1
  have hm := cycles_mono hsub y s ht
  have h₃ := (mem_filter.mp ht).2.2
  have hi : s ∈ short n D := mem_filter.mpr ⟨mem_range.mpr (by omega),h₃,hs⟩
  apply h y (edgeSet y t) ((shortAt_iff G).mpr ⟨s,hi,t,hm,rfl⟩)
  intro e he
  have ha := edgeSet_sub ht he
  induction e using Sym2.inductionOn with
  | _ x z => exact ((unionGraph G w).mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp ha)).2

end AKSChecks.Arcs.Draw
end
