import BlockView

/- Matching probabilities in the actual process. Independence is
proved from disjoint sets of unexposed coordinates. For a fixed target
the zero-length partner is a point mass. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports
open Geometry Geometry.Rooting Paired Paired.Seeds Paired.Fork
variable {V X : Type*} [DecidableEq V] [Fintype V] [DecidableEq X] [Fintype X]
  (q : Eliminate.Tree V) (U : Finset V) {n d : ℕ} (o : Fin n)
  (a : Atlas n d) (F : Finset (V × V)) (γ : V → ℝ) (r : Record V V)
  (cost : V → ℝ) (s : View n d (horizon q) X)
  {h : Hist V n d} {R : Finset V} {x y e i : V} {w : V → Seed n d}
local notation "Q" => tree q U
local notation "P" => play q U o a F γ r cost

def finish (R : Finset V) (w : V → Seed n d) (x : V) (u : V → Seed n d) :=
  s.atLift (simulate q o U (frozen q R w u) x)

omit [Fintype X] in
theorem depends_on_path (R : Finset V) (w : V → Seed n d) (x : V) :
    Reads ((Q).path R x) (finish q U o s R w x) := by
  intro u v hu
  apply congrArg s.atLift
  apply agree_label
  intro i hi hx
  by_cases hir : i ∈ R
  · simp [frozen,splice,hir,hu i (mem_filter.mpr ⟨hir,hx⟩)]
  · simp [frozen,splice,hi,hir]

theorem fresh_prob (hw : w ∈ (P).cyl h) (b : Action V n d) :
    (P).q h b = ∑ u, chance u * if checkAction q U o a r b (frozen q h.1 w u) then 1 else 0 := by
  let L := plan q U o a F γ r cost
  change (∑ u ∈ univ.filter (L.fresh h b), chance u) = _
  rw [sum_filter]
  refine sum_congr rfl fun u _ => ?_
  have he : frozen q h.1 w u = splice (L.see h.1) h.2 u := by
    funext i
    change splice (L.see h.1) w u i = _
    unfold splice
    split
    next hi => exact L.mem_cyl.mp hw i hi
    · rfl
  rw [he,mul_ite_zero,mul_one]
  exact if_congr Iff.rfl rfl rfl

theorem pair_match (hn : 0 < n) (hd : 0 < d) (hS : r.cut ⊆ edges q)
    (hw : w ∈ (P).cyl h) (hr : h.1 ⊆ edges q) (hc : (Q).Closed h.1)
    (he : e ∈ (Q).front h.1) (hi : i ∈ (Q).front h.1)
    (hy : y ∈ (Q).below e) (hx : x ∈ (Q).below i)
    (hb : (Q).block r.cut i = (Q).block r.cut e)
    (hs : Suitable q a s ((Q).block r.cut e))
    (hp : part q r e = (Q).path h.1 y) (hp' : part q r i = (Q).path h.1 x)
    (had : Disjoint (part q r i) (part q r e)) :
    (P).q h (.pair e y i x) =
      ∑ z, iter s.step (sourceLaw q U o s w e) (part q r e).card z *
        iter s.step (sourceLaw q U o s w i) (part q r i).card z := by
  have hs' := hs
  rw [← hb] at hs'
  rw [hp,hp'] at had
  rw [fresh_prob q U o a F γ r cost hw,hp,hp',
    ← endpoint_law q U o s hn hd hr hc he hy (uniform_here q U _ a s hS (hr (in_rest he)) hs),
    ← endpoint_law q U o s hn hd hr hc hi hx (uniform_here q U _ a s hS (hr (in_rest hi)) hs')]
  apply Eq.trans _ (collision_mass (fun _ : V => @weight n d) (fun _ => mass hn hd)
    _ _ had.symm _ _ (depends_on_path q U o s h.1 w y) (depends_on_path q U o s h.1 w x))
  apply sum_congr rfl
  intro u _
  apply congrArg (chance u * ·)
  apply if_congr _ rfl rfl
  exact comparing q U o a s r hS hs _ (below_block q U r.cut hy) (hb ▸ below_block q U r.cut hx)

theorem target_match (hn : 0 < n) (hd : 0 < d) (hS : r.cut ⊆ edges q)
    (hw : w ∈ (P).cyl h) (hr : h.1 ⊆ edges q) (hc : (Q).Closed h.1)
    (he : e ∈ (Q).front h.1) (hy : y ∈ (Q).below e) (hx : x ∈ (Q).known h.1)
    (hb : (Q).block r.cut e ⊆ (Q).signature r.cut x)
    (hs : Suitable q a s ((Q).block r.cut e)) (hp : part q r e = (Q).path h.1 y) :
    (P).q h (.target e y (coord q U a r e (simulate q o U w x))) =
      ∑ z, iter s.step (sourceLaw q U o s w e) (part q r e).card z *
        iter s.step (point (s.atLift (simulate q o U w x))) 0 z := by
  have hb' (u : V → Seed n d) : simulate q o U (frozen q h.1 w u) x = simulate q o U w x := by
    apply agree_label
    intro j hj h'
    simp only [known,mem_filter] at hx
    exact if_pos (mem_sdiff.mpr ⟨hj,fun hi => hx.2 j hi h'⟩)
  rw [fresh_prob q U o a F γ r cost hw,hp,
    ← endpoint_law q U o s hn hd hr hc he hy (uniform_here q U _ a s hS (hr (in_rest he)) hs)]
  simp only [iter,point,mul_ite_zero,mul_one,sum_ite_eq',mem_univ,if_true]
  unfold lawOf law
  apply sum_congr rfl
  intro u _
  rw [mul_ite_zero,mul_one]
  apply if_congr _ rfl rfl
  have hh := comparing q U o a s r hS hs (frozen q h.1 w u) (below_block q U r.cut hy) hb
  rw [hb' u] at hh
  exact hh

end AKSChecks.Ports
end
