import ForkCost

/- Apply the fork estimate directly to the actual matching event.
The path height is evaluated in the original tree, before uniform
edges are reattached to the root. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports
open Routes Paired Paired.Seeds Geometry Geometry.Rooting
variable {V : Type*} [DecidableEq V] [Fintype V] (q : Eliminate.Tree V) (U : Finset V)
variable {n d : ℕ} (o : Fin n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {δ C D : ℝ} (host : Host G d δ C D) (a : Atlas n d) (F : Finset (V × V))
  (γ : V → ℝ) (r : Record V V) (b : V → ℕ) (size : V → ℝ)

def height_ok (H : V → ℕ) :=
  ∀ e ∈ edges q, ∀ x ∈ q.group e, ((q.group e).filter fun i => x ∈ q.group i).card ≤ H e + 1

theorem original_length {H : V → ℕ} (hh : height_ok q H) {R : Finset V}
    (hR : R ⊆ edges q) {e x : V} (he : e ∈ (tree q U).front R) (hx : x ∈ (tree q U).below e) :
    ((tree q U).path R x).card ≤ H e + 1 := by
  have orig (i j : V) (h : i ∈ (tree q U).below j) : i ∈ q.group j :=
    q.mem_group.mpr (q.original_or_root U ((q.move U).mem_group.mp h))
  apply le_trans _ (hh e (hR (in_rest he)) x (orig x e hx))
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨orig i e (path_order hR he hx hi (contains q U i)),orig x i (mem_filter.mp hi).2⟩

theorem paths_paid (hδ : 0 < δ) (h1 : δ ≤ 1) (H : V → ℕ) (u : V → ℝ)
    (hh : height_ok q H) (hu : ∀ e ∈ edges q, 1/(n:ℝ) ≤ u e) :
    PathsPaid q U (fun i => gamma δ (u i) (H i)) n δ := by
  have hu0 (i : V) (hi : i ∈ edges q) : 0 ≤ u i := le_trans (by positivity) (hu i hi)
  refine ⟨fun i hi => gamma_bounds hδ h1 (hu0 i hi) _,?_⟩
  intro R hR e he hg x hx
  have hxe : e ∈ (tree q U).path R x := mem_filter.mpr ⟨in_rest he,hx⟩
  have hl := original_length q U hh hR he hx
  let L := ((tree q U).path R x).erase e
  have hcard : L.card ≤ H e := by
    rw [show L = _ from rfl,card_erase_of_mem hxe]; omega
  have he' := hR (in_rest he)
  obtain ⟨hprod,hmax⟩ := path_budget L (fun i => gamma δ (u i) (H i)) hδ h1 (hu0 e he') hcard
    (fun i hi => (gamma_bounds hδ h1 (hu0 i (hR (mem_filter.mp (mem_erase.mp hi).2).1)) _).1) hg
  rw [← mul_prod_erase _ _ hxe]
  exact (Real.sqrt_le_sqrt (hu e he')).trans ((le_max_right _ _).trans (hmax.trans hprod))

theorem fork_test (x y e : V) (hm : marks q r e = {x,y}) (w : V → Seed n d) :
    checkAction q U o a r (.fork e) w ↔
      a.read (simulate q o U w x) = a.read (simulate q o U w y) ∧
      simulate q o U w x ≠ simulate q o U w y := by
  simp only [checkAction,hm,mem_insert,mem_singleton]
  constructor
  · rintro ⟨i,hi,j,hj,he,hn⟩
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (hn rfl).elim
    · exact ⟨he,hn⟩
    · exact ⟨he.symm,Ne.symm hn⟩
    · exact (hn rfl).elim
  · exact fun h => ⟨x,.inl rfl,y,.inr rfl,h⟩

include host in
theorem fork_cap (reg : Cover G d) (ha : a.read = reg.read) (hp : PathsPaid q U γ n δ) :
    ForkCap q U o a F γ r b size (Real.log (2*(72*C))) := by
  intro h e hm
  obtain ⟨w,hw,had⟩ := eligible_move q U o a F γ r _ hm
  have hs : succeeds q U o a F γ r h.1 w := (mem_filter.mp hw).2
  obtain ⟨hn,hel⟩ := had.1
  have hei : e ∈ (tree q U).front h.1 := by
    dsimp [e,lead]
    rw [dif_pos hn]
    exact (Classical.choose_spec ((tree q U).exists_pick r.cut γ hn)).1
  have eq : (tree q U).pick r.cut γ hn = e := (dif_pos hn).symm
  rw [eq] at hel
  cases hel with
  | @fork x y hg _ _ _ hx hy _ hpart hmarks =>
    let P := plan q U o a F γ r (fee q γ r b size)
    have iff' (u : V → Seed n d) : P.fresh h (.fork e) u ↔
        different reg (simulate q o U (frozen q h.1 h.2 u) x)
          (simulate q o U (frozen q h.1 h.2 u) y) := by
      have h' := fork_test q U o a r x y e hmarks (frozen q h.1 h.2 u)
      rw [ha] at h'
      exact h'
    change (∑ u ∈ univ.filter (P.fresh h (.fork e)), chance u) ≤
      Real.exp (Real.log (2*(72*C)) * (part q r e).card) * ∏ i ∈ part q r e, γ i
    rw [hpart,sum_filter]
    apply le_trans _ (branch_cost q U o reg host γ h.2 hs.1 hs.2.1 hei hg hp hx hy)
    exact le_of_eq (sum_congr rfl fun u _ => by simp only [iff' u,mul_ite_zero,mul_one])

end AKSChecks.Ports
end
