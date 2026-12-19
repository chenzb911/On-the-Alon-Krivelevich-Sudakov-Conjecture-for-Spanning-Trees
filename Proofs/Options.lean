import Multiplicity

/- At fixed total length all partners are of the same kind. Equal
path starts determine the same partner action. For zero-length
partners equality of the target coordinate suffices. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports.Scene
open Geometry Geometry.Rooting Paired Paired.Fork Profile
variable {V : Type*} [DecidableEq V] [Fintype V] {n d : ℕ} {c : Scene V n d}
variable (M : c.Board) {B : Finset V} {j k : ℤ} {x y i : V} {h : Hist V n d}
  {a b : Action V n d}

theorem Sound.pool_pos (ha : c.Sound) : 0 < (pool M).n := by
  rw [pool_n]
  exact_mod_cast Nat.zero_lt_of_lt ha.hn

theorem Sound.selected (ha : c.Sound) (u : (M B).X) :
    (∑ h ∈ c.members B j, (c.startAt (M B).view (c.first h)).source u) ≤ (pool M).U B j u := by
  have he (h : Hist V n d) (hh : h ∈ c.members B j) : c.first h ∈ edges c.L.q := by
    have hr := ha.ready (mem_filter.mp hh).1
    exact hr.sub (in_rest hr.front)
  have inj : Set.InjOn c.first ↑(c.members B j) := ha.injective.mono fun _ h => (mem_filter.mp h).1
  have hc := branch_counts (B := B) (j := j) M ha _ _ inj he (fun _ h => (mem_filter.mp h).2.2.1)
  apply le_trans _ (Targets.Family.dominates hc (ha.pool_pos M) u)
  refine le_of_eq (sum_congr rfl fun h hh => ?_)
  simp only [family,Start.source,Start.target,(mem_filter.mp hh).2.2.2,sub_self,Int.natAbs_zero,pow_zero]

theorem Offer.pair_inj (ha : c.Offer h a (.path i)) (hb : c.Offer h b (.path i))
    (hr : c.Ready h) : a = b := by
  cases ha with
  | pair hy hx =>
    cases hb with
    | pair hy' hx' =>
      rw [hy.unique hy' hr,hx.unique hx' hr]

theorem Offer.fixed_info (ha : c.Offer h a (.fixed x j)) (hr : c.Ready h)
    (hB : c.block (c.first h) = B) :
    j ∈ c.L.levels x ∧ B ∈ zones c.L.q c.U c.r.cut x ∧
      c.block (c.first h) ⊆ c.Q.signature c.r.cut x := by
  cases ha with
  | fixed hy _ hz hj =>
    refine ⟨hj,?_,?_⟩
    · rw [← hB]
      exact in_zone _ _ _ (hy.edge hr) hz
    · rcases hz with he | ⟨v,_,he⟩
      · rw [he]
      · rw [he]; exact subset_insert _ _

theorem Offer.fixed_inj (ha : c.Offer h a (.fixed x j)) (hb : c.Offer h b (.fixed y k))
    (hr : c.Ready h) (hs : c.Sound) (hB : c.block (c.first h) = B)
    (hl : label M B x = label M B y) : a = b := by
  subst B
  have hx := (ha.fixed_info hr rfl).2.2
  have hy := (hb.fixed_info hr rfl).2.2
  have eq := (comparing c.L.q c.U c.o c.a (M _).view c.r hs.cut
    (M (c.block (c.first h))).ok c.w hx hy).mpr hl
  cases ha with
  | fixed h₁ =>
    cases hb with
    | fixed h₂ =>
      rw [h₁.unique h₂ hr]
      exact congrArg (Action.target _ _) eq

def otherIdx (c : Scene V n d) (h : Hist V n d) (a : Action V n d) :=
  match c.partner h a with
  | .path e => e
  | .fixed v _ => v

def choices (c : Scene V n d) (l : ℕ) (h : Hist V n d) :=
  (c.proc.moves h).filter fun a => (c.partOf (c.first h)).card + c.len (c.partner h a) = l+1

theorem path_options (ha : c.Sound) (hr : c.Ready h) (hB : c.block (c.first h) = B)
    (A : Finset (Action V n d)) (opts : ∀ a ∈ A, c.Offer h a (.path (c.otherIdx h a)))
    (u : (M B).X) :
    (∑ a ∈ A, (c.startAt (M B).view (c.otherIdx h a)).target
      (c.L.tier (c.otherIdx h a) - j).natAbs u) ≤ (pool M).U B j u := by
  have inj : Set.InjOn (c.otherIdx h) ↑A := by
    intro a ha b hb he
    have ht := opts a ha
    rw [he] at ht
    exact ht.pair_inj (opts b hb) hr
  have he (a : Action V n d) (h' : a ∈ A) : c.otherIdx h a ∈ edges c.L.q ∧
      c.block (c.otherIdx h a) = B := by
    have aux {a : Action V n d} {i : V} (h : c.Offer h a (.path i)) :
        i ∈ edges c.L.q ∧ c.block i = B := by
      cases h with
      | pair _ hx hb => exact ⟨hx.edge hr,hb.trans hB⟩
    exact aux (opts _ h')
  exact Targets.Family.dominates (branch_counts (j := j) M ha A _ inj (fun a h' => (he a h').1) (fun a h' => (he a h').2))
    (ha.pool_pos M) u

def fixedSet (B : Finset V) (j : ℤ) (h : Hist V n d) (A : Finset (Action V n d)) :
    (pool M).Family B j (Action V n d) where
  indices := A
  tier := fun a => c.tierOf (c.partner h a)
  flat := fun _ => false
  label := fun a => label M B (c.otherIdx h a)
  size := fun _ => 1
  wt := fun a => (Start.fixed (label M B (c.otherIdx h a))).target
    (c.tierOf (c.partner h a)-j).natAbs

theorem fixed_counts (ha : c.Sound) (hr : c.Ready h) (hB : c.block (c.first h) = B)
    (A : Finset (Action V n d)) (opts : ∀ a ∈ A,
      c.Offer h a (.fixed (c.otherIdx h a) (c.tierOf (c.partner h a)))) :
    (fixedSet M B j h A).Counts := by
  let f := fixedSet M B j h A
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a hm
    exact mem_biUnion.mpr ⟨_,mem_univ _,((opts a hm).fixed_info hr hB).1⟩
  · intro a hm _
    obtain ⟨hi,hz,_⟩ := (opts a hm).fixed_info hr hB
    exact in_pool M hi hz
  · intro a hm _
    have sub : f.locals (f.tier a) (f.label a) ⊆ {a} := by
      intro b hb
      obtain ⟨hm',_,_,he⟩ := mem_filter.mp hb
      exact mem_singleton.mpr ((opts b hm').fixed_inj M (opts a hm) hr ha hB he)
    have hh := card_le_card sub
    rw [card_singleton] at hh
    change ((f.locals _ _).card:ℝ) ≤ 1
    exact_mod_cast hh
  · intro k _
    simp [Targets.Family.uniforms,fixedSet,pool,supply,countAt]
  · intro a _ u
    simp only [fixedSet,Start.fixed,Start.target,dyad,Bool.false_eq_true,if_false,div_one]
    simp only [eq_comm (a := u)]
    split <;> simp

end AKSChecks.Ports.Scene
end
