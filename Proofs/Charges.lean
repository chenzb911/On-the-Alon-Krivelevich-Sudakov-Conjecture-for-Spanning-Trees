import Scene

open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports.Scene
open Geometry Geometry.Rooting Paired Paired.Fork Profile
variable {V X : Type*} [DecidableEq V] [Fintype V] [DecidableEq X] [Fintype X]
  {n d : ℕ} (c : Scene V n d) (s : View n d (horizon c.L.q) X)

def node (i : V) := (c.L.q.move c.U).parent i
def rate (j : ℤ) := smooth (tiers c.L.levels) (countAt c.L.levels) j / n
def startAt (e : V) : Start X :=
  ⟨sourceLaw c.L.q c.U c.o s c.w e,(c.partOf e).card,c.vol e,c.L.size e,gain c.L.q c.γ c.r e⟩
def startOf : Partner V → Start X
  | .path i => c.startAt s i
  | .fixed x _ => Start.fixed (s.atLift (c.z x))
def tierOf : Partner V → ℤ
  | .path i => c.L.tier i
  | .fixed _ j => j
def len : Partner V → ℕ
  | .path i => (c.partOf i).card
  | .fixed _ _ => 0

variable {c} {h : Hist V n d} {e y : V} {act : Action V n d} {p : Partner V}

theorem Down.edge (hy : c.Down h e y) (hr : c.Ready h) : e ∈ edges c.L.q :=
  hr.sub (in_rest hy.front)

theorem Down.mem (hy : c.Down h e y) : e ∈ c.partOf e := by
  rw [hy.path]
  exact mem_filter.mpr ⟨in_rest hy.front,hy.below⟩

theorem Down.length (hy : c.Down h e y) : 0 < (c.partOf e).card := card_pos.mpr ⟨_,hy.mem⟩

theorem Down.unique {x : V} (hy : c.Down h e y) (hx : c.Down h e x) (hr : c.Ready h) : y = x :=
  c.L.unique_end c.U hr.sub hr.closed hy.front hy.below hx.below (hy.path.symm.trans hx.path)

omit [Fintype X] in
theorem Down.charge (hy : c.Down h e y) (hr : c.Ready h) :
    (∏ i ∈ c.partOf e, fee c.L.q c.γ c.r (widths c.L.levels) c.L.size i) =
      (c.startAt s e).cost := by
  rw [partOf,part_fees _ _ _ _ _ e (mem_filter.mp hy.mem).2 (hy.edge hr),if_pos hy.seg,mul_comm]
  rfl

omit [Fintype X] in
theorem Down.fits (hy : c.Down h e y) (hr : c.Ready h) (ha : c.Sound) :
    (c.startAt s e).Fits c.δ (c.rate (c.L.tier e)) := by
  let T := (c.partOf e).erase e
  have he := hy.edge hr
  have hu (i : V) (hi : i ∈ edges c.L.q) : 0 ≤ density c.L.levels c.L.tier n i :=
    le_trans (by positivity) (density_lower c.L.levels c.L.tier (c.L.child i hi))
  have hk : T.card ≤ c.L.H e := by
    have h : (c.Q.path h.1 y).card ≤ c.L.H e + 1 := original_length c.L.q c.U c.L.heights hr.sub hy.front hy.below
    rw [← hy.path] at h
    unfold T
    rw [card_erase_of_mem hy.mem]
    omega
  have hlen : T.card+1 = (c.partOf e).card := by
    unfold T
    rw [card_erase_of_mem hy.mem,Nat.sub_add_cancel hy.length]
  have hf (i : V) (hi : i ∈ T) : c.δ ≤ c.γ i :=
    (gamma_bounds ha.pos ha.small (hu i (mem_filter.mp (mem_erase.mp hi).2).1) (c.L.H i)).1
  have hl (x : X) : 0 ≤ sourceLaw c.L.q c.U c.o s c.w e x := by
    unfold sourceLaw point
    split <;> simp; split <;> norm_num
  have ht : T.card+1 ≤ c.vol e := by
    rw [hlen]
    change (c.partOf e).card ≤ ∑ i ∈ c.partOf e, widths c.L.levels i
    have h₁ (i : V) (hi : i ∈ c.partOf e) : 1 ≤ widths c.L.levels i :=
      card_pos.mpr ⟨_,c.L.child i (mem_filter.mp hi).1⟩
    simpa using sum_le_sum h₁
  have h := Start.path_fits (r := c.L.H e) T c.γ _ _ _ ha.pos ha.small (hu e he) hk hf
    hy.small hl (zero_lt_one.trans_le (c.L.size1 e he)) ht
  rw [hlen] at h
  have heq : gain c.L.q c.γ c.r e = c.γ e * ∏ i ∈ T, c.γ i :=
    (mul_prod_erase (c.partOf e) c.γ hy.mem).symm
  rw [startAt,heq]
  exact h

omit [Fintype X] in
theorem Offer.bill (ho : c.Offer h act p) (hr : c.Ready h) :
    c.proc.spent h act = (c.startAt s (c.first h)).cost * (c.startOf s p).cost := by
  cases ho with
  | fixed hy =>
    change (∏ i ∈ c.partOf (c.first h), fee c.L.q c.γ c.r (widths c.L.levels) c.L.size i) = _
    rw [hy.charge s hr]
    simp [startOf,Start.fixed,Start.cost]
  | @pair i x y hy hx _ hd =>
    change (∏ j ∈ c.partOf i ∪ c.partOf (c.first h),
      fee c.L.q c.γ c.r (widths c.L.levels) c.L.size j) = _
    rw [prod_union hd,hx.charge s hr,hy.charge s hr,mul_comm]
    rfl

omit [Fintype X] in
theorem Offer.distance (ho : c.Offer h act p) :
    (c.L.tier (c.first h) - c.tierOf p).natAbs ≤
      (c.startAt s (c.first h)).vol + (c.startOf s p).vol := by
  cases ho with
  | fixed _ _ _ _ hd => exact hd
  | pair _ _ _ _ hc => exact hc

theorem Offer.matching (ho : c.Offer h act p) (hr : c.Ready h) (ha : c.Sound)
    (hs : Suitable c.L.q c.a s (c.block (c.first h))) :
    c.proc.q h act =
      ∑ z, iter s.step (c.startAt s (c.first h)).law (c.startAt s (c.first h)).len z *
        iter s.step (c.startOf s p).law (c.startOf s p).len z := by
  have hn := Nat.zero_lt_of_lt ha.hn
  cases ho with
  | @fixed x y j hy hx hz =>
    have hb : c.block (c.first h) ⊆ c.Q.signature c.r.cut x := by
      rcases hz with hh | ⟨i,_,hh⟩
      · rw [hh]
      · rw [hh]; exact subset_insert _ _
    exact target_match c.L.q c.U c.o c.a c.L.F c.γ c.r _ s hn ha.hd ha.cut hr.known
      hr.sub hr.closed hy.front hy.below hx hb hs hy.path
  | pair hy hx hb hd =>
    exact pair_match c.L.q c.U c.o c.a c.L.F c.γ c.r _ s hn ha.hd ha.cut hr.known
      hr.sub hr.closed hy.front hx.front hy.below hx.below hb hs hy.path hx.path hd

end AKSChecks.Ports.Scene
end
