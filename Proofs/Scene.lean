import Span

/- Retain one common outcome on a completion. Alternatives are
represented by a second start or a single occurrence of a known
coordinate. Different occurrences are not charged separately. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports
open Geometry Geometry.Rooting Paired Paired.Seeds Profile
variable {V : Type*} [DecidableEq V] [Fintype V] {n d : ℕ}

inductive Partner (V : Type*)
  | path (i : V)
  | fixed (x : V) (j : ℤ)

structure Scene (V : Type*) [DecidableEq V] [Fintype V] (n d : ℕ) where
  L : Layout V
  U : Finset V
  o : Fin n
  a : Atlas n d
  r : Record V V
  δ : ℝ
  w : V → Seed n d
  S : Finset (Hist V n d)

namespace Scene
variable (c : Scene V n d)
def Q := tree c.L.q c.U
def γ := factors c.L.levels c.L.tier c.L.H n c.δ
def proc := paid c.L.q c.U c.o c.a c.L.F c.γ (widths c.L.levels) c.L.size c.r
def first (h : Hist V n d) := lead c.L.q c.U c.γ c.r h.1
def block (e : V) := c.Q.block c.r.cut e
def partOf := part c.L.q c.r
def vol := volume c.L.q c.r (widths c.L.levels)
def z := simulate c.L.q c.o c.U c.w
def isSeg := isSegment (n := n) (d := d) c.L.q c.U c.γ c.r
def members (B : Finset V) (j : ℤ) :=
  c.S.filter fun h => segment c.r (c.first h) ∧ c.block (c.first h) = B ∧ c.L.tier (c.first h) = j

structure Sound : Prop where
  hn : 1 < n
  hd : 0 < d
  pos : 0 < c.δ
  small : c.δ ≤ 1
  cut : c.r.cut ⊆ edges c.L.q
  test : c.r.cut ∈ cuts (edges c.L.q) (regions c.L.q c.a c.L.F c.U c.z)
  complete : c.proc.Completion (initial c.L.q c.o) c.S
  all : ∀ h ∈ c.S, c.w ∈ c.proc.cyl h

structure Ready (h : Hist V n d) : Prop where
  sub : h.1 ⊆ edges c.L.q
  closed : c.Q.Closed h.1
  front : c.first h ∈ c.Q.front h.1
  known : c.w ∈ c.proc.cyl h
  active : (c.proc.moves h).Nonempty

variable {c} {h : Hist V n d} {b : Action V n d} {B : Finset V} {j : ℤ}

theorem Sound.ready (a : c.Sound) (hh : h ∈ c.S) : c.Ready h := by
  have hm (t : Hist V n d) (S' : Finset (Hist V n d)) (hcomp : c.proc.Completion t S') :
      ∀ v ∈ S', (c.proc.moves v).Nonempty := by
    induction hcomp with
    | stop => simp
    | @step g a t T _ ha _ _ _ ih =>
      intro v hv
      rcases mem_insert.mp hv with rfl | hin
      · exact ⟨_,ha⟩
      · exact ih v hin
  have hact := hm _ _ a.complete h hh
  obtain ⟨b,hb⟩ := hact
  obtain ⟨u,hu,had⟩ := eligible_move c.L.q c.U c.o c.a c.L.F c.γ c.r _ hb
  have hs : succeeds c.L.q c.U c.o c.a c.L.F c.γ c.r h.1 u := (mem_filter.mp hu).2
  have hr := had.1.choose
  refine ⟨hs.1,hs.2.1,?_,a.all _ hh,⟨b,hb⟩⟩
  rw [first,lead,dif_pos hr]
  exact (Classical.choose_spec (c.Q.exists_pick c.r.cut c.γ hr)).1

theorem Sound.injective (a : c.Sound) : Set.InjOn c.first ↑c.S :=
  (completion_parts c.L.q c.U c.o c.a c.L.F c.γ c.r _ a.complete).2.1

variable (c)
structure Down (h : Hist V n d) (e y : V) : Prop where
  front : e ∈ c.Q.front h.1
  small : c.γ e < 1
  seg : segment c.r e
  below : y ∈ c.Q.below e
  path : c.partOf e = c.Q.path h.1 y

inductive Offer (h : Hist V n d) : Action V n d → Partner V → Prop
  | fixed {x y j} (hy : c.Down h (c.first h) y) (hx : x ∈ c.Q.known h.1)
      (hz : c.Q.signature c.r.cut x = c.block (c.first h) ∨
        ∃ i ∈ c.r.cut, c.Q.signature c.r.cut x = insert i (c.block (c.first h)))
      (hj : j ∈ c.L.levels x) (hd : (c.L.tier (c.first h)-j).natAbs ≤ c.vol (c.first h)) :
      Offer h (.target (c.first h) y (coord c.L.q c.U c.a c.r (c.first h) (c.z x))) (.fixed x j)
  | pair {i x y} (hy : c.Down h (c.first h) y) (hx : c.Down h i x)
      (hb : c.block i = c.block (c.first h)) (hd : Disjoint (c.partOf i) (c.partOf (c.first h)))
      (hc : (c.L.tier (c.first h)-c.L.tier i).natAbs ≤ c.vol (c.first h) + c.vol i) :
      Offer h (.pair (c.first h) y i x) (.path i)

def partner (h : Hist V n d) (b : Action V n d) : Partner V :=
  if hh : ∃ p, c.Offer h b p then hh.choose else .path c.L.q.root

variable {c}
theorem Ready.offer (hr : c.Ready h) (hs : segment c.r (c.first h))
    (hm : b ∈ c.proc.moves h) : c.Offer h b (c.partner h b) := by
  suffices ∃ p, c.Offer h b p by
    rw [partner,dif_pos this]
    exact this.choose_spec
  have he : Eligible c.L.q c.U c.o c.a c.L.F c.r c.γ h.1 c.w (c.first h) b :=
    all_options c.L.q c.U c.o c.a c.L.F c.γ c.r _ hr.known hm
  cases he with
  | single _ hh _ _ => exact (hs.1 hh).elim
  | fork _ hh => exact (hs.2 hh).elim
  | @target x y hg _ hy hx hn hp hb =>
    obtain ⟨i,hi,j,hj,hij⟩ := c.L.conflict x y hn
    have hy' := c.L.span c.U hr.sub hr.closed hr.front hy j hj
    refine ⟨_,.fixed ⟨hr.front,hg,hs,hy,hp⟩ hx hb hi ?_⟩
    rw [vol,volume,hp]
    omega
  | @pair x y i hg hg' _ hsi hy hi hx _ hn hb hd hp hp' =>
    obtain ⟨k,hk,j,hj,hkj⟩ := c.L.conflict x y hn
    have hy' := c.L.span c.U hr.sub hr.closed hr.front hy j hj
    have hx' := c.L.span c.U hr.sub hr.closed hi hx k hk
    refine ⟨_,.pair ⟨hr.front,hg,hs,hy,hp⟩ ⟨hi,hg',hsi,hx,hp'⟩ hb hd ?_⟩
    rw [vol,volume,volume,hp,hp']
    omega

theorem Offer.left {p : Partner V} (ho : c.Offer h b p) : ∃ y, c.Down h (c.first h) y := by
  cases ho with
  | fixed hy | pair hy => exact ⟨_,hy⟩

theorem Ready.down (hr : c.Ready h) (hs : segment c.r (c.first h)) :
    ∃ y, c.Down h (c.first h) y := by
  obtain ⟨_,hm⟩ := hr.active
  exact (hr.offer hs hm).left

end Scene
end AKSChecks.Ports
end
