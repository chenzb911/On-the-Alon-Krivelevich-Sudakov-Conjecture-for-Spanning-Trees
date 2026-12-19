import Offers

/- Assemble the slices for the actual completion. The same outcome
is used in every block and for every candidate partner. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports.Scene
open Geometry Geometry.Rooting Paired Profile
variable {V : Type*} [DecidableEq V] [Fintype V] {n d : ℕ} {c : Scene V n d}
variable (M : c.Board) (B : Finset V) (j : ℤ)

def slice : Slice (M B).X (Hist V n d) (Action V n d) where
  members := c.members B j
  partners := c.choices
  L := Fintype.card V
  K := (M B).view.step
  U := (pool M).U B j
  δ := c.δ
  u := c.rate j
  μ := background n B
  left := fun h => c.startAt (M B).view (c.first h)
  right := fun h a => c.startOf (M B).view (c.partner h a)
  dist := fun h a => (c.tierOf (c.partner h a) - j).natAbs
  ratio := fun h a => c.rate (c.tierOf (c.partner h a))

theorem length_of (p : Partner V) : (c.startOf (M B).view p).len = c.len p := by
  cases p <;> rfl

theorem slice_real (ha : c.Sound) (occ : (pool M).Occupancy (edges c.L.q).card)
    (hj : j ∈ tiers c.L.levels) : (slice M B j).Realizes c.proc := by
  have info (h : Hist V n d) (hm : h ∈ (slice M B j).members) :
      c.Ready h ∧ segment c.r (c.first h) ∧ c.block (c.first h) = B ∧ c.L.tier (c.first h) = j :=
    ⟨ha.ready (mem_filter.mp hm).1,(mem_filter.mp hm).2⟩
  have opt (h : Hist V n d) (hm : h ∈ (slice M B j).members) (a : Action V n d)
      (hu : a ∈ c.proc.moves h) := (info h hm).1.offer (info h hm).2.1 hu
  refine ⟨ha.pos,rate_pos ha hj,?_,(M B).positive,(M B).symmetric,(M B).row,
    background_sq M ha B,(M B).bound,?_,fun _ _ _ _ => filter_subset _ _,?_,?_,?_,?_,
    ?_,?_,?_,?_,ha.selected M,fun l _ _ hm => ha.offered M hm l⟩
  · change 0 ≤ background n B
    unfold background
    split <;> positivity
  · intro h hm a hu
    have ho := opt h hm a hu
    obtain ⟨y,hy⟩ := ho.left
    have hp := hy.length
    have hl := ho.length_le.trans (card_le_univ h.1)
    refine ⟨(c.partOf (c.first h)).card + c.len (c.partner h a) - 1,?_,
      mem_filter.mpr ⟨hu,?_⟩⟩
    · change _ < Fintype.card V
      omega
    · exact (Nat.sub_add_cancel (by omega)).symm
  · intro l _ h _ a hm
    simp only [slice,length_of]
    exact (mem_filter.mp hm).2
  · intro h hm
    obtain ⟨hr,hs,_,ht⟩ := info h hm
    obtain ⟨_,hy⟩ := hr.down hs
    have he := hy.fits (M B).view hr ha
    rw [ht] at he
    exact he
  · intro h hm a hu
    exact (opt h hm a hu).other_fits M (info h hm).1 ha occ B
  · intro h _ a _
    change 0 ≤ c.rate _
    rw [← pool_u M]
    exact div_nonneg (Targets.M_bounds occ _).1 occ.hn.le
  · intro h _ a _
    exact rate_shift c j _
  · intro h hm a hu
    have he := (opt h hm a hu).distance (M B).view
    rw [(info h hm).2.2.2,show j - c.tierOf (c.partner h a) = -(c.tierOf (c.partner h a)-j)
      by ring,Int.natAbs_neg] at he
    exact he
  · intro h hm a hu
    exact (opt h hm a hu).bill (M B).view (info h hm).1
  · intro h hm a hu
    exact (opt h hm a hu).matching (M B).view (info h hm).1 ha
      (by rw [(info h hm).2.2.1]; exact (M B).ok)

def ledger (ha : c.Sound) (hs : ∑ v, widths c.L.levels v ≤ n)
    (hv : ∑ v, widths c.L.levels v ≤ 2*(edges c.L.q).card) :
    Process.Accounting c.proc c.S (Finset V) (fun B => (M B).X) (edges c.L.q).card c.isSeg where
  targets := pool M
  J := tiers c.L.levels
  occ := pool_occ M ha hs hv
  active := by
    intro j hj
    have h := rate_pos ha hj
    rw [← pool_u M,Targets.u] at h
    rw [div_pos_iff_of_pos_right (ha.pool_pos M)] at h; exact h
  group := slice M
  uses := fun j hj B => slice_real M B j ha (pool_occ M ha hs hv) hj
  labels := fun _ _ _ => rfl
  ratio := fun j _ _ => (pool_u M j).symm
  flat := fun _ _ B => (pool_μ M B).symm
  cover := by
    intro h hh hseg
    have hr := ha.ready hh
    have he := hr.sub (in_rest hr.front)
    exact ⟨c.L.tier (c.first h),mem_biUnion.mpr ⟨_,mem_univ _,c.L.child _ he⟩,
      c.block (c.first h),mem_filter.mpr ⟨hh,of_decide_eq_true hseg,rfl,rfl⟩⟩

end AKSChecks.Ports.Scene
end
