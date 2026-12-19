import Completion

/- Restore the factors of the manuscript. Only the first edge of a
segment carries its list size and the power of two. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports
open Geometry Geometry.Rooting Paired Paired.Seeds
variable {V : Type*} [DecidableEq V] [Fintype V] (q : Eliminate.Tree V) (U : Finset V)
variable {n d : ℕ} (o : Fin n) (a : Atlas n d) (F : Finset (V × V))
variable (γ : V → ℝ) (r : Record V V) (b : V → ℕ) (size : V → ℝ)
local notation "Q" => tree q U

def startsOf := (edges q).filter fun e => r.owner e = e ∧ segment r e
def volume (e : V) := ∑ i ∈ part q r e, b i
def fee (e : V) : ℝ :=
  if e ∈ edges q then γ e * (if e ∈ startsOf q r then 2^(4 * volume q r b e) * size e else 1)
  else 1

def isSegment (h : Hist V n d) := decide (segment r (lead q U γ r h.1))
def tax (rate : ℝ) (h : Hist V n d) := rate * (part q r (lead q U γ r h.1)).card
def gain (e : V) := ∏ i ∈ part q r e, γ i

theorem volumes (h : ∑ i ∈ edges q, b i ≤ 2*(edges q).card) :
    ∑ i ∈ startsOf q r, volume q r b i ≤ 2*(edges q).card := by
  have hd : (↑(startsOf q r) : Set V).PairwiseDisjoint (part q r) := by
    intro x _ y _ hne
    exact disjoint_left.mpr fun _ hx hy => hne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  unfold volume
  rw [← sum_biUnion hd]
  refine (sum_le_sum_of_subset ?_).trans h
  intro i hi
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
  exact (mem_filter.mp hj).1

theorem fee_pos (hg : ∀ i ∈ edges q, 0 < γ i) (hs : ∀ i ∈ edges q, 1 ≤ size i)
    (e : V) : 0 < fee q γ r b size e := by
  unfold fee
  split
  next he =>
    apply mul_pos (hg _ he)
    split
    · exact mul_pos (by positivity) (zero_lt_one.trans_le (hs _ he))
    · exact one_pos
  · exact one_pos

theorem fees :
    ∏ i ∈ edges q, fee q γ r b size i = (∏ i ∈ edges q, γ i) *
      ∏ i ∈ startsOf q r, (2:ℝ)^(4 * volume q r b i) * size i := by
  have sub : startsOf q r ⊆ edges q := filter_subset _ _
  rw [← inter_eq_right.mpr sub,← filter_mem_eq_inter,prod_filter,← prod_mul_distrib]
  exact prod_congr rfl fun i hi => if_pos hi

theorem part_fees (e : V) (hs : r.owner e = e) (he : e ∈ edges q) :
    ∏ i ∈ part q r e, fee q γ r b size i = gain q γ r e *
      (if segment r e then (2:ℝ)^(4 * volume q r b e) * size e else 1) := by
  let c := fun i => if i ∈ startsOf q r then (2:ℝ)^(4 * volume q r b i) * size i else 1
  have hprod : ∏ i ∈ part q r e, fee q γ r b size i = gain q γ r e * ∏ i ∈ part q r e, c i := by
    rw [gain,← prod_mul_distrib]
    exact prod_congr rfl fun _ hi => if_pos (mem_filter.mp hi).1
  rw [hprod,prod_eq_single_of_mem e (show e ∈ part q r e from mem_filter.mpr ⟨he,hs⟩)]
  · simp [c,startsOf,he,hs]
  · intro i hi hne
    exact if_neg (fun h => hne ((mem_filter.mp h).2.1.symm.trans (mem_filter.mp hi).2))

local notation "P" => play q U o a F γ r (fee q γ r b size)
theorem total_tax {rate : ℝ} (hf : 0 ≤ rate) {S : Finset (Hist V n d)}
    (c : (P).Completion (initial q o) S) :
    ∑ h ∈ S, (if isSegment q U γ r h then 0 else tax q U γ r rate h) ≤
      rate * (edges q).card := by
  have hl := (completion_parts q U o a F γ r _ c).2.2
  have hl' : ∑ h ∈ S, ((part q r (lead q U γ r h.1)).card : ℝ) ≤ (edges q).card := by
    change (∑ h ∈ S, (part q r (lead q U γ r h.1)).card) ≤ (edges q).card at hl
    exact_mod_cast hl
  apply le_trans _ (mul_le_mul_of_nonneg_left hl' hf)
  rw [mul_sum]
  apply sum_le_sum
  intro h _
  split
  · exact mul_nonneg hf (Nat.cast_nonneg _)
  · exact le_rfl

theorem chosen {h : Hist V n d} {act : Action V n d}
    (hm : act ∈ (P).moves h) :
    ∃ w, Eligible q U o a F r γ h.1 w (lead q U γ r h.1) act ∧
      lead q U γ r h.1 ∈ edges q := by
  obtain ⟨w,hw,had⟩ := eligible_move q U o a F γ r _ hm
  obtain ⟨hr,hel⟩ := had.1
  have hs : h.1 ⊆ edges q := (show succeeds q U o a F γ r h.1 w from (mem_filter.mp hw).2).1
  rw [lead,dif_pos hr]
  exact ⟨w,hel,hs (in_rest (Classical.choose_spec ((Q).exists_pick r.cut γ hr)).1)⟩

def ForkCap (rate : ℝ) : Prop := ∀ h : Hist V n d,
  let e := lead q U γ r h.1
  .fork e ∈ (P).moves h → (P).q h (.fork e) ≤ Real.exp (tax q U γ r rate h) * gain q γ r e

theorem other_bound {rate : ℝ} (hf : 0 ≤ rate) (hn : 1 < n) (hd : 0 < d)
    (hg : ∀ i ∈ edges q, 0 < γ i) (hs : ∀ i ∈ edges q, 1 ≤ size i)
    (hc : ForkCap q U o a F γ r b size rate)
    (h : Hist V n d) (hseg : isSegment q U γ r h = false) :
    (P).factor h ≤ Real.exp (tax q U γ r rate h) := by
  let e := lead q U γ r h.1
  let act : Action V n d := if e ∈ r.singles then .single e else .fork e
  have nes : ¬ segment r e := of_decide_eq_false hseg
  have only (z : Action V n d) (hz : z ∈ (P).moves h) : z = act := by
    obtain ⟨w,hel,_⟩ := chosen q U o a F γ r b size hz
    cases hel with
    | single _ hh _ _ => exact (if_pos hh).symm
    | fork _ _ hh _ _ _ _ _ _ => exact (if_neg hh).symm
    | target _ hh | pair _ _ hh => exact (nes hh).elim
  by_cases hem : ((P).moves h).Nonempty
  swap
  · rw [Process.factor,not_nonempty_iff_eq_empty.mp hem,sum_empty]
    exact (Real.exp_pos _).le
  obtain ⟨z,hz⟩ := hem
  rw [Process.factor,sum_eq_single_of_mem z hz (fun i hi hne =>
    (hne ((only i hi).trans (only z hz).symm)).elim)]
  have hv := play_valid q U o a F γ r _ hn hd (fee_pos q γ r b size hg hs)
  apply (div_le_iff₀ (hv.pay _ _ hz)).mpr
  obtain ⟨w,hel,he⟩ := chosen q U o a F γ r b size hz
  cases hel with
  | single hγ _ _ hp =>
    have hm : e ∈ part q r e := hp.symm ▸ mem_singleton_self _
    have hspent : (P).spent h (.single e) = 1 := by
      change (∏ i ∈ part q r e, fee q γ r b size i) = 1
      rw [part_fees q γ r b size e (mem_filter.mp hm).2 he,if_neg nes,gain,hp,prod_singleton,hγ,one_mul]
    have hmass : (P).q h (.single e) = 1 := by
      change (∑ u ∈ univ.filter ((plan q U o a F γ r (fee q γ r b size)).fresh h (.single e)),
        wt (fun _ : V => @weight n d) u) = 1
      have hflt : univ.filter ((plan q U o a F γ r (fee q γ r b size)).fresh h (.single e)) = univ := filter_eq_self.mpr fun _ _ => trivial
      rw [hflt]
      exact total (fun _ : V => @weight n d) (fun _ => mass (by omega) hd)
    change (P).q h (.single e) ≤ _ * (P).spent h (.single e)
    rw [hmass,hspent,mul_one]
    exact Real.one_le_exp (mul_nonneg hf (Nat.cast_nonneg _))
  | fork _ _ _ _ hx _ _ hp _ =>
    have hm : e ∈ part q r e := by
      rw [hp]
      have hn' : h.1.Nonempty := by
        obtain ⟨_,_,had⟩ := eligible_move q U o a F γ r _ hz
        exact had.1.choose
      have her : e ∈ h.1 := by
        rw [show e = _ from dif_pos hn']
        exact in_rest (Classical.choose_spec ((Q).exists_pick r.cut γ hn')).1
      exact mem_union_left _ (mem_filter.mpr ⟨her,hx⟩)
    change (P).q h (.fork e) ≤ _ * ∏ i ∈ part q r e, fee q γ r b size i
    rw [part_fees q γ r b size e (mem_filter.mp hm).2 he,if_neg nes,mul_one]
    exact hc h hz
  | target _ hh | pair _ _ hh => exact (nes hh).elim

end AKSChecks.Ports
end
