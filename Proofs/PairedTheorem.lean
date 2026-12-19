import Ledger

/- Section 3. For the actual regular graph and finite layout, the
paired exposure bound no longer takes a strategy, a switch law,
a return estimate or segment accounting as a hypothesis. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports
open Routes Geometry Geometry.Rooting Paired Profile
variable {V : Type*} [DecidableEq V] [Fintype V] (L : Layout V) (U : Finset V)
variable {n d : ℕ} (o : Fin n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {δ C D : ℝ} (host : Host G d δ C D)
local notation "A" => atlas (Host.reg host) (Host.npos host)
local notation "g" => factors (Layout.levels L) (Layout.tier L) (Layout.H L) n (3*δ)

include host in
theorem widen (h : 3*δ ≤ 1) : Host G d (3*δ) C D := by
  have hp := host.pos
  have hd := host.deg
  have hm : δ ≤ 3*δ := by linarith
  refine ⟨host.npos,host.deg,host.reg,?_,by positivity,h,host.large,host.Dpos,host.Dle,
    host.rateD.trans hm,host.inverse.trans (pow_le_pow_left₀ hp.le hm _),host.girth,host.counts⟩
  intro f hf
  apply (host.spec f hf).trans
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)) _)
    (sum_nonneg fun _ _ => sq_nonneg _)

include host o in
theorem order_gt_one : 1 < n := by
  have h := G.degree_lt_card_verts o
  rw [host.reg o,Fintype.card_fin] at h
  exact lt_of_le_of_lt host.deg h

theorem segment_accounting (a : Atlas n d) (ρ : ℝ)
    (M : (B : Finset V) → Scene.Screen L.q a ρ B)
    (hn : 1 < n) (hd : 0 < d) (hp : 0 < ρ) (h : ρ ≤ 1) (hs : ∑ v, widths L.levels v ≤ n)
    (hv : ∑ v, widths L.levels v ≤ 2*(edges L.q).card) :
    SegmentAccounting L.q U o L.F L.levels L.size (Finset V) (fun B => (M B).X)
      a (factors L.levels L.tier L.H n ρ) := by
  intro r hr S hc
  obtain ⟨w,_,ht,hw⟩ := common_outcome L.q U o a L.F (factors L.levels L.tier L.H n ρ) r
    (fee L.q (factors L.levels L.tier L.H n ρ) r (widths L.levels) L.size) hc
  let c : Scene V n d := ⟨L,U,o,a,r,ρ,w,S⟩
  have ha : c.Sound := ⟨hn,hd,hp,h,hr.1.1,ht,hc,fun z hz => (hw z hz).1⟩
  exact ⟨Scene.ledger (c := c) M ha hs hv⟩

include o in
theorem screens : Nonempty ((B : Finset V) → Scene.Screen L.q (A) (3*δ) B) := by
  let c : Scene V n d :=
    ⟨L,∅,o,(A),⟨∅,id,∅,∅,∅⟩,3*δ,fun _ => (o,none),∅⟩
  exact Scene.board_exists c host rfl rfl

theorem fees_volume (hv : ∑ v, widths L.levels v ≤ 2*(edges L.q).card) :
    ∑ i ∈ edges L.q, widths L.levels i ≤ 2*(edges L.q).card :=
  (sum_le_sum_of_subset (subset_univ _)).trans hv

include host in
theorem factor_range (h : 3*δ ≤ 1) (i : V) (hi : i ∈ edges L.q) :
    0 < (g) i ∧ (g) i ≤ 1 := by
  have h₀ : 0 ≤ density L.levels L.tier n i :=
    le_trans (by positivity) (density_lower L.levels L.tier (L.child i hi))
  have hp := (widen host h).pos
  have he := gamma_bounds hp h h₀ (L.H i)
  exact ⟨hp.trans_le he.1,he.2⟩

variable {P : ℝ}

theorem paired_exposure (h : 3*δ ≤ 1) (hv : 2 ≤ Fintype.card V)
    (hs : ∑ v, widths L.levels v ≤ n) (hm : ∑ v, widths L.levels v ≤ 2*(edges L.q).card)
    (hp : ∏ e ∈ edges L.q, L.size e ≤ Real.exp (edges L.q).card * P) (hP : 0 ≤ P) :
    ∑ w ∈ nonzeroEvent L.q U o (A) L.F, chance w ≤
      (Real.exp (111+Real.log (2*(72*C))))^(edges L.q).card *
        (P * ∏ e ∈ edges L.q, (g) e) := by
  obtain ⟨board⟩ := screens L o host
  have hf : 0 ≤ Real.log (2*(72*C)) := Real.log_nonneg (by linarith [host.large])
  exact paired_estimate L.q U o (A) L.F (g) (widths L.levels) L.size (Finset V)
    (fun B => (board B).X) (order_gt_one o host) host.deg hv (factor_range L host h)
    L.size1 (fees_volume L hm) hp hP hf
    ⟨fun r _ => fork_specialization L.q U o (widen host h) L.F L.levels L.tier L.H L.size
      L.heights L.child r,segment_accounting L U o (A) (3*δ) board (order_gt_one o host) host.deg (widen host h).pos h hs hm⟩

theorem first_product_bound (h : 3*δ ≤ 1) (hv : 2 ≤ Fintype.card V)
    (hs : ∑ v, widths L.levels v ≤ n) (hm : ∑ v, widths L.levels v ≤ 2*(edges L.q).card)
    (hp : ∏ e ∈ edges L.q, L.size e ≤ Real.exp (edges L.q).card * P) (hP : 0 ≤ P) :
    |(experiment L.q o (A) L.F).legalSum| ≤
      (4*Real.exp (111+Real.log (2*(72*C))))^(edges L.q).card * P *
        ∏ e ∈ edges L.q, (g) e := by
  obtain ⟨board⟩ := screens L o host
  exact graph_first_product L.q o (widen host h) L.F L.levels L.tier L.H L.size (Finset V)
    (fun B => (board B).X) (order_gt_one o host) hv L.heights L.child L.size1
    (fees_volume L hm) hp hP (fun W _ => segment_accounting L W o (A) (3*δ) board (order_gt_one o host) host.deg (widen host h).pos h hs hm)

end AKSChecks.Ports
end
