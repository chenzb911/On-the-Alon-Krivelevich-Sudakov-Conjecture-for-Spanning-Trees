import Options

open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports.Scene
open Geometry Geometry.Rooting Paired Paired.Fork Profile
variable {V : Type*} [DecidableEq V] [Fintype V] {n d : ℕ} {c : Scene V n d}
variable (M : c.Board) {B : Finset V} {j : ℤ} {h : Hist V n d}
  {a : Action V n d} {p : Partner V}

theorem Offer.fixed_of_zero (ho : c.Offer h a p) (hz : c.len p = 0) :
    ∃ x k, p = .fixed x k := by
  cases ho with
  | fixed => exact ⟨_,_,rfl⟩
  | pair _ hx => exact (hx.length.ne' hz).elim

theorem Offer.length_le (ho : c.Offer h a p) :
    (c.partOf (c.first h)).card + c.len p ≤ h.1.card := by
  cases ho with
  | fixed hy =>
    simp only [len,add_zero,hy.path]
    exact card_le_card (filter_subset _ _)
  | pair hy hx _ hd =>
    rw [len,← card_union_of_disjoint hd.symm,hx.path,hy.path]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

theorem Sound.offered (ha : c.Sound) (hh : h ∈ c.members B j) (l : ℕ) (u : (M B).X) :
    (∑ a ∈ c.choices l h, (c.startOf (M B).view (c.partner h a)).target
      (c.tierOf (c.partner h a)-j).natAbs u) ≤ (pool M).U B j u := by
  obtain ⟨hS,hs,hB,_⟩ := mem_filter.mp hh
  have hr := ha.ready hS
  let A := c.choices l h
  have opts (a : Action V n d) (hm : a ∈ A) : c.Offer h a (c.partner h a) :=
    hr.offer hs (mem_filter.mp hm).1
  by_cases he : (c.partOf (c.first h)).card = l+1
  · have fixed (a : Action V n d) (hm : a ∈ A) :
        c.partner h a = .fixed (c.otherIdx h a) (c.tierOf (c.partner h a)) := by
      have hl := (show (c.partOf (c.first h)).card + c.len (c.partner h a) = l+1 from
        (mem_filter.mp hm).2)
      obtain ⟨x,k,hk⟩ := (opts a hm).fixed_of_zero (by omega)
      simp [otherIdx,hk,tierOf]
    have ho := fixed_counts (j := j) M ha hr hB A (fun a hm => by
      rw [← fixed a hm]; exact opts a hm)
    apply le_trans _ (Targets.Family.dominates ho (ha.pool_pos M) u)
    refine le_of_eq (sum_congr rfl fun a hm => ?_)
    change _ = (Start.fixed (label M B (c.otherIdx h a))).target
      (c.tierOf (c.partner h a)-j).natAbs u
    rw [fixed a hm,startOf,tierOf]
    rfl
  · have real (a : Action V n d) (hm : a ∈ A) : c.partner h a = .path (c.otherIdx h a) := by
      have hl := (show (c.partOf (c.first h)).card + c.len (c.partner h a) = l+1 from
        (mem_filter.mp hm).2)
      unfold otherIdx
      cases eq : c.partner h a with
      | path => rfl
      | fixed => rw [eq,len,add_zero] at hl; exact (he hl).elim
    apply le_trans _ (path_options (j := j) M ha hr hB A (fun a hm => by
      rw [← real a hm]; exact opts a hm) u)
    refine le_of_eq (sum_congr rfl fun a hm => ?_)
    rw [real a hm,startOf,tierOf]

theorem rate_shift (c : Scene V n d) (j k : ℤ) :
    c.rate j ≤ 2^(k-j).natAbs * c.rate k := by
  unfold rate
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (smooth_shift _ (fun _ _ => Nat.cast_nonneg _) _ _ _ le_rfl)
    (by positivity)

theorem rate_pos (ha : c.Sound) (hj : j ∈ tiers c.L.levels) : 0 < c.rate j := by
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hj
  have hh := density_lower (n := n) c.L.levels (fun _ => j) hx
  have hn := ha.hn
  exact lt_of_lt_of_le (by positivity : (0:ℝ) < 1/n) hh

theorem Offer.other_fits (ho : c.Offer h a p) (hr : c.Ready h) (ha : c.Sound)
    (occ : (pool M).Occupancy (edges c.L.q).card) (B : Finset V) :
    (c.startOf (M B).view p).Fits c.δ (c.rate (c.tierOf p)) := by
  cases ho with
  | @fixed x y k =>
    apply Start.fixed_fits
    rw [tierOf,← pool_u M]
    exact (div_le_one occ.hn).mpr (Targets.M_bounds occ _).2
  | pair _ hx => exact hx.fits _ hr ha

end AKSChecks.Ports.Scene
end
