import RootProduct

/- The two estimates refer to the identical sum over legal labelings,
with common edge indices and reciprocal gains. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Messages.Realizes
open Data Data.TreeTypes Eliminate Routes Kernels
variable {V E T : Type*} [Fintype V] [Fintype E] [DecidableEq V] {n k : ℕ}
 {d : Data (Fin n) T} {t : d.TreeTypes} {l : Layout V E} {q : Eliminate.Tree V}
 (a : Realizes q l t) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
 {δ C D : ℝ} (host : Host G k δ C D)

def commonConstant (C : ℝ) := max (firstConstant C) ((1024:ℝ)^2 * Real.exp 48)

theorem common_pos (C : ℝ) : 0 < commonConstant C :=
  lt_of_lt_of_le (by positivity : 0 < (1024:ℝ)^2 * Real.exp 48) (le_max_right _ _)

omit [Fintype E] in
theorem normalized_nonneg (hu : ∀ j, d.u j = Profile.smooth a.support a.count j / n)
    (i : ℤ) : 0 ≤ d.u i := by
  rw [hu,← a.same_counts]
  exact div_nonneg (Profile.smooth_bounds _ (fun _ _ => Nat.cast_nonneg _) _).1 (Nat.cast_nonneg _)

include host in
theorem both_products {Z J : Finset ℤ} {H : ℕ} (cov : t.Covers Z J H)
    (hv : 2 ≤ Fintype.card V) (hs : a.mass ≤ n) (hm : a.mass ≤ 2*Fintype.card E)
    (hw : d.W = W G k) (hd : d.δ = 3*δ) (h1 : d.δ ≤ 1)
    (hu : ∀ j, d.u j = Profile.smooth a.support a.count j / n)
    (deg : V × ℤ → ℕ) (hg : ∀ i, (Positions.block (index l) i).card ≤ deg i) :
    let base := n * (commonConstant C)^(Fintype.card E) * majorant l deg
    ‖l.legalSum univ a.raw‖ ≤ base * gammaProduct d l ∧
    ‖l.legalSum univ a.raw‖ ≤ base * gains d l := by
  have hk := host.deg
  have hd0 := host.pos
  have hpos : 0 < d.δ := by rw [hd]; positivity
  have hspec : 2*((δ*k / k)^2 + (1/(n:ℝ))^2) ≤ d.δ^2 := by
    rw [mul_div_cancel_right₀ _ (by positivity : (k:ℝ) ≠ 0),hd]
    have hb := pow_le_pow_left₀ (constant_bounds host.npos).1 (holding host ⟨0,host.npos⟩) 2
    nlinarith
  have first := a.first_full host hv hs hm hw hd h1 hu deg hg
  have second := regular_graph G a cov host.npos hk host.reg hw host.spec hpos h1 hspec hu deg hg hm
  have hp : 0 ≤ majorant l deg := prod_nonneg fun _ _ => Nat.cast_nonneg _
  have cmp (b : ℝ) (hb : 0 ≤ b) (hle : b ≤ commonConstant C) :
      n * b^(Fintype.card E) * majorant l deg ≤ n * (commonConstant C)^(Fintype.card E) * majorant l deg :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hb hle _) (Nat.cast_nonneg _)) hp
  have hγ : 0 ≤ gammaProduct d l :=
    prod_nonneg fun i _ => hpos.le.trans (gamma_bounds hpos h1 (a.normalized_nonneg hu _) _).1
  have ht : 0 ≤ gains d l :=
    prod_nonneg fun i _ => hpos.le.trans (tau_bounds hpos h1 (a.normalized_nonneg hu _) _).1
  exact ⟨first.trans (mul_le_mul_of_nonneg_right
    (cmp _ (by unfold firstConstant; positivity) (le_max_left _ _)) hγ),
    second.trans (mul_le_mul_of_nonneg_right (cmp _ (by positivity) (le_max_right _ _)) ht)⟩

include host in
theorem layered_bound {Z J : Finset ℤ} {H : ℕ} (cov : t.Covers Z J H)
    (hv : 2 ≤ Fintype.card V) (hs : a.mass ≤ n) (hm : a.mass ≤ 2*Fintype.card E)
    (hw : d.W = W G k) (hd : d.δ = 3*δ) (h1 : d.δ ≤ 1)
    (hu : ∀ j, d.u j = Profile.smooth a.support a.count j / n)
    (deg : V × ℤ → ℕ) (hg : ∀ i, (Positions.block (index l) i).card ≤ deg i) :
    ‖l.legalSum univ a.raw‖ ≤
      n * (commonConstant C * Real.sqrt d.δ)^(Fintype.card E) * majorant l deg := by
  have hδ : 0 < d.δ := hd.symm ▸ mul_pos (by norm_num) host.pos
  obtain ⟨first,second⟩ := a.both_products host cov hv hs hm hw hd h1 hu deg hg
  have hp : 0 ≤ majorant l deg := prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hc := common_pos C
  have h := combine_estimates (univ : Finset E)
    (fun i => gamma d.δ (d.u (l.layer i)) (l.height i))
    (fun i => tau d.δ (d.u (l.layer i)) (l.height i)) (norm_nonneg _) (by positivity)
    hδ.le first second (fun i _ => (tau_bounds hδ h1 (a.normalized_nonneg hu _) _).2.2)
  rw [card_univ] at h
  exact h.trans_eq (by rw [mul_pow]; ring)

end AKSChecks.Messages.Realizes
end
