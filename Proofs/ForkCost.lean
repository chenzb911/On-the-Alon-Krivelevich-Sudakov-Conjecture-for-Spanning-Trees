import Stem

/- Convert the conditional two-arm estimate to the exact fork action
of the exposure process, charging each edge of the stem only once. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports
open Routes Paired Paired.Seeds Geometry Geometry.Rooting
variable {V : Type*} [DecidableEq V] [Fintype V] (q : Eliminate.Tree V) (U : Finset V)
variable {n d : ℕ} (o : Fin n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (reg : Cover G d)
  {δ C D : ℝ} (host : Host G d δ C D) {t x y e : V} {R : Finset V}
  (γ : V → ℝ)

local notation "Q" => tree q U

def PathsPaid (n : ℕ) (δ : ℝ) : Prop :=
  (∀ i ∈ edges q, δ ≤ γ i ∧ γ i ≤ 1) ∧
    ∀ R ⊆ edges q, ∀ e ∈ (Q).front R, γ e < 1 → ∀ x ∈ (Q).below e,
      Real.sqrt (1/(n:ℝ)) ≤ ∏ i ∈ (Q).path R x, γ i

omit [Fintype V] in
theorem splitting {A B S : Finset V} (he : S = A ∩ B) :
    (∏ i ∈ S, γ i) * (∏ i ∈ A \ S, γ i) * (∏ i ∈ B \ S, γ i) = ∏ i ∈ A ∪ B, γ i ∧
    S.card + ((A \ S).card + (B \ S).card) = (A ∪ B).card := by
  have hs : S ⊆ A := he ▸ inter_subset_left
  have hb : B \ S = B \ A := by ext; simp [he]
  have hd : Disjoint A (B \ A) := disjoint_sdiff_self_right
  have hu : A ∪ (B \ A) = A ∪ B := by ext; simp
  rw [hb,← add_assoc,add_comm S.card,card_sdiff_add_card_eq_card hs,
    mul_comm (∏ i ∈ S, γ i),prod_sdiff hs,← prod_union hd,← card_union_of_disjoint hd,hu]
  exact ⟨rfl,rfl⟩

include host in
theorem branch_cost (w : V → Seed n d) (hR : R ⊆ edges q) (hc : (Q).Closed R)
    (he : e ∈ (Q).front R) (hg : γ e < 1) (hpay : PathsPaid q U γ n δ)
    (hx : x ∈ (Q).below e) (hy : y ∈ (Q).below e) :
    (∑ u, chance u * (if different reg (simulate q o U (frozen q R w u) x)
      (simulate q o U (frozen q R w u) y) then 1 else 0)) ≤
      Real.exp (Real.log (2*(72*C)) * ((Q).path R x ∪ (Q).path R y).card) *
        ∏ i ∈ (Q).path R x ∪ (Q).path R y, γ i := by
  obtain ⟨t,ht,hxt,hyt,heq⟩ := common_stem q U hR (in_rest he) hx hy
  obtain ⟨l,hl,hl',ex⟩ := tail_list (d := d) q U o hR hc ht ((q.move U).mem_group.mp hxt)
  obtain ⟨m,hm,hm',ey⟩ := tail_list (d := d) q U o hR hc ht ((q.move U).mem_group.mp hyt)
  have hd := separated_tails q U heq
  rw [← hl',← hm'] at hd
  have hd' : ∀ i ∈ l, i ∉ m := fun _ hi hj =>
    disjoint_left.mp hd (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hj)
  let S := (Q).path R t
  let A := (Q).path R x
  let B := (Q).path R y
  have hk : 0 < S.card := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,contains q U _⟩⟩
  have lo (i : V) (hi : i ∈ R) : 0 < γ i := host.pos.trans_le (hpay.1 _ (hR hi)).1
  have hs : 0 < ∏ i ∈ S, γ i := prod_pos fun i hi => lo i (mem_filter.mp hi).1
  have hs1 : ∏ i ∈ S, γ i ≤ 1 := prod_le_one (fun i hi => (lo i (mem_filter.mp hi).1).le)
    (fun i hi => (hpay.1 i (hR (mem_filter.mp hi).1)).2)
  have lower (X : Finset V) (hX : X ⊆ R) :
      δ^(X \ S).card ≤ ∏ i ∈ X \ S, γ i := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => host.pos.le)
      (fun i hi => (hpay.1 _ (hR (hX (mem_sdiff.mp hi).1))).1)
  have pay (z : V) (hz : z ∈ (Q).below e) (hzt : z ∈ (Q).below t) :
      Real.sqrt (1/(n:ℝ)) ≤ (∏ i ∈ S, γ i) * ∏ i ∈ (Q).path R z \ S, γ i := by
    rw [mul_comm,prod_sdiff (path_below q U R hzt)]
    exact hpay.2 R hR e he hg z hz
  have hlc : l.length = (A \ S).card := (List.toFinset_card_of_nodup hl).symm.trans (congrArg card hl')
  have hmc : m.length = (B \ S).card := (List.toFinset_card_of_nodup hm).symm.trans (congrArg card hm')
  have h₁ := lower A (filter_subset _ _)
  have h₂ := lower B (filter_subset _ _)
  rw [← hlc] at h₁
  rw [← hmc] at h₂
  have h := stem_bound q U o reg host w l m hl hm hd' hl' hm' ex ey S.card hk hs hs1 h₁ h₂
    (pay x hx hxt) (pay y hy hyt)
  obtain ⟨hprod,hcard⟩ := splitting γ heq
  have hC : 0 < 2*(72*C) := by linarith [host.large]
  rw [mul_comm (Real.log _),Real.exp_nat_mul,Real.exp_log hC,← hprod,← hcard]
  rw [hlc,hmc] at h
  exact h

end AKSChecks.Ports
end
