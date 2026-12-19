import Bridge
import Transfer

/- Quantifiers and constants in the final implication. This is a
conditional reduction. The two hypotheses on host and layered trees
are not declarations or axioms supplying proofs of those hypotheses. -/
open Finset
noncomputable section
namespace AKSChecks.Reduction
open Trees Sampling

variable {n : ℕ} {E : Edges n}

/-- One finite family of layered trees for a fixed edge set F.
The terms are indexed by natural numbers solely to enumerate the family. -/
structure LayerSum (F : Edges n) where
  indices : Finset ℕ
  value : ℕ → ℝ
  layerMass : ℕ → (Fin n × Fin n) → ℝ
  heightIndex : ℕ → (Fin n × Fin n) → ℕ

namespace LayerSum
variable {F : Edges n} (L : LayerSum F)

def γ (δ : ℝ) (i : ℕ) (e : Fin n × Fin n) :=
  gamma δ (L.layerMass i e) (L.heightIndex i e)
def τ (δ : ℝ) (i : ℕ) (e : Fin n × Fin n) :=
  tau δ (L.layerMass i e) (L.heightIndex i e)

structure Bounds (q : ℕ) (D A B δ : ℝ) (K : ℂ) : Prop where
  qpos : 0 < q
  nonneg : 0 ≤ D
  terms : (L.indices.card : ℝ) ≤ (q.factorial:ℝ) * A^F.card
  represents : ‖K‖ ≤ (∑ i ∈ L.indices, |L.value i|) / (n:ℝ)^q
  mass0 : ∀ i ∈ L.indices, ∀ e ∈ F, 0 ≤ L.layerMass i e
  first : ∀ i ∈ L.indices, |L.value i| ≤
    (n * B^F.card * D) * ∏ e ∈ F, L.γ δ i e
  second : ∀ i ∈ L.indices, |L.value i| ≤
    (n * B^F.card * D) * ∏ e ∈ F, L.τ δ i e

variable {L} {q : ℕ} {D A B δ : ℝ} {K : ℂ}
theorem cumulant (hn : 0 < n) (hb : 0 ≤ B) (hd : 0 < δ) (h1 : δ ≤ 1)
    (h : L.Bounds q D A B δ K) :
    ‖K‖ ≤ ((q.factorial:ℝ) / (n:ℝ)^(q-1)) * ((A*B*Real.sqrt δ)^F.card * D) := by
  have hD := h.nonneg
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have each (i : ℕ) (hi : i ∈ L.indices) :
      |L.value i| ≤ (n * B^F.card * D) * (Real.sqrt δ)^F.card :=
    combine_estimates F (L.γ δ i) (L.τ δ i) (abs_nonneg _) (by positivity) hd.le
      (h.first i hi) (h.second i hi) (fun e he => (tau_bounds hd h1 (h.mass0 i hi e he) _).2.2)
  apply h.represents.trans
  apply (div_le_div_of_nonneg_right (sum_le_sum each) (by positivity : 0 ≤ (n:ℝ)^q)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h.terms (by positivity))
    (by positivity : 0 ≤ (n:ℝ)^q)).trans
  have he : (n:ℝ)^q = (n:ℝ)^(q-1) * n := by
    rw [← pow_succ, Nat.sub_add_cancel h.qpos]
  rw [he,mul_pow,mul_pow]
  apply le_of_eq
  field_simp
  ring
end LayerSum

def overhead := 2 * (Real.exp 1 * 5)^2
def threshold (B C₀ : ℝ) := (40 * overhead * B)^4 * C₀^2

theorem parameter_small {B C₀ d Δ : ℝ} (hb : 0 ≤ B) (hc : 0 < C₀) (hd : 0 < d)
    (hΔ : 0 ≤ Δ) (h : threshold B C₀ * Δ^4 ≤ d) :
    Components.scale (B * Real.sqrt (C₀ / Real.sqrt d)) * (8*Δ) ≤ 1/5 := by
  let c := 40 * overhead * B * Δ
  have hc0 : 0 ≤ c := by unfold c overhead; positivity
  have he : (c^2 * C₀)^2 ≤ d := by
    unfold c
    apply le_trans _ h
    unfold threshold
    exact le_of_eq (by ring)
  have hlo := (Real.le_sqrt (by positivity : 0 ≤ c^2 * C₀) hd.le).mpr he
  have hsq : (c * Real.sqrt (C₀ / Real.sqrt d))^2 ≤ 1 := by
    rw [mul_pow,Real.sq_sqrt (by positivity),← mul_div_assoc]
    exact (div_le_one (by positivity)).mpr hlo
  have hs := (sq_le_sq₀ (by positivity : 0 ≤ c * Real.sqrt (C₀ / Real.sqrt d))
    (by norm_num : (0:ℝ)≤1)).mp (by simpa using hsq)
  unfold c overhead at hs
  unfold Components.scale
  linarith

theorem round_parameter {A : ℝ} (ha : 1 ≤ A) {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    A * (Δ:ℝ)^4 ≤ (⌈A * (Δ:ℝ)^4⌉₊:ℝ) ∧
    (⌈A * (Δ:ℝ)^4⌉₊:ℝ) ≤ (A+1)*(Δ:ℝ)^4 := by
  have h1 : (1:ℝ) ≤ Δ := by exact_mod_cast (show 1 ≤ Δ by omega)
  have hp := one_le_pow₀ h1 (n := 4)
  have h0 : 0 < A := by linarith
  exact ⟨Nat.le_ceil _,by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ A * (Δ:ℝ)^4)]⟩

theorem spectral_mono (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hs : spectral G a) : spectral G b := by
  intro f hf
  exact (hs f hf).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab 2)
    (sum_nonneg fun i _ => sq_nonneg _))

/-- Abstract host property for the conditional reduction. The final
argument uses the concrete girth, spectral and cycle bounds in HostLemma. -/
def HostExists (Good : ∀ n : ℕ, ℕ → SimpleGraph (Fin n) → ℕ → Prop) (D₀ : ℕ) : Prop :=
  ∀ n D d : ℕ, D₀ ≤ D → 0 < d →
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsRegularOfDegree d → spectral G ((d:ℝ)/(100*D)) →
    ∃ (H : SimpleGraph (Fin n)) (k : ℕ), 0 < k ∧ H ≤ G ∧ Good n D H k

def TreeEstimates (Good : ∀ n : ℕ, ℕ → SimpleGraph (Fin n) → ℕ → Prop)
    (A B C₀ : ℝ) : Prop :=
  ∀ n D k : ℕ, 0 < D → 0 < k →
  ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
  Good n D H k → ∀ Δ : ℕ, 2 ≤ Δ →
  ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
  T.IsTree → (∀ x, T.degree x ≤ Δ) →
  ∃ (c : Components (edges T)) (K : Edges n → ℂ),
    c.Ordered (8*Δ) ∧
    (∀ F ∈ (edges T).powerset, moment H k F = partitionSum (edges T) K F) ∧
    ∀ F ∈ (edges T).powerset, F.Nonempty →
    ∃ L : LayerSum F, L.Bounds (c.pieces F).card (∏ a ∈ c.pieces F, c.weight a)
      A B (C₀ / Real.sqrt D) (K F)

theorem conditional_reduction
    (Good : ∀ n : ℕ, ℕ → SimpleGraph (Fin n) → ℕ → Prop) (D₀ : ℕ)
    {A B C₀ : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 < C₀)
    (host : HostExists Good D₀) (trees : TreeEstimates Good A B C₀) :
    MainStatement := by
  classical
  let a := max (max 1 (D₀:ℝ)) (max (C₀^2) (threshold (A*B) C₀))
  have ha1 : 1 ≤ a := le_trans (le_max_left _ _) (le_max_left _ _)
  have hD₀ : (D₀:ℝ) ≤ a := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc' : C₀^2 ≤ a := le_trans (le_max_left _ _) (le_max_right _ _)
  have ht' : threshold (A*B) C₀ ≤ a := le_trans (le_max_right _ _) (le_max_right _ _)
  have ha0 : 0 < a := by linarith
  refine ⟨100*(a+1),by positivity,?_⟩
  intro Δ hΔ n d hd G idec reg spec T tdec tree deg
  let D := ⌈a * (Δ:ℝ)^4⌉₊
  have hd1 : (1:ℝ) ≤ Δ := by exact_mod_cast (show 1 ≤ Δ by omega)
  obtain ⟨hlo,hhi⟩ := round_parameter ha1 hΔ
  have haD : a ≤ (D:ℝ) :=
    (le_mul_of_one_le_right ha0.le (one_le_pow₀ hd1)).trans hlo
  have hD : D₀ ≤ D := by exact_mod_cast hD₀.trans haD
  have hDpos : (0:ℝ) < D := ha0.trans_le haD
  have hDnat : 0 < D := by exact_mod_cast hDpos
  have hspec : spectral G ((d:ℝ) / (100*D)) := by
    apply spectral_mono G (by positivity : 0 ≤ (d:ℝ) / (100*(a+1)*(Δ:ℝ)^4)) _ spec
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hhi (by norm_num))
  obtain ⟨H,k,hk,hsub,good⟩ := host n D d hD hd G reg hspec
  obtain ⟨c,K,ordered,part,hL⟩ := trees n D k hDnat hk H good Δ hΔ T tree deg
  have hdelt : 0 < C₀ / Real.sqrt D := by positivity
  have hdelt1 : C₀ / Real.sqrt D ≤ 1 :=
    (div_le_one (by positivity)).mpr ((Real.le_sqrt hc.le hDpos.le).mpr (hc'.trans haD))
  have hsmall := parameter_small (mul_nonneg ha hb) hc hDpos
    (Nat.cast_nonneg Δ) ((mul_le_mul_of_nonneg_right ht' (by positivity)).trans hlo)
  apply embedding_from_cumulants T G H tree hk hsub c (by positivity) (by positivity) hsmall ordered _ part
  intro F hF hne
  obtain ⟨L,hbounds⟩ := hL F hF hne
  obtain ⟨x⟩ := tree.isConnected.nonempty
  exact LayerSum.cumulant (Nat.zero_lt_of_lt x.isLt) hb hdelt hdelt1 hbounds

end AKSChecks.Reduction
end
