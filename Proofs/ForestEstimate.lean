import ForestTerms
import Reduction

/- Insert the concrete witness count and the common two-product bound
into the moment-cumulant reduction. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest
open Messages.Realizes Routes
variable {n k : ℕ} {E F : Edges n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {δ C D : ℝ}

/-- The witness identity, with a summand for every
retained choice of witnesses. In particular the coefficient is fixed. -/
def Represents (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (ρ : ℝ) (F : Edges n) (K : ℂ) : Prop :=
  ∃ R ∈ pieces F, ∃ (s : Finset (Choices F R)) (z : Choices F R → ℂ),
    (∀ i ∈ s, Term G k ρ F (z i)) ∧
    K = (-1:ℂ)^((pieces F).card-1) / (n:ℂ)^(pieces F).card * ∑ i ∈ s, z i

def factor (C : ℝ) := growth * commonConstant C

theorem factor_pos (C : ℝ) : 0 < factor C := by
  have hc := common_pos C
  unfold factor growth
  positivity

theorem estimate (host : Host G k δ C D) (h1 : 3*δ ≤ 1) (hf : F.Nonempty)
    {K : ℂ} (h : Represents G k (3*δ) F K) :
    ‖K‖ ≤ ((pieces F).card.factorial:ℝ) / (n:ℝ)^((pieces F).card-1) *
      ((factor C * Real.sqrt (3*δ))^F.card * ∏ A ∈ pieces F, weight A) := by
  obtain ⟨R,hr,s,z,terms,rfl⟩ := h
  have hn := host.npos
  have hc := common_pos C
  have hw : 0 ≤ weight F := prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hq := count_pos hf
  have hsum := (norm_sum_le s z).trans
    (sum_le_sum fun i hi => term_bound host h1 hf (terms i hi))
  rw [sum_const,nsmul_eq_mul] at hsum
  rw [weight_product, norm_mul,norm_div,norm_pow,norm_pow,norm_neg,norm_one,one_pow,
      Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left hsum (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (choices_bound hf hr s) (by positivity)) (by positivity)).trans
  have he : (n:ℝ)^(pieces F).card = (n:ℝ)^((pieces F).card-1) * n := by
    rw [← pow_succ,Nat.sub_add_cancel hq]
  rw [he,factor,mul_pow,mul_pow,mul_pow]
  apply le_of_eq
  field_simp
  ring

def Expansion (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (ρ : ℝ) (E : Edges n) :=
  ∀ F ∈ E.powerset, F.Nonempty → Represents G k ρ F (cumulant E (moment G k) F)

theorem cumulant_bound (host : Host G k δ C D) (h1 : 3*δ ≤ 1)
    (rep : Expansion G k (3*δ) E) :
    (system E).CumulantBound (cumulant E (moment G k)) (factor C * Real.sqrt (3*δ)) :=
  fun F hF hn => estimate host h1 hn (rep F hF hn)

theorem embeds {T H : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (tree : T.IsTree) (sub : G ≤ H) (host : Host G k δ C D) (h1 : 3*δ ≤ 1)
    {R : ℝ} (hr : 0 ≤ R)
    (small : Components.scale (factor C * Real.sqrt (3*δ)) * R ≤ 1/5)
    (ordered : (system (Trees.edges T)).Ordered R)
    (rep : Expansion G k (3*δ) (Trees.edges T)) : Trees.Embeds T H := by
  have hb := factor_pos C
  exact embedding_from_cumulants T H G tree host.deg sub (system _) (by positivity) hr small
    ordered (cumulant_bound host h1 rep) (forest_identity _ _ _)

end AKSChecks.Sampling.Forest
end
