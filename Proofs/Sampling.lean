import Trees
import Polar
import Polymer
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.CardEmbedding

/- Section 5. Sampling without replacement, formula F1. The moment
normalization n^(|F|-v) works for all edges and is n^(-q) on forests. -/
open Finset Polynomial
noncomputable section
namespace AKSChecks.Sampling
variable {n : ℕ}

def restrictTo (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : S ↪ Fin n :=
  ⟨fun i => σ i, fun _ _ h => Subtype.ext (σ.injective h)⟩

theorem extend (S : Finset (Fin n)) (ι : S ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), restrictTo S σ = ι := by
  classical
  let e := Equiv.ofInjective ι ι.injective
  refine ⟨e.extendSubtype,?_⟩
  apply Function.Embedding.ext
  intro x
  exact e.extendSubtype_apply_of_mem x x.2

theorem sum_perms (S : Finset (Fin n)) (f : (S ↪ Fin n) → ℂ) :
    (Fintype.card (S ↪ Fin n) : ℂ) * (∑ σ, f (restrictTo S σ)) =
    n.factorial * ∑ ι : S ↪ Fin n, f ι := by
  let act (σ : Equiv.Perm (Fin n)) := Equiv.embeddingCongr (Equiv.refl S) σ
  have trans (ι : S ↪ Fin n) : ∑ σ, f (act σ ι) = ∑ σ, f (restrictTo S σ) := by
    obtain ⟨τ,rfl⟩ := extend S ι
    exact Equiv.sum_comp (Equiv.mulRight τ) (fun σ => f (restrictTo S σ))
  calc
    _ = ∑ ι : S ↪ Fin n, ∑ σ, f (act σ ι) := by
      simp only [trans,sum_const,card_univ,nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      simp only [Equiv.sum_comp, sum_const, card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]

theorem uniform_restriction (S : Finset (Fin n)) (f : (S ↪ Fin n) → ℂ) :
    (∑ σ, f (restrictTo S σ)) / n.factorial =
      (∑ ι : S ↪ Fin n, f ι) / ((n.factorial:ℂ) / (n-S.card).factorial) := by
  have hs : S.card ≤ n := by simpa using card_le_univ S
  have h : (Fintype.card (S ↪ Fin n):ℂ) = n.factorial / ((n-S.card).factorial:ℂ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
      Nat.descFactorial_eq_div hs, Nat.cast_div_charZero (Nat.factorial_dvd_factorial (Nat.sub_le _ _))]
  have hn (k : ℕ) : (k.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  apply (div_eq_div_iff (hn _) (div_ne_zero (hn _) (hn _))).mpr
  rw [mul_comm, ← h, sum_perms, mul_comm]

abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

def vertices (F : Edges n) := F.image Prod.fst ∪ F.image Prod.snd
def fstV {F : Edges n} (e : F) : vertices F :=
  ⟨e.val.1,mem_union_left _ (mem_image_of_mem _ e.property)⟩
def sndV {F : Edges n} (e : F) : vertices F :=
  ⟨e.val.2,mem_union_right _ (mem_image_of_mem _ e.property)⟩

variable (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (d : ℕ)

def injWeight (F : Edges n) (ι : vertices F ↪ Fin n) :=
  ∏ e ∈ F.attach, W H d (ι (fstV e)) (ι (sndV e))

def moment (F : Edges n) :=
  (n:ℂ)^F.card / (n:ℂ)^(vertices F).card * ∑ ι, injWeight H d F ι

def forest (E : Edges n) (z : ℂ) : ℂ[X] :=
  ∑ F ∈ E.powerset, monomial (vertices F).card (z^F.card * moment H d F)

def α (n i : ℕ) : ℂ := (n:ℂ)^i / ((n.factorial:ℂ) / (n-i).factorial)

theorem moment_components (F : Edges n) {q : ℕ} (hn : 0 < n)
    (he : (vertices F).card = F.card + q) :
    moment H d F = (1/(n:ℂ)^q) * ∑ ι, injWeight H d F ι := by
  have h0 : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [moment, he, pow_add, ← div_div, div_self (pow_ne_zero _ h0)]

theorem forest_degree (E : Edges n) (z : ℂ) : (forest H d E z).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro F _
  exact (natDegree_monomial_le _).trans (by simpa using card_le_univ (vertices F))

theorem forest_eval (E : Edges n) (z t : ℂ) :
    (forest H d E z).eval t =
      ∑ F ∈ E.powerset, z^F.card * t^(vertices F).card * moment H d F := by
  rw [forest,eval_finset_sum]
  apply sum_congr rfl
  intro F _
  rw [eval_monomial]
  ring

theorem restrict_product (F : Edges n) (σ : Equiv.Perm (Fin n)) :
    injWeight H d F (restrictTo (vertices F) σ) =
    ∏ e ∈ F, W H d (σ e.1) (σ e.2) :=
  prod_attach F (fun e => W H d (σ e.1) (σ e.2))

theorem average_term (F : Edges n) (z : ℂ) (hn : 0 < n) :
    (∑ σ : Equiv.Perm (Fin n), ∏ e ∈ F, z * (n:ℂ) * W H d (σ e.1) (σ e.2)) /
      n.factorial = α n (vertices F).card * (z^F.card * moment H d F) := by
  have h0 : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [prod_mul_distrib, prod_const, ← restrict_product H d F, ← mul_sum]
  rw [mul_div_assoc, uniform_restriction (vertices F) (injWeight H d F), α, moment]
  have he : (n:ℂ) ^ (vertices F).card ≠ 0 := pow_ne_zero _ h0
  generalize (n:ℂ)^(vertices F).card = a at he ⊢
  have hf (k : ℕ) : (k.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_div_eq_mul_div, div_div_eq_mul_div]
  field_simp [hf]
  ring

theorem F1 (E : Edges n) (z : ℂ) (hn : 0 < n) :
    Z H d E z = ∑ i ∈ range (n+1), α n i * (forest H d E z).coeff i := by
  unfold Z
  simp_rw [prod_one_add]
  rw [sum_comm, sum_div]
  simp_rw [fun F => average_term H d F z hn]
  unfold forest
  simp only [finset_sum_coeff, mul_sum]
  rw [sum_comm (s := range (n+1))]
  apply sum_congr rfl
  intro F _
  have hmem : (vertices F).card ∈ range (n+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ (vertices F)))
  simp only [coeff_monomial, mul_ite, mul_zero, sum_ite_eq,if_pos hmem]


theorem lift_Z (E : Edges n) (z : ℂ) (hn : 0 < n)
    (hfree : ∀ t : ℂ, ‖t‖ ≤ 5 → (forest H d E z).eval t ≠ 0) : Z H d E z ≠ 0 := by
  rw [F1 H d E z hn]
  exact Polar.coefficient_lift n _ (forest_degree H d E z) hfree

/-- Equivalent formulation of the last transfer, after the expansion
in disjoint supports and the numerical bound in F2. -/
theorem nonvanishing (E : Edges n) (z : ℂ) (hn : 0 < n)
    (ρ : ℂ → Finset (Fin n) → ℂ)
    (expand : ∀ t : ℂ, ‖t‖ ≤ 5 → (forest H d E z).eval t = Polymer.Xi (ρ t) univ)
    (bound : ∀ t : ℂ, ‖t‖ ≤ 5 → ∀ x : Fin n,
      ∑ S ∈ Polymer.through univ x, ‖ρ t S‖ * Real.exp (S.card:ℝ) ≤ 1/2) :
    Z H d E z ≠ 0 := by
  apply lift_Z _ _ _ _ hn
  intro t ht
  rw [expand t ht]
  apply Polymer.subset_criterion
  intro x _
  exact (bound t ht x).trans (by linarith [Real.add_one_le_exp 1])

theorem embedding_of_support_bounds (T G : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (ht : T.IsTree) (hd : 0 < d) (hsub : H ≤ G)
    (ρ : ℂ → Finset (Fin n) → ℂ)
    (expand : ∀ t : ℂ, ‖t‖ ≤ 5 →
      (forest H d (Trees.edges T) 1).eval t = Polymer.Xi (ρ t) univ)
    (bound : ∀ t : ℂ, ‖t‖ ≤ 5 → ∀ x : Fin n,
      ∑ S ∈ Polymer.through univ x, ‖ρ t S‖ * Real.exp (S.card:ℝ) ≤ 1/2) :
    Trees.Embeds T G := by
  obtain ⟨x⟩ := ht.isConnected.nonempty
  exact Trees.tree_embedding T H G ht hd hsub
    (nonvanishing H d _ _ (Nat.zero_lt_of_lt x.isLt) ρ expand bound)
end AKSChecks.Sampling
end
