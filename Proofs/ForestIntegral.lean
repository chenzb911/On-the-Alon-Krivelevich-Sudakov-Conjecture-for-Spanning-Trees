import SingletonIntegral
import Sampling

/- Equation (1). The incident vertices of each edge set are injected
first. Each of the remaining vertices contributes one power of s. -/
open Finset MeasureTheory
noncomputable section
namespace AKSChecks.Sampling
open Singletons
variable {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (d : ℕ)

def singletons (E : Edges n) (s : ℝ) : ℂ :=
  ∑ F ∈ E.powerset, (s:ℂ)^(n-(vertices F).card) * moment H d F

def density (E : Edges n) (t : ℝ) : ℝ :=
  Real.exp (-t) * (singletons H d E (t/n)).re

theorem density_expand (E : Edges n) (t : ℝ) :
    density H d E t = ∑ F ∈ E.powerset,
      (Real.exp (-t) * t^(n-(vertices F).card)) *
        ((moment H d F).re / (n:ℝ)^(n-(vertices F).card)) := by
  rw [density, singletons, Complex.re_sum, mul_sum]
  refine sum_congr rfl fun F _ => ?_
  rw [← Complex.ofReal_pow, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im, div_pow]
  ring

theorem density_integrable (E : Edges n) :
    IntegrableOn (density H d E) (Set.Ioi 0) := by
  rw [show density H d E = _ from funext (density_expand H d E)]
  exact integrable_finset_sum _ fun F _ => (integrable_monomial _).mul_const _

theorem average_scaled (F : Edges n) (hn : 0 < n) :
    (∑ σ : Equiv.Perm (Fin n), ∏ e ∈ F, (1:ℂ)*n*W H d (σ e.1) (σ e.2)) / (n:ℂ)^n =
    ((n-(vertices F).card).factorial:ℂ) *
      (moment H d F / (n:ℂ)^(n-(vertices F).card)) := by
  have eq := average_term H d F 1 hn
  rw [one_pow,one_mul (moment H d F),α] at eq
  have hf : (n.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf' : ((n-(vertices F).card).factorial:ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp : (n:ℂ)^n = (n:ℂ)^(vertices F).card * (n:ℂ)^(n-(vertices F).card) := by
    rw [← pow_add, Nat.add_sub_of_le (show (vertices F).card ≤ n by simpa using card_le_univ (vertices F))]
  rw [(div_eq_iff hf).mp eq,hp]
  field_simp
  ring

theorem integral_identity (E : Edges n) (hn : 0 < n) :
    (∫ t in Set.Ioi 0, density H d E t) =
    ((Z H d E 1 * n.factorial) / (n:ℂ)^n).re := by
  simp_rw [density_expand]
  rw [integral_finset_sum _ (fun F _ => (integrable_monomial _).mul_const _)]
  rw [Z, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  simp_rw [prod_one_add]
  rw [sum_comm, sum_div, Complex.re_sum]
  apply sum_congr rfl
  intro F _
  rw [integral_mul_const, factorial_integral, average_scaled H d F hn,
    Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  simp only [← Nat.cast_pow, Complex.div_natCast_re]

theorem integral_count (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (ht : T.IsTree) (hd : 0 < d) :
    (∫ t in Set.Ioi 0, density H d (Trees.edges T) t) =
      ((copies H (Trees.edges T)).card:ℝ) / (n*d^(n-1:ℕ)) := by
  obtain ⟨x⟩ := ht.isConnected.nonempty
  have hn := Nat.zero_lt_of_lt x.isLt
  rw [integral_identity _ _ _ hn, Trees.tree_count T H ht hd]
  have hp : (n:ℂ)^n = (n:ℂ)^(n-1) * n := by rw [← pow_succ,Nat.sub_add_cancel hn]
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hf : (n.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← Complex.ofReal_re (((copies H (Trees.edges T)).card:ℝ) / (n*d^(n-1:ℕ)))]
  congr 1
  push_cast
  rw [hp,div_pow]
  field_simp
  ring

end AKSChecks.Sampling
end
