import Polar
import Mathlib.RingTheory.RootsOfUnity.Complex

/- Section 2. A finite quadrature proof. For q(X)=(1+X/2)^2 p(X),
the average of q(z)/z over sufficiently many equally spaced points
on the circle extracts q₁=p₀+p₁. The norm of the averaging kernel
has mean 1/R+R/4. -/
open Finset Polynomial
open scoped ComplexConjugate
noncomputable section
namespace AKSChecks.Coefficient

def sample (R : ℝ) (ζ : ℂ) (i : ℕ) := (R:ℂ) * ζ^i
def weighted (p : ℂ[X]) := p + C (1/4:ℂ) * X * (X*p) + X*p
def Λ (p : ℂ[X]) := p.eval 0 + (derivative p).eval 0

theorem weighted_coeff (p : ℂ[X]) : (weighted p).coeff 1 = Λ p := by
  rw [weighted,Λ,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,
    coeff_derivative,mul_assoc,coeff_add,coeff_add,coeff_C_mul]
  simp [coeff_X_mul,coeff_X_mul_zero,add_comm]

theorem weighted_eval (p : ℂ[X]) (z : ℂ) :
    (weighted p).eval z = (1+z/2)^2 * p.eval z := by
  simp only [weighted,eval_add,eval_mul,eval_X,eval_C]
  ring

variable {ζ : ℂ} {N : ℕ} {R : ℝ}

theorem sample_norm (hz : IsPrimitiveRoot ζ N) (hn : 1 < N) (hr : 0 < R) (i : ℕ) :
    ‖sample R ζ i‖ = R := by
  rw [sample,norm_mul,Complex.norm_of_nonneg hr.le,norm_pow,hz.norm'_eq_one (by omega),
    one_pow,mul_one]

theorem inverse_sum (hz : IsPrimitiveRoot ζ N) (hn : 1 < N) (R : ℝ) :
    ∑ i ∈ range N, (sample R ζ i)⁻¹ = 0 := by
  have he (i : ℕ) : (sample R ζ i)⁻¹ = (R:ℂ)⁻¹ * conj (ζ^i) := by
    rw [sample,mul_inv,Complex.inv_eq_conj (z := ζ^i) (by rw [norm_pow,hz.norm'_eq_one (by omega),one_pow])]
  simp_rw [he]
  rw [← mul_sum,← map_sum,hz.geom_sum_eq_zero hn,map_zero,mul_zero]

theorem positive_sum (hz : IsPrimitiveRoot ζ N) (R : ℝ) {k : ℕ} (hk : 0 < k) (hlt : k < N) :
    ∑ i ∈ range N, (sample R ζ i)^k = 0 := by
  have he (i : ℕ) : (sample R ζ i)^k = (R:ℂ)^k * (ζ^k)^i := by
    rw [sample,mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
  simp_rw [he]
  rw [← mul_sum,geom_sum_eq (hz.pow_ne_one_of_pos_of_lt hk hlt),← pow_mul,
    Nat.mul_comm k N,pow_mul,hz.pow_eq_one,one_pow,sub_self,zero_div,mul_zero]

theorem coefficient_average (p : ℂ[X]) (hz : IsPrimitiveRoot ζ N)
    (hn : 1 < N) (hp : p.natDegree < N) (hr : 0 < R) :
    ∑ i ∈ range N, p.eval (sample R ζ i) / sample R ζ i = (N:ℂ) * p.coeff 1 := by
  simp_rw [eval_eq_sum_range' hp, sum_div]
  rw [sum_comm,sum_eq_single_of_mem 1 (mem_range.mpr hn)]
  · have hc (i : ℕ) : sample R ζ i ≠ 0 := norm_pos_iff.mp ((sample_norm hz hn hr i).symm ▸ hr)
    simp only [pow_one,mul_div_cancel_right₀ _ (hc _),sum_const,card_range,nsmul_eq_mul]
  · intro k hk hne
    cases k with
    | zero =>
      simp only [pow_zero,mul_one,div_eq_mul_inv,← mul_sum,inverse_sum hz hn R,mul_zero]
    | succ k =>
      have h0 : 0 < k := by omega
      have hl : k < N := by have := mem_range.mp hk; omega
      have he (i : ℕ) : p.coeff (k+1) * (sample R ζ i)^(k+1) / sample R ζ i =
          p.coeff (k+1) * (sample R ζ i)^k := by
        have hc : sample R ζ i ≠ 0 := by apply norm_pos_iff.mp; rw [sample_norm hz hn hr]; exact hr
        rw [pow_succ,← mul_assoc,mul_div_cancel_right₀ _ hc]
      simp_rw [he]
      rw [← mul_sum,positive_sum hz R h0 hl,mul_zero]

theorem kernel_norm {z : ℂ} (hz : ‖z‖ = R) :
    ‖1+z/2‖^2 = 1 + R^2/4 + z.re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_one,
    Complex.normSq_eq_norm_sq, norm_div, hz,one_mul,Complex.conj_re,Complex.div_ofNat_re]
  norm_num
  ring

theorem kernel_mass (hz : IsPrimitiveRoot ζ N) (hn : 1 < N) (hr : 0 < R) :
    ∑ i ∈ range N, ‖1 + sample R ζ i / 2‖^2 = N * (1 + R^2/4) := by
  have he := positive_sum hz R (by norm_num : 0 < 1) hn
  simp only [pow_one] at he
  simp_rw [fun i => kernel_norm (sample_norm hz hn hr i)]
  rw [sum_add_distrib, ← Complex.re_sum, he, Complex.zero_re, add_zero, sum_const,
    card_range,nsmul_eq_mul]

theorem choose_point (p : ℂ[X]) (hr : 0 < R) :
    ∃ z : ℂ, ‖z‖ = R ∧ ‖Λ p‖ ≤ (1/R+R/4) * ‖p.eval z‖ := by
  let N := (weighted p).natDegree + 2
  have hn : 1 < N := by unfold N; omega
  have hp : (weighted p).natDegree < N := by unfold N; omega
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  let ζ := Complex.exp (2*(Real.pi:ℂ)*Complex.I / N)
  have hz : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp _ (by omega)
  have he := coefficient_average (weighted p) hz hn hp hr
  rw [weighted_coeff] at he
  obtain ⟨j,_,hj⟩ := exists_max_image (range N) (fun i => ‖p.eval (sample R ζ i)‖)
    ⟨1,mem_range.mpr hn⟩
  let M := ‖p.eval (sample R ζ j)‖
  refine ⟨sample R ζ j,sample_norm hz hn hr j,?_⟩
  apply le_of_mul_le_mul_left _ hn0
  calc
    (N:ℝ)*‖Λ p‖ = ‖(N:ℂ)*Λ p‖ := by rw [norm_mul,Complex.norm_natCast]
    _ = ‖∑ i ∈ range N, (weighted p).eval (sample R ζ i) / sample R ζ i‖ :=
      congrArg norm he.symm
    _ ≤ ∑ i ∈ range N, ‖(weighted p).eval (sample R ζ i) / sample R ζ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range N, ‖1+sample R ζ i/2‖^2*(M/R) := by
      apply sum_le_sum
      intro i hi
      rw [weighted_eval, norm_div,norm_mul,norm_pow,sample_norm hz hn hr, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hj i hi) hr.le) (sq_nonneg _)
    _ = (N:ℝ)*((1/R+R/4)*M) := by rw [←sum_mul, kernel_mass hz hn hr]; field_simp; ring

theorem coefficient_bound (p : ℂ[X]) (hr : 0 < R) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = R → ‖p.eval z‖ ≤ M) :
    ‖Λ p‖ ≤ (1/R+R/4)*M := by
  obtain ⟨z,hz,h⟩ := choose_point p hr
  exact h.trans (mul_le_mul_of_nonneg_left (hM z hz) (by positivity))

variable {A I : Type*} [DecidableEq I]

def legal (s : Finset I) (e : I → A → ℕ) (a : A) : Prop := ∀ i ∈ s, e i a ≤ 1

instance (s : Finset I) (e : I → A → ℕ) (a : A) : Decidable (legal s e a) := by
  unfold legal
  infer_instance

def sieve (F : Finset A) (s : Finset I) (e : I → A → ℕ) (c : A → ℂ) :=
  ∑ a ∈ F, if legal s e a then c a else 0

def freeze (F : Finset A) (s : Finset I) (e : I → A → ℕ) (c : A → ℂ) (i : I) : ℂ[X] :=
  ∑ a ∈ F, monomial (e i a) (if legal s e a then c a else 0)

theorem peel (F : Finset A) (s : Finset I) (e : I → A → ℕ) (c : A → ℂ) (i : I) :
    Λ (freeze F s e c i) = sieve F (insert i s) e c := by
  simp only [Λ, ← coeff_zero_eq_eval_zero,coeff_derivative,zero_add,Nat.cast_zero,Nat.cast_one,mul_one,
    freeze,finset_sum_coeff,← sum_add_distrib,sieve]
  apply sum_congr rfl
  intro a _
  have h : legal (insert i s) e a ↔ e i a ≤ 1 ∧ legal s e a := by
    simp [legal]
  by_cases h₀ : e i a = 0
  · simp [h,h₀,coeff_monomial]
  by_cases h₁ : e i a = 1
  · simp [h,h₁,coeff_monomial]
  have hn : ¬e i a ≤ 1 := by omega
  simp [h,hn,coeff_monomial,h₀,h₁,Ne.symm h₀,Ne.symm h₁]

omit [DecidableEq I] in
theorem freeze_eval (F : Finset A) (s : Finset I) (e : I → A → ℕ) (c : A → ℂ) (i : I) (z : ℂ) :
    (freeze F s e c i).eval z = sieve F s e (fun a => c a * z^e i a) := by
  rw [freeze,eval_finset_sum,sieve]
  apply sum_congr rfl
  intro a _
  rw [eval_monomial]
  split <;> simp

/-- The radius of variable i may depend on all lower ranks. Variables
at the same rank can be fixed in arbitrary order. -/
theorem adaptive (F : Finset A) (e : I → A → ℕ) (rank : I → ℕ)
    (radius : I → (I → ℂ) → ℝ) (pos : ∀ i v, 0 < radius i v)
    (past : ∀ i u v, (∀ j, rank j < rank i → u j = v j) → radius i u = radius i v)
    (s : Finset I) (c : A → ℂ) (u : I → ℂ) :
    ∃ v : I → ℂ, (∀ j ∉ s, v j = u j) ∧ (∀ j ∈ s, ‖v j‖ = radius j v) ∧
      ‖sieve F s e c‖ ≤ (∏ i ∈ s, (1 / radius i v + radius i v / 4)) *
        ‖∑ a ∈ F, c a * ∏ i ∈ s, v i ^ e i a‖ := by
  induction s using Finset.strongInductionOn generalizing c u with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · subst s
      exact ⟨u,by simp [sieve,legal]⟩
    obtain ⟨i,hi,hmin⟩ := exists_min_image s rank h
    obtain ⟨z,hz,hle⟩ := choose_point (freeze F (s.erase i) e c i) (pos i u)
    rw [peel,insert_erase hi,freeze_eval] at hle
    obtain ⟨v,ho,hr,hv⟩ := ih (s.erase i) (erase_ssubset hi)
      (fun a => c a * z ^ e i a) (Function.update u i z)
    have eq (j : I) (hj : j ∉ s) : v j = u j := by
      rw [ho _ (fun he => hj (mem_of_mem_erase he)),Function.update_of_ne]
      rintro rfl
      exact hj hi
    have vi : v i = z := by rw [ho _ (by simp),Function.update_self]
    have ri : radius i u = radius i v := by
      apply past
      intro j hj
      exact (eq j (fun hjs => (not_le_of_gt hj) (hmin j hjs))).symm
    refine ⟨v,eq,?_,?_⟩
    · intro j hj
      by_cases hji : j = i
      · subst j
        rw [vi,hz,ri]
      exact hr _ (mem_erase.mpr ⟨hji,hj⟩)
    · rw [ri] at hle
      apply hle.trans
      rw [← mul_prod_erase _ _ hi,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by have := pos i v; positivity)
      convert hv using 3
      apply sum_congr rfl
      intro a _
      rw [← mul_prod_erase _ (fun j => v j ^ e j a) hi,vi,mul_assoc]

end AKSChecks.Coefficient
end
