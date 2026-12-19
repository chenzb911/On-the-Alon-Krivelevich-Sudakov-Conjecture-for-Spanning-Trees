import RatioWeight

/- Decomposing bilinear forms and summing the dyadic weights. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw.Dyadic
variable {n : ℕ}

def part (f : Fin n → ℤ) (k : ℕ) := (univ.filter fun i => f i ≠ 0).filter fun i => height f i = k

def energy (f : Fin n → ℤ) (k : ℕ) := (scale k)^2 * (part f k).card

theorem energy_nonneg (f : Fin n → ℤ) (k : ℕ) : 0 ≤ energy f k := by
  unfold energy; positivity

theorem by_levels (f : Fin n → ℤ) (v : Fin n → ℝ) (h : ∀ i, f i = 0 → v i = 0) :
    (∑ k ∈ levels f, ∑ i ∈ part f k, v i) = ∑ i, v i := by
  rw [show (∑ k ∈ levels f, ∑ i ∈ part f k, v i) =
      ∑ i ∈ univ.filter (fun i => f i ≠ 0), v i from
    sum_fiberwise_of_maps_to (g := height f) (fun i _ => mem_levels f i) v]
  exact sum_filter_of_ne fun i _ hh hi => hh (h i hi)

theorem energy_le (f : Fin n → ℤ) : ∑ k ∈ levels f, energy f k ≤ ∑ i, (f i:ℝ)^2 := by
  rw [← by_levels f (fun i => (f i:ℝ)^2) (fun i hi => by simp [hi])]
  apply sum_le_sum
  intro k _
  rw [energy,mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨ha,hk⟩ := mem_filter.mp hi
  have he := lower f i (mem_filter.mp ha).2
  rw [hk] at he
  exact (pow_le_pow_left₀ (scale_pos k).le he 2).trans_eq (sq_abs _)

theorem by_blocks (f h : Fin n → ℤ) (v : Fin n → Fin n → ℝ)
    (h₁ : ∀ i j, f i = 0 → v i j = 0) (h₂ : ∀ i j, h j = 0 → v i j = 0) :
    (∑ a ∈ levels f, ∑ b ∈ levels h, ∑ i ∈ part f a, ∑ j ∈ part h b, v i j) =
      ∑ i, ∑ j, v i j := by
  rw [← by_levels f (fun i => ∑ j, v i j) (fun i hi => sum_eq_zero fun j _ => h₁ _ _ hi)]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by_levels h (v i) (h₂ i)

theorem cost_row {t : ℝ} (ht : 0 < t) (f h : Fin n → ℤ)
    (hf : (∑ a ∈ levels f, energy f a) ≤ 4*n) :
    (∑ a ∈ levels f, ∑ b ∈ levels h, weight t a b * energy f a) ≤ 144*n := by
  simp only [← sum_mul]
  apply (sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right (weight_sum ht (levels h) a)
    (energy_nonneg f a))).trans
  rw [← mul_sum]
  linarith

theorem cost_ratio {t : ℝ} (ht : 0 < t) (f h : Fin n → ℤ)
    (hf : (∑ a ∈ levels f, energy f a) ≤ 4*n) (hh : (∑ b ∈ levels h, energy h b) ≤ 4*n) :
    (∑ a ∈ levels f, ∑ b ∈ levels h, weight t a b * (energy f a + energy h b)) ≤
      288*n := by
  have rev := cost_row ht h f hh
  rw [sum_comm] at rev
  simp only [mul_add,sum_add_distrib]
  have he : (∑ a ∈ levels f, ∑ b ∈ levels h, weight t a b * energy h b) ≤ 144*n := by
    apply le_trans _ rev
    apply sum_le_sum
    intro a _
    apply sum_le_sum
    intro b _
    rw [weight_symm]
  linarith [cost_row ht f h hf]

theorem cost_main (hn : 0 < n) (f h : Fin n → ℤ)
    (hf : (∑ a ∈ levels f, energy f a) ≤ 4*n) (hh : (∑ b ∈ levels h, energy h b) ≤ 4*n) :
    (∑ a ∈ levels f, ∑ b ∈ levels h, energy f a * energy h b / n) ≤ 16*n := by
  simp only [← sum_div,← mul_sum,← sum_mul]
  rw [div_le_iff₀ (by positivity)]
  have hp := sum_nonneg (s := levels h) (fun j _ => energy_nonneg h j)
  linarith only [mul_le_mul hf hh hp (by positivity)]

theorem total_cost (hn : 0 < n) {t C : ℝ} (ht : 0 < t) (hc : 1 ≤ C) (f h : Fin n → ℤ)
    (hf : (∑ i, (f i:ℝ)^2) ≤ 4*n) (hh : (∑ j, (h j:ℝ)^2) ≤ 4*n) :
    (∑ a ∈ levels f, ∑ b ∈ levels h, 4*(C*(4*t*energy f a*energy h b/n +
      2*t*weight t a b*(energy f a+energy h b)))) ≤ 3000*C*t*n := by
  have hu := (energy_le f).trans hf
  have hv := (energy_le h).trans hh
  have hx := cost_main hn f h hu hv
  have hy := cost_ratio ht f h hu hv
  have hc' : 0 < C := by linarith
  have he (a b : ℕ) :
      4*(C*(4*t*energy f a*energy h b/n + 2*t*weight t a b*(energy f a+energy h b))) =
        (16*C*t)*(energy f a*energy h b/n) + (8*C*t)*(weight t a b*(energy f a+energy h b)) := by
    ring
  simp only [he,sum_add_distrib,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 16*C*t),
    mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 8*C*t),show 0 ≤ C*t*n by positivity]

end AKSChecks.Arcs.Draw.Dyadic
end
