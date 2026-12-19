import AKSChecks

/- Section 4. Level r here means height r+1 in the manuscript.
   The constants are uniform in the finite cutoffs on heights,
   interval lengths and list positions. -/
open Finset
noncomputable section
namespace AKSChecks.Messages

variable {X T : Type*} [Fintype X]

def act (W : X → X → ℂ) (f : X → ℂ) (x : X) : ℂ := ∑ y, W x y * f y

def energy (s : Finset T) (g : T → X → ℂ) (x : X) : ℝ :=
  ∑ t ∈ s, ‖g t x‖ ^ 2

def sent (W : X → X → ℂ) (a : ℝ) (g : T → X → ℂ) (t : T) (x : X) :=
  act W (g t) x / (a : ℂ)

omit [Fintype X] in
theorem energy_nonneg (s : Finset T) (g : T → X → ℂ) (x : X) :
    0 ≤ energy s g x := sum_nonneg fun _ _ => sq_nonneg _

theorem spectral_sum (s : Finset T) (g : T → X → ℂ) (W : X → X → ℂ)
    {δ u : ℝ} (hd : 0 < δ) (r : ℕ)
    (hW : ∀ f, ∑ x, ‖act W f x‖ ^ 2 ≤ δ ^ 2 * ∑ x, ‖f x‖ ^ 2) :
    ∑ x, energy s (sent W (tau δ u r) g) x ≤
    (w δ u (r+1) / w δ u r) * ∑ x, energy s g x := by
  have hr : δ ^ 2 / (tau δ u r) ^ 2 = w δ u (r+1) / w δ u r := by
    rw [tau, div_pow, div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _
      (pow_ne_zero 2 hd.ne'), gamma, Real.sq_sqrt (div_pos (w_pos hd u _) (w_pos hd u _)).le]
  unfold energy sent
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
  rw [sum_comm, sum_comm (s := univ) (t := s), mul_sum]
  apply sum_le_sum
  intro t _
  rw [← hr, div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (hW (g t)) (sq_nonneg _)

theorem row_square (W : X → X → ℂ) (x : X) (f : X → ℂ)
    (hrow : ∑ y, ‖W x y‖ ≤ 2) :
    ‖act W f x‖ ^ 2 ≤ 2 * ∑ y, ‖W x y‖ * ‖f y‖ ^ 2 := by
  have hc := sum_mul_sq_le_sq_mul_sq (univ : Finset X)
    (fun y => Real.sqrt ‖W x y‖) (fun y => Real.sqrt ‖W x y‖ * ‖f y‖)
  simp only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (norm_nonneg _)] at hc
  have hn := norm_sum_le (univ : Finset X) (fun y => W x y * f y)
  simp only [norm_mul] at hn
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (hc.trans (mul_le_mul_of_nonneg_right hrow (by positivity)))

theorem row_energy (s : Finset T) (g : T → X → ℂ) (W : X → X → ℂ)
    (x : X) (hrow : ∑ y, ‖W x y‖ ≤ 2)
    {b : ℝ} (hb : 0 ≤ b) (hg : ∀ y, energy s g y ≤ b) :
    energy s (sent W 1 g) x ≤ 4 * b := by
  simp only [energy, sent, Complex.ofReal_one, div_one]
  calc
    _ ≤ ∑ t ∈ s, 2 * ∑ y, ‖W x y‖ * ‖g t y‖ ^ 2 :=
      sum_le_sum fun t _ => row_square W x (g t) hrow
    _ = 2 * ∑ y, ‖W x y‖ * energy s g y := by
      rw [← mul_sum, sum_comm]
      simp only [energy, mul_sum]
    _ ≤ 2 * ∑ y, ‖W x y‖ * b := by
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg y) (norm_nonneg _)) (by norm_num)
    _ ≤ 4 * b := by rw [← sum_mul]; nlinarith

theorem unsaturated {δ u : ℝ} (hd : 0 < δ) (hone : δ ≤ 1)
    (r : ℕ) (h : u < w δ u (r+1)) : tau δ u r = 1 := by
  have hh : u < (δ ^ (r+1)) ^ 2 := lt_of_not_ge fun H => h.ne (max_eq_right H).symm
  have hprev := hh.trans_le (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_of_le_one hd.le hone (Nat.le_succ r)) 2)
  rw [tau, gamma, w, w, max_eq_left hh.le, max_eq_left hprev.le, pow_succ δ r, mul_pow,
    mul_div_cancel_left₀ _ (by positivity : (δ ^ r) ^ 2 ≠ 0), Real.sqrt_sq hd.le, div_self hd.ne']

theorem half_sum (N : ℕ) :
    ∑ k ∈ range N, (1 / (2:ℝ)) ^ (k+1) ≤ 1 := by
  suffices (∑ k ∈ range N, (1 / (2:ℝ)) ^ (k+1)) + (1/2:ℝ)^N = 1 by
    linarith [show 0 ≤ (1 / 2 : ℝ) ^ N by positivity]
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, pow_succ]; linarith

theorem inverse_squares (N : ℕ) :
    ∑ k ∈ range N, 1 / ((k:ℝ)+1)^2 ≤ 2 := by
  suffices (∑ k ∈ range N, 1 / ((k:ℝ)+1)^2) + 2 / ((N:ℝ)+1) ≤ 2 by
    linarith [show 0 ≤ 2 / ((N:ℝ)+1) by positivity]
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have ht : 1 / ((N:ℝ)+1)^2 + 2 / (N+1+1:ℝ) ≤ 2 / ((N:ℝ)+1) := by
      rw [div_add_div 1 2 (by positivity : ((N:ℝ)+1)^2 ≠ 0) (by positivity : (N:ℝ)+1+1 ≠ 0)]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    linarith

/- A row of the majorant H4 is indexed by a length b = k+1, one
of b possible offsets a of j, and one of b possible children i. -/
def layer (j : ℤ) (a i : ℕ) : ℤ := j - a + i
def major (K : ℕ) (q : ℝ) (f : ℤ → ℝ) (j : ℤ) :=
  ∑ k ∈ range K, q ^ (k+1) *
    ∑ a ∈ range (k+1), ∑ i ∈ range (k+1), f (layer j a i)

theorem small_kernel (K : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/2048) :
    ∑ k ∈ range K, ((k:ℝ)+1)^2 * (2*q)^(k+1) ≤ 1/100 := by
  have haux : (∑ k ∈ range K, (1/256:ℝ)^(k+1)) + (1/256:ℝ)^K / 255 = 1/255 := by
    induction K with
    | zero => norm_num
    | succ k ih => rw [sum_range_succ, pow_succ]; linarith
  calc
    _ ≤ ∑ k ∈ range K, (1/256:ℝ)^(k+1) := by
      apply sum_le_sum
      intro k _
      have hk : (k:ℝ) + 1 ≤ 2^(k+1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := k+1)).le
      calc
        _ ≤ (2 ^ (k+1) : ℝ)^2 * (2*q)^(k+1) := by
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk 2) (by positivity)
        _ = (4 * (2*q))^(k+1) := by rw [mul_pow 4 (2*q), ← pow_mul, Nat.mul_comm (k+1) 2, pow_mul]; norm_num
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ _ := by linarith [show 0 ≤ (1/256:ℝ)^K by positivity]

theorem major_bound (K : ℕ) {q c : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/2048)
    (hc : 0 ≤ c) (f : ℤ → ℝ) (j : ℤ)
    (hf : ∀ k < K, ∀ a < k+1, ∀ i < k+1, f (layer j a i) ≤ 2^(k+1) * c) :
    major K q f j ≤ (1/100) * c := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (small_kernel K hq hq') hc)
  unfold major
  rw [sum_mul]
  apply sum_le_sum
  intro k hk
  calc
    _ ≤ q ^ (k+1) * ∑ _a ∈ range (k+1), ∑ _i ∈ range (k+1), (2:ℝ)^(k+1) * c := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun a ha => sum_le_sum fun i hi =>
        hf k (mem_range.mp hk) a (mem_range.mp ha) i (mem_range.mp hi)
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_pow]; ring

theorem sum_major (K : ℕ) (q : ℝ) (f : ℤ → X → ℝ) (j : ℤ) :
    (∑ x, major K q (fun i => f i x) j) = major K q (fun i => ∑ x, f i x) j := by
  unfold major
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← mul_sum, sum_comm]
  exact congrArg (fun z => q^(k+1) * z) (sum_congr rfl fun a _ => sum_comm)


/-- Raw message data. At each height only finitely many types occur. -/
structure Data (X T : Type*) where
  δ : ℝ
  u : ℤ → ℝ
  q : ℝ
  K : ℕ
  W : X → X → ℂ
  types : ℤ → ℕ → Finset T
  g : ℤ → ℕ → T → X → ℂ

namespace Data
variable (d : Data X T)

def B (j : ℤ) (r : ℕ) := energy (d.types j r) (d.g j r)
def C (j : ℤ) (r : ℕ) := energy (d.types j r) (sent d.W (tau d.δ (d.u j) r) (d.g j r))
def U (j : ℤ) (r : ℕ) (x : X) := min (4 * d.C j r x) (1 / 2^(r+2))
def n (_d : Data X T) [Fintype X] : ℝ := Fintype.card X

structure Assumptions : Prop where
  hd : 0 < d.δ
  h1 : d.δ ≤ 1
  hq : 0 ≤ d.q
  small : d.q ≤ 1/2048
  hu : ∀ j, 0 ≤ d.u j
  shift : ∀ (j : ℤ) (k a i : ℕ), a < k+1 → i < k+1 →
    d.u (layer j a i) ≤ 2^(k+1) * d.u j
  row : ∀ x, ∑ y, ‖d.W x y‖ ≤ 2
  spec : ∀ f, ∑ x, ‖act d.W f x‖ ^ 2 ≤ d.δ ^ 2 * ∑ x, ‖f x‖ ^ 2
  leaf : ∀ j x, d.B j 0 x ≤ 1/100
  H4 : ∀ j r x, d.B j (r+1) x ≤ major d.K d.q (fun i => d.U i r x) j

variable {d} (h : d.Assumptions)
include h

theorem shift_weight (j : ℤ) (k a i r : ℕ) (ha : a < k+1) (hi : i < k+1) :
    w d.δ (d.u (layer j a i)) r ≤ 2^(k+1) * w d.δ (d.u j) r := by
  have h2 : (1:ℝ) ≤ 2^(k+1) := one_le_pow₀ (by norm_num)
  exact max_le ((le_max_left _ _).trans (le_mul_of_one_le_left (w_pos h.hd _ _).le h2))
    ((h.shift j k a i ha hi).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))

theorem pointwise (j : ℤ) (r : ℕ) (x : X) :
    d.B j r x ≤ (1/2:ℝ)^r / 100 := by
  cases r with
  | zero => simpa using h.leaf j x
  | succ r =>
    apply (h.H4 j r x).trans
    have hm := major_bound d.K h.hq h.small (by positivity : 0 ≤ 1 / (2:ℝ)^(r+2))
      (fun i => d.U i r x) j (fun k _ _ _ _ _ =>
        (min_le_right _ _).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))))
    apply hm.trans
    rw [div_pow, one_pow, pow_succ _ (r+1)]
    have hpos : 0 < (2:ℝ)^(r+1) := by positivity
    rw [mul_comm (1/100:ℝ), ← div_eq_mul_one_div, div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<100)]
    exact one_div_le_one_div_of_le hpos (by linarith)

theorem total (j : ℤ) (r : ℕ) :
    ∑ x, d.C j r x ≤ d.n * (1/4:ℝ)^(r+1) * w d.δ (d.u j) (r+1) := by
  induction r generalizing j with
  | zero =>
    have hB : ∑ x, d.B j 0 x ≤ d.n / 100 := by
      simpa [n, nsmul_eq_mul, div_eq_mul_inv] using
        (sum_le_card_nsmul univ (d.B j 0) (1/100) fun x _ => h.leaf j x)
    apply (spectral_sum (d.types j 0) (d.g j 0) d.W h.hd 0 h.spec).trans
    have hn : 0 ≤ d.n := by unfold n; positivity
    have h0 : 1 ≤ w d.δ (d.u j) 0 := by simp [w]
    apply (mul_le_mul_of_nonneg_left hB (div_pos (w_pos h.hd _ _) (w_pos h.hd _ _)).le).trans
    calc
      _ ≤ w d.δ (d.u j) 1 * (d.n / 100) := mul_le_mul_of_nonneg_right
        (div_le_self (w_pos h.hd _ _).le h0) (by positivity)
      _ ≤ _ := by norm_num; nlinarith [w_pos h.hd (d.u j) 1]
  | succ r ih =>
    have hn : 0 ≤ d.n := by unfold n; positivity
    let c := d.n * (1/4:ℝ)^(r+1)
    have hc : 0 ≤ c := by unfold c; positivity
    have hp := w_pos h.hd (d.u j) (r+1)
    have hnext := w_pos h.hd (d.u j) (r+1+1)
    have hB : ∑ x, d.B j (r+1) x ≤ 1/100 * (4 * c * w d.δ (d.u j) (r+1)) := by
      apply (sum_le_sum (s := univ) fun x _ => h.H4 j r x).trans
      rw [sum_major d.K d.q (fun i => d.U i r)]
      apply major_bound _ h.hq h.small (by positivity)
      intro k _ a ha i hi
      calc
        _ ≤ ∑ x, 4 * d.C (layer j a i) r x := sum_le_sum fun x _ => min_le_left _ _
        _ ≤ 4 * (c * w d.δ (d.u (layer j a i)) (r+1)) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (ih _) (by norm_num)
        _ ≤ 4 * (c * (2^(k+1) * w d.δ (d.u j) (r+1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (shift_weight h j k a i _ ha hi) hc) (by norm_num)
        _ = _ := by ring
    apply (spectral_sum (d.types j (r+1)) (d.g j (r+1)) d.W h.hd (r+1) h.spec).trans
    apply (mul_le_mul_of_nonneg_left hB (div_pos hnext hp).le).trans
    rw [pow_succ (1/4:ℝ) (r+1)]
    change _ ≤ d.n * ((1/4:ℝ)^(r+1) * (1/4)) * _
    rw [← mul_assoc d.n]
    change _ ≤ c * (1/4) * _
    rw [show (1:ℝ)/100 * (4 * c * w d.δ (d.u j) (r+1)) =
      w d.δ (d.u j) (r+1) * (c/25) by ring, ← mul_assoc, div_mul_cancel₀ _ hp.ne']
    linarith [mul_nonneg hc hnext.le]

def R (j : ℤ) (r k : ℕ) (x : X) :=
  radius (2^(r+2)) (d.C j r x) ((k:ℝ)+1)

def fee (j : ℤ) (r k : ℕ) (x : X) :=
  (d.R j r k x)⁻¹ + d.R j r k x / 4

theorem full_radius (j : ℤ) (r k : ℕ) (x : X) (hs : d.u j < w d.δ (d.u j) (r+1)) :
    d.R j r k x = 2 := by
  have hc : d.C j r x ≤ 4 * ((1/2:ℝ)^r / 100) := by
    unfold C
    rw [unsaturated h.hd h.h1 r hs]
    exact row_energy _ _ _ x (h.row x) (by positivity) (pointwise h j r)
  have hprod : 4 * (2^(r+2) * d.C j r x) ≤ 1 := by
    have he : 4 * (2^(r+2) * (4 * ((1/2:ℝ)^r / 100))) = 64/100 := by
      rw [pow_add, div_pow, one_pow]
      field_simp
      ring
    linarith [mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 2^(r+2))]
  unfold R radius
  split
  · rfl
  next hz =>
    have hp := lt_of_le_of_ne (show 0 ≤ d.C j r x from energy_nonneg _ _ _) (Ne.symm hz)
    have hsqrt := Real.sqrt_pos.mpr (mul_pos (by positivity : (0:ℝ)<2^(r+2)) hp)
    apply min_eq_left
    apply (le_div_iff₀ hsqrt).mpr
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

omit h in
theorem fee_pos (d : Data X T) (j : ℤ) (r k : ℕ) (x : X) : 0 < d.fee j r k x := by
  have hR : 0 < d.R j r k x := (radius_bounds (by positivity : (0:ℝ)<2^(r+2))
    (show 0 ≤ d.C j r x from energy_nonneg _ _ _) (by simp : 1 ≤ (k:ℝ)+1)).1
  exact add_pos (inv_pos.mpr hR) (by positivity)

theorem cost_level (j : ℤ) (r k : ℕ) :
    ∑ x, Real.log (d.fee j r k x) ≤
    4 * (d.n * d.u j) * (1/2:ℝ)^(r+1) * (1/((k:ℝ)+1)^2) := by
  have hn : 0 ≤ d.n := by unfold n; positivity
  have hu := h.hu j
  by_cases hs : d.u j < w d.δ (d.u j) (r+1)
  · have hf (x : X) : d.fee j r k x = 1 := by
      rw [fee, full_radius h j r k x hs]; norm_num
    simp only [hf, Real.log_one, sum_const_zero]
    positivity
  have hw := le_antisymm (not_lt.mp hs) (show d.u j ≤ w d.δ (d.u j) (r+1) from le_max_right _ _)
  have ht := total h j r
  rw [hw] at ht
  let c := 2 * (2:ℝ)^(r+2) / ((k:ℝ)+1)^2
  have hb (x : X) : Real.log (d.fee j r k x) ≤ c * d.C j r x := by
    have hx : 0 ≤ d.C j r x := energy_nonneg _ _ _
    have hp : 1 ≤ (k:ℝ)+1 := by simp
    obtain hlt | he := ((radius_bounds (by positivity : (0:ℝ)<2^(r+2)) hx hp).2.1).lt_or_eq
    · apply (log_cost (by positivity) hx hp hlt).trans
      unfold c
      exact le_of_eq (by ring)
    · have hf : d.fee j r k x = 1 := by rw [fee, R, he]; norm_num
      rw [hf, Real.log_one]
      unfold c
      positivity
  apply (sum_le_sum (s := univ) fun x _ => hb x).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left ht (by unfold c; positivity : 0 ≤ c)).trans
  apply le_of_eq
  have he : (2:ℝ)^(r+1) * (1/4:ℝ)^(r+1) = (1/2:ℝ)^(r+1) := by rw [← mul_pow]; norm_num
  unfold c
  rw [pow_succ (2:ℝ) (r+1), ← he]
  ring

theorem log_total (J : Finset ℤ) (H P : ℕ) :
    (∑ j ∈ J, ∑ r ∈ range H, ∑ k ∈ range P, ∑ x, Real.log (d.fee j r k x)) ≤
      8 * ∑ j ∈ J, d.n * d.u j := by
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  have hn : 0 ≤ d.n := by unfold n; positivity
  have hu := h.hu j
  calc
    _ ≤ ∑ r ∈ range H, 8 * (d.n * d.u j) * (1/2:ℝ)^(r+1) := by
      apply sum_le_sum
      intro r _
      apply (sum_le_sum (s := range P) fun k _ => cost_level h j r k).trans
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left (inverse_squares P) (by positivity)).trans
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (by positivity) (half_sum H)

theorem total_factor (J : Finset ℤ) (H P : ℕ) {m : ℝ}
    (hm : ∑ j ∈ J, d.n * d.u j ≤ 6 * m) :
    (∏ j ∈ J, ∏ r ∈ range H, ∏ k ∈ range P, ∏ x, d.fee j r k x) ≤
      Real.exp (48 * m) := by
  have hlog := log_total h J H P
  have hexp := Real.exp_le_exp.mpr (show
    (∑ j ∈ J, ∑ r ∈ range H, ∑ k ∈ range P, ∑ x, Real.log (d.fee j r k x)) ≤
    48 * m by linarith)
  simpa only [Real.exp_sum, Real.exp_log (fee_pos _ _ _ _ _)] using hexp
end Data
end AKSChecks.Messages
end
