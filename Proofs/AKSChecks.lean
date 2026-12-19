import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Auxiliary estimates for AKS-paired-exposure.tex. The final proof
and the fixed-degree corollary are in SpanningTrees.lean.
-/

open Finset
noncomputable section
namespace AKSChecks

section Counting
/- Section 0, equation (1). Orient each tree edge once. The identity
only needs a loopless set of edges of cardinality n - 1, with no
regularity condition on H. The polynomial is complex valued. -/
variable {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (d : ℕ)
variable (E : Finset (Fin n × Fin n))

def W (x y : Fin n) : ℂ :=
  (1 - 1 / (n : ℂ)) * (H.adjMatrix ℂ x y / d) +
    (if x = y then (1 : ℂ) else 0) / n - 1 / n

def Z (z : ℂ) : ℂ :=
  (∑ σ : Equiv.Perm (Fin n),
    ∏ e ∈ E, (1 + z * (n : ℂ) * W H d (σ e.1) (σ e.2))) / n.factorial

def copies : Finset (Equiv.Perm (Fin n)) :=
  univ.filter (fun σ => ∀ e ∈ E, H.Adj (σ e.1) (σ e.2))

theorem edgeFactor (hn : 0 < n) (hd : 0 < d) {x y : Fin n} (hxy : x ≠ y) :
    1 + (n : ℂ) * W H d x y =
      if H.Adj x y then ((n : ℂ) - 1) / d else 0 := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  by_cases h : H.Adj x y
  · simp only [W, SimpleGraph.adjMatrix_apply, if_pos h, if_neg hxy]
    field_simp
    ring
  · simp [W, SimpleGraph.adjMatrix_apply, h, hxy, hn']

theorem Z_zero : Z H d E 0 = 1 := by
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp [Z, Fintype.card_perm, hf]

theorem Z_one (hn : 0 < n) (hd : 0 < d)
    (hloop : ∀ e ∈ E, e.1 ≠ e.2) (hsize : E.card = n - 1) :
    Z H d E 1 =
      (((n : ℂ) - 1) / d) ^ (n - 1) * ((copies H E).card / (n.factorial : ℂ)) := by
  let c := ((n : ℂ) - 1) / d
  have hs (σ : Equiv.Perm (Fin n)) :
      (∏ e ∈ E, (1 + (1 : ℂ) * n * W H d (σ e.1) (σ e.2))) =
      if ∀ e ∈ E, H.Adj (σ e.1) (σ e.2) then c ^ (n - 1) else 0 := by
    calc
      _ = ∏ e ∈ E, if H.Adj (σ e.1) (σ e.2) then c else 0 := by
        apply prod_congr rfl
        intro e he
        rw [one_mul, edgeFactor H d hn hd (σ.injective.ne (hloop e he))]
      _ = _ := by
        rw [prod_ite_zero, prod_const, hsize]
        split_ifs <;> rfl
  unfold Z copies
  simp_rw [hs]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  dsimp [c]
  ring

theorem embedding_of_nonzero (hn : 0 < n) (hd : 0 < d)
    (hloop : ∀ e ∈ E, e.1 ≠ e.2) (hsize : E.card = n - 1)
    (hne : Z H d E 1 ≠ 0) {G : SimpleGraph (Fin n)} (hHG : H ≤ G) :
    ∃ σ : Equiv.Perm (Fin n), ∀ e ∈ E, G.Adj (σ e.1) (σ e.2) := by
  have hpos : 0 < (copies H E).card := by
    by_contra! hc
    apply hne
    rw [Z_one H d E hn hd hloop hsize, Nat.eq_zero_of_le_zero hc]
    simp
  obtain ⟨σ, hσ⟩ := card_pos.mp hpos
  exact ⟨σ, fun e he => hHG ((mem_filter.mp hσ).2 e he)⟩

end Counting

section Heights
/- Section 3. Write u = M_j/n. The index r below denotes the height
minus one, so gamma δ u r is the paper's γ_{j,r+1}. -/
def w (δ u : ℝ) (r : ℕ) := max ((δ ^ r) ^ 2) u
def gamma (δ u : ℝ) (r : ℕ) := Real.sqrt (w δ u (r + 1) / w δ u r)
def tau (δ u : ℝ) (r : ℕ) := δ / gamma δ u r

variable {δ u : ℝ} {r : ℕ}

theorem w_pos (hδ : 0 < δ) (u : ℝ) (r : ℕ) : 0 < w δ u r :=
  lt_of_lt_of_le (by positivity : 0 < (δ ^ r) ^ 2) (le_max_left _ _)

theorem gamma_bounds (hδ : 0 < δ) (h1 : δ ≤ 1) (hu : 0 ≤ u) (r : ℕ) :
    δ ≤ gamma δ u r ∧ gamma δ u r ≤ 1 := by
  have hp := w_pos hδ u r
  have hq := w_pos hδ u (r + 1)
  have hs : δ ^ 2 ≤ 1 := by nlinarith
  constructor
  · apply (Real.le_sqrt hδ.le (div_pos hq hp).le).mpr
    apply (le_div_iff₀ hp).mpr
    unfold w
    rcases le_total u ((δ ^ r) ^ 2) with h | h
    · rw [max_eq_left h, pow_succ δ r, mul_pow, mul_comm (δ ^ 2)]
      exact le_max_left _ _
    · rw [max_eq_right h]
      exact (mul_le_of_le_one_left hu hs).trans (le_max_right _ _)
  · apply Real.sqrt_le_iff.mpr
    rw [one_pow]
    refine ⟨zero_le_one, (div_le_one hp).mpr ?_⟩
    apply max_le_max _ le_rfl
    exact (sq_le_sq₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_of_le_one hδ.le h1 (Nat.le_succ r))

theorem tau_bounds (hδ : 0 < δ) (h1 : δ ≤ 1) (hu : 0 ≤ u) (r : ℕ) :
    δ ≤ tau δ u r ∧ tau δ u r ≤ 1 ∧ gamma δ u r * tau δ u r = δ := by
  obtain ⟨hl, hr⟩ := gamma_bounds hδ h1 hu r
  have hg := hδ.trans_le hl
  exact ⟨(le_div_iff₀ hg).mpr (mul_le_of_le_one_right hδ.le hr),
    (div_le_one hg).mpr hl, mul_div_cancel₀ _ hg.ne'⟩

/-- The tail has k edges and the full downward path has k+1 edges.
The mathematical input from the tree is k ≤ r. -/
theorem path_budget {ι : Type*} (tail : Finset ι) (f : ι → ℝ)
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hu : 0 ≤ u) (hk : tail.card ≤ r)
    (hf : ∀ e ∈ tail, δ ≤ f e) (hg : gamma δ u r < 1) :
    gamma δ u r * δ ^ tail.card ≤ gamma δ u r * (∏ e ∈ tail, f e) ∧
    max (δ ^ (tail.card + 1)) (Real.sqrt u) ≤ gamma δ u r * δ ^ tail.card := by
  have hl := (gamma_bounds hδ h1 hu r).1
  have hp := w_pos hδ u r
  have hq := w_pos hδ u (r + 1)
  have hg0 := hδ.trans_le hl
  have hlt : w δ u (r + 1) < w δ u r := by
    apply (div_lt_one hp).mp
    rw [← Real.sq_sqrt (div_pos hq hp).le]
    change gamma δ u r ^ 2 < 1
    nlinarith
  have hw : w δ u r = (δ ^ r) ^ 2 := by
    have h : u < w δ u r := lt_of_le_of_lt (le_max_right _ _) hlt
    exact max_eq_left (le_of_not_ge (fun h' => h.ne (max_eq_right h').symm))
  constructor
  · apply mul_le_mul_of_nonneg_left _ hg0.le
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => hδ.le) hf
  · apply max_le
    · rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right hl (by positivity)
    · calc
        Real.sqrt u ≤ Real.sqrt (w δ u (r + 1)) := Real.sqrt_le_sqrt (le_max_right _ _)
        _ = gamma δ u r * δ ^ r := by
          rw [gamma, Real.sqrt_div hq.le, hw, Real.sqrt_sq (pow_nonneg hδ.le r),
            div_mul_cancel₀ _ (pow_ne_zero _ hδ.ne')]
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ.le h1 hk) hg0.le

end Heights

section Combination
/-- End of Sections 3–4. Taking the geometric mean is conditional on
both estimates for the absolute value S of the layered tree sum. -/
theorem combine_estimates {ι : Type*} (E : Finset ι) (g t : ι → ℝ)
    {S B δ : ℝ} (hs : 0 ≤ S) (hb : 0 ≤ B) (hd : 0 ≤ δ)
    (h₁ : S ≤ B * ∏ e ∈ E, g e) (h₂ : S ≤ B * ∏ e ∈ E, t e)
    (hgt : ∀ e ∈ E, g e * t e = δ) :
    S ≤ B * (Real.sqrt δ) ^ E.card := by
  have hprod : (∏ e ∈ E, g e) * (∏ e ∈ E, t e) = δ ^ E.card := by
    rw [← prod_mul_distrib, ← prod_const]
    exact prod_congr rfl hgt
  apply (sq_le_sq₀ hs (by positivity)).mp
  calc
    S ^ 2 = S * S := sq S
    _ ≤ (B * ∏ e ∈ E, g e) * (B * ∏ e ∈ E, t e) :=
      mul_le_mul h₁ h₂ hs (hs.trans h₁)
    _ = B ^ 2 * ((∏ e ∈ E, g e) * (∏ e ∈ E, t e)) := by ring
    _ = (B * (Real.sqrt δ) ^ E.card) ^ 2 := by
      rw [hprod, mul_pow, ← pow_mul, Nat.mul_comm E.card 2, pow_mul, Real.sq_sqrt hd]

end Combination

section Radii
/- Section 4, the radius for one position. Specialize a to 2^(r+1)
and C to C_{j,r}(x). The case C = 0 has its own definition. -/
def radius (a C p : ℝ) : ℝ :=
  if C = 0 then 2 else min 2 (p / Real.sqrt (a * C))

variable {a C p : ℝ}

theorem radius_bounds (ha : 0 < a) (hC : 0 ≤ C) (hp : 1 ≤ p) :
    0 < radius a C p ∧ radius a C p ≤ 2 ∧
    (radius a C p) ^ 2 * C / p ^ 2 ≤ min (4 * C) (1 / a) := by
  have hp0 : 0 < p := by linarith
  by_cases hz : C = 0
  · subst C
    simp [radius, ha.le]
  have hc := lt_of_le_of_ne hC (Ne.symm hz)
  have hs := Real.sqrt_pos.mpr (mul_pos ha hc)
  have hR : 0 < radius a C p := by
    rw [radius, if_neg hz]
    exact lt_min (by norm_num) (div_pos hp0 hs)
  have h2 : radius a C p ≤ 2 := by rw [radius, if_neg hz]; exact min_le_left _ _
  have hr : radius a C p ≤ p / Real.sqrt (a * C) := by
    rw [radius, if_neg hz]
    exact min_le_right _ _
  refine ⟨hR, h2, le_min ?_ ?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < p ^ 2)).mpr
    have hs2 : (radius a C p) ^ 2 ≤ 4 := by nlinarith
    exact (mul_le_mul_of_nonneg_right hs2 hC).trans
      (le_mul_of_one_le_right (by positivity) (by nlinarith))
  · have hu := (le_div_iff₀ hs).mp hr
    have hu2 := (sq_le_sq₀ (mul_nonneg hR.le hs.le) hp0.le).mpr hu
    rw [mul_pow, Real.sq_sqrt (mul_pos ha hc).le] at hu2
    apply (div_le_div_iff₀ (by positivity : 0 < p ^ 2) ha).mpr
    linarith

theorem log_radius {R : ℝ} (hR : 0 < R) (h2 : R ≤ 2) :
    Real.log (R⁻¹ + R / 4) ≤ 2 / R ^ 2 := by
  refine (Real.log_le_sub_one_of_pos (by positivity : 0 < R⁻¹ + R / 4)).trans ?_
  apply (le_div_iff₀ (by positivity : 0 < R ^ 2)).mpr
  rw [show (R⁻¹ + R / 4 - 1) * R ^ 2 = R + R ^ 3 / 4 - R ^ 2 by
    field_simp
    ring]
  nlinarith [mul_nonneg (sq_nonneg R) (show 0 ≤ 4 - R by linarith)]

theorem log_cost (ha : 0 < a) (hC : 0 ≤ C) (hp : 1 ≤ p)
    (hsmall : radius a C p < 2) :
    Real.log ((radius a C p)⁻¹ + radius a C p / 4) ≤ 2 * a * C / p ^ 2 := by
  obtain ⟨hpos, h2, _⟩ := radius_bounds ha hC hp
  have hne : C ≠ 0 := by
    intro hc
    simp [radius, hc] at hsmall
  have hc := lt_of_le_of_ne hC (Ne.symm hne)
  have he : radius a C p = p / Real.sqrt (a * C) := by
    rw [radius, if_neg hne] at hsmall ⊢
    exact min_eq_right (le_of_not_ge (fun h => hsmall.ne (min_eq_left h)))
  apply (log_radius hpos h2).trans
  rw [he, div_pow, Real.sq_sqrt (mul_pos ha hc).le, div_div_eq_mul_div]
  exact le_of_eq (by ring)

end Radii

section Transfer
/- Section 5. The diagonal polynomial obtained after the application of
Grace–Walsh–Szegő. We prove its nonvanishing using the geometric
Taylor remainder from mathlib and a bound on a single exponential term.
This does not establish the reduction to the diagonal. -/

theorem exp_six_fifths : Real.exp (6 / 5) ≤ 5 := by
  have h := Real.exp_bound_div_one_sub_of_interval (x := 2 / 5)
    (by norm_num) (by norm_num)
  calc
    Real.exp (6 / 5) = Real.exp (2 / 5) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    _ ≤ (1 / (1 - 2 / 5) : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le h 3
    _ ≤ 5 := by norm_num

theorem diagonal_nonzero (n : ℕ) (u : ℂ) (hu : ‖u‖ ≤ 1 / 5) :
    (∑ m ∈ range (n + 1), ((n : ℂ) * u) ^ m / (m.factorial : ℂ)) ≠ 0 := by
  let x := (n : ℂ) * u
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hx : ‖x‖ ≤ (n : ℝ) / 5 := by
    rw [show x = (n : ℂ) * u from rfl, norm_mul, Complex.norm_natCast]
    simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hu hn
  have hsmall : ‖x‖ / ((n + 1).succ : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < ((n + 1).succ : ℝ))).mpr
    push_cast
    linarith
  have hterm : ‖x‖ ^ (n + 1) / ((n + 1).factorial : ℝ) ≤
      Real.exp n / 5 ^ (n + 1) := by
    apply (le_div_iff₀ (by positivity : 0 < (5 : ℝ) ^ (n + 1))).mpr
    rw [div_mul_eq_mul_div, ← mul_pow]
    apply le_trans _ (Real.pow_div_factorial_le_exp n hn (n + 1))
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
  have hbase : Real.exp n * Real.exp ((n : ℝ) / 5) ≤ 5 ^ n := by
    rw [← Real.exp_add, show (n : ℝ) + n / 5 = n * (6 / 5 : ℝ) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_six_fifths n
  have htail : Real.exp n / 5 ^ (n + 1) * 2 < Real.exp (-((n : ℝ) / 5)) := by
    rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _),
      div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < (5 : ℝ) ^ (n + 1)),
      pow_succ]
    linarith [show 0 < (5 : ℝ) ^ n by positivity]
  have hlow : Real.exp (-((n : ℝ) / 5)) ≤ ‖Complex.exp x‖ := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    linarith [(abs_le.mp (Complex.abs_re_le_norm x)).1]
  have hlt := calc
    ‖Complex.exp x - ∑ m ∈ range (n + 1), x ^ m / (m.factorial : ℂ)‖
        ≤ ‖x‖ ^ (n + 1) / ((n + 1).factorial : ℝ) * 2 := Complex.exp_bound' hsmall
    _ ≤ Real.exp n / 5 ^ (n + 1) * 2 := mul_le_mul_of_nonneg_right hterm (by norm_num)
    _ < ‖Complex.exp x‖ := htail.trans_le hlow
  intro hz
  change (∑ m ∈ range (n + 1), x ^ m / (m.factorial : ℂ)) = 0 at hz
  rw [hz, sub_zero] at hlt
  exact lt_irrefl _ hlt

end Transfer

section Multicut
/- Section 3, the signed cancellation in the proof of the witness
lemma. E is the ground set, D the family of conflict sets, and S₀ a
fixed output. The input class is specified by the private-set test
from the manuscript. We prove that these classes partition
all multicuts. The claims about the geometry of the contracted tree
and the projected or lifted labels are outside this section. -/
variable {ι : Type*} [DecidableEq ι]

def toggle (e : ι) (S : Finset ι) : Finset ι :=
  if e ∈ S then S.erase e else insert e S

theorem toggle_cancel (A : Finset (Finset ι)) (e : ι)
    (hclosed : ∀ S ∈ A, toggle e S ∈ A) :
    (∑ S ∈ A, (-1 : ℤ) ^ S.card) = 0 := by
  apply sum_involution (fun S _ => toggle e S) _ _ hclosed
  · intro S _
    by_cases h : e ∈ S
    · simp [toggle, h, insert_erase h]
    · simp [toggle, h, erase_insert h]
  · intro S _
    change (-1 : ℤ) ^ S.card + (-1 : ℤ) ^ (toggle e S).card = 0
    by_cases h : e ∈ S
    · rw [toggle, if_pos h, ← card_erase_add_one h, pow_succ]
      ring
    · rw [toggle, if_neg h, card_insert_of_not_mem h, pow_succ]
      ring
  · intro S _ _ heq
    change toggle e S = S at heq
    by_cases h : e ∈ S
    · have hnot : e ∉ toggle e S := by simp [toggle, h]
      rw [heq] at hnot
      exact hnot h
    · have hin : e ∈ toggle e S := by simp [toggle, h]
      rw [heq] at hin
      exact h hin

def inputClass (E S₀ : Finset ι) (D : Finset (Finset ι)) (rank : ι → ℕ) :
    Finset (Finset ι) := by
  classical
  exact E.powerset.filter (fun S =>
    S₀ ⊆ S ∧ ∀ s ∈ S₀, ∃ d ∈ D, d ∩ S₀ = {s} ∧
      ∀ f ∈ S, rank s < rank f → f ∉ d)

theorem private_witness (E S₀ : Finset ι) (D : Finset (Finset ι)) (rank : ι → ℕ)
    (hsum : (∑ S ∈ inputClass E S₀ D rank, (-1 : ℤ) ^ S.card) ≠ 0)
    {e : ι} (he : e ∈ E) (he₀ : e ∉ S₀) :
    ∃ s ∈ S₀, rank s < rank e ∧ ∃ d ∈ D, d ∩ S₀ = {s} ∧ e ∈ d := by
  classical
  by_contra hnone
  apply hsum
  apply toggle_cancel _ e
  intro S hS
  unfold inputClass at hS ⊢
  obtain ⟨hsub, hkeep, hw⟩ := mem_filter.mp hS
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_, ?_⟩
  · have hSE := mem_powerset.mp hsub
    unfold toggle
    split
    · exact (erase_subset _ _).trans hSE
    · exact insert_subset he hSE
  · intro f hf
    have hfe : f ≠ e := fun h => he₀ (h ▸ hf)
    unfold toggle
    split
    · exact mem_erase.mpr ⟨hfe, hkeep hf⟩
    · exact mem_insert.mpr (Or.inr (hkeep hf))
  · intro s hs
    obtain ⟨d, hd, hprivate, havoid⟩ := hw s hs
    refine ⟨d, hd, hprivate, ?_⟩
    intro f hf hlt
    by_cases hfe : f = e
    · subst f
      exact fun hin => hnone ⟨s, hs, hlt, d, hd, hprivate, hin⟩
    · apply havoid f _ hlt
      unfold toggle at hf
      split at hf
      · exact (mem_erase.mp hf).2
      · exact (mem_insert.mp hf).resolve_left hfe


def Hits (D : Finset (Finset ι)) (S : Finset ι) : Prop :=
  ∀ d ∈ D, ∃ f ∈ S, f ∈ d

def cuts (E : Finset ι) (D : Finset (Finset ι)) : Finset (Finset ι) := by
  classical
  exact E.powerset.filter (Hits D)

theorem scan_exists {E S : Finset ι} {D : Finset (Finset ι)} {rank : ι → ℕ}
    (hrank : Function.Injective rank) (hS : S ∈ cuts E D) :
    ∃ T ∈ cuts E D, S ∈ inputClass E T D rank := by
  classical
  obtain ⟨hSE, hhit⟩ := mem_filter.mp hS
  have hstep (k : ℕ) : ∃ T ⊆ S, Hits D T ∧
      (∀ f ∈ S, k ≤ rank f → f ∈ T) ∧
      ∀ s ∈ T, rank s < k → ∃ d ∈ D, d ∩ T = {s} ∧
        ∀ f ∈ S, rank s < rank f → f ∉ d := by
    induction k with
    | zero =>
      exact ⟨S, Subset.rfl, hhit, fun _ h _ => h, fun _ _ h => by omega⟩
    | succ k ih =>
      obtain ⟨T, hTS, hT, hlate, hold⟩ := ih
      by_cases he : ∃ e ∈ T, rank e = k
      · obtain ⟨e, he, her⟩ := he
        by_cases hdel : Hits D (T.erase e)
        · refine ⟨T.erase e, (erase_subset _ _).trans hTS, hdel, ?_, ?_⟩
          · intro f hf hr
            have hne : f ≠ e := by intro h; subst f; omega
            exact mem_erase.mpr ⟨hne, hlate f hf (by omega)⟩
          · intro s hs hsr
            obtain ⟨hne, hs'⟩ := mem_erase.mp hs
            have hne' := hrank.ne hne
            obtain ⟨d, hd, hpriv, hrest⟩ := hold s hs' (by omega)
            refine ⟨d, hd, ?_, hrest⟩
            ext f
            have hmem : f ∈ d ∧ f ∈ T ↔ f = s := by
              rw [← mem_inter, hpriv, mem_singleton]
            rw [mem_inter, mem_erase, mem_singleton]
            exact ⟨fun h => hmem.mp ⟨h.1, h.2.2⟩, fun h =>
              ⟨(hmem.mpr h).1, h.symm ▸ hne, (hmem.mpr h).2⟩⟩
        · refine ⟨T, hTS, hT, fun f hf h => hlate f hf (by omega), ?_⟩
          intro s hs hsr
          by_cases hsk : rank s < k
          · exact hold s hs hsk
          have hse : s = e := hrank (by omega)
          subst s
          unfold Hits at hdel
          push_neg at hdel
          obtain ⟨d, hd, hmiss⟩ := hdel
          obtain ⟨a, ha, had⟩ := hT d hd
          have hae : a = e := by
            by_contra hne
            exact hmiss a (mem_erase.mpr ⟨hne, ha⟩) had
          subst a
          refine ⟨d, hd, ?_, ?_⟩
          · ext f
            rw [mem_inter, mem_singleton]
            exact ⟨fun h => by
              by_contra hne
              exact hmiss f (mem_erase.mpr ⟨hne, h.2⟩) h.1,
              fun h => by subst f; exact ⟨had, he⟩⟩
          · intro f hf hr
            have hne : f ≠ e := by intro h; subst f; omega
            exact hmiss f (mem_erase.mpr ⟨hne, hlate f hf (by omega)⟩)
      · refine ⟨T, hTS, hT, fun f hf h => hlate f hf (by omega), ?_⟩
        intro s hs hsr
        have hne : rank s ≠ k := fun h => he ⟨s, hs, h⟩
        exact hold s hs (by omega)
  obtain ⟨T, hTS, hT, _, hpriv⟩ := hstep (S.sup rank + 1)
  exact ⟨T, mem_filter.mpr ⟨mem_powerset.mpr (hTS.trans (mem_powerset.mp hSE)), hT⟩,
    mem_filter.mpr ⟨hSE, hTS, fun s hs =>
      hpriv s hs (Nat.lt_succ_of_le (Finset.le_sup (f := rank) (hTS hs)))⟩⟩

theorem scan_unique {E S A B : Finset ι} {D : Finset (Finset ι)} {rank : ι → ℕ}
    (hrank : Function.Injective rank)
    (ha : A ∈ cuts E D) (hb : B ∈ cuts E D)
    (hsa : S ∈ inputClass E A D rank) (hsb : S ∈ inputClass E B D rank) :
    A = B := by
  classical
  have hinc (k : ℕ) : ∀ U ∈ cuts E D, ∀ V ∈ cuts E D,
      S ∈ inputClass E U D rank → S ∈ inputClass E V D rank →
      ∀ s ∈ U, rank s = k → s ∈ V := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro U hU V hV hSU hSV s hs hsk
      obtain ⟨d, hd, hpriv, hrest⟩ := (mem_filter.mp hSU).2.2 s hs
      obtain ⟨f, hf, hfd⟩ := (mem_filter.mp hV).2 d hd
      have hle : rank f ≤ rank s :=
        le_of_not_gt (fun hlt => hrest f ((mem_filter.mp hSV).2.1 hf) hlt hfd)
      have heq : f = s := by
        rcases hle.eq_or_lt with h | h
        · exact hrank h
        · have hfU := ih (rank f) (by omega) V hV U hU hSV hSU f hf rfl
          have hmem := mem_inter.mpr ⟨hfd, hfU⟩
          rw [hpriv, mem_singleton] at hmem
          exact hmem
      exact heq ▸ hf
  exact Subset.antisymm
    (fun s hs => hinc (rank s) A ha B hb hsa hsb s hs rfl)
    (fun s hs => hinc (rank s) B hb A ha hsb hsa s hs rfl)

theorem signed_partition (E : Finset ι) (D : Finset (Finset ι)) {rank : ι → ℕ}
    (hrank : Function.Injective rank) :
    (∑ T ∈ cuts E D, ∑ S ∈ inputClass E T D rank, (-1 : ℤ) ^ S.card) =
      ∑ S ∈ cuts E D, (-1 : ℤ) ^ S.card := by
  classical
  have hfilter (T : Finset ι) (hT : T ∈ cuts E D) :
      inputClass E T D rank = (cuts E D).filter (fun S => S ∈ inputClass E T D rank) := by
    ext S
    rw [mem_filter]
    refine ⟨fun hS => ⟨?_, hS⟩, fun h => h.2⟩
    obtain ⟨hSE, hTS, _⟩ := mem_filter.mp hS
    refine mem_filter.mpr ⟨hSE, ?_⟩
    intro d hd
    obtain ⟨f, hf, hfd⟩ := (mem_filter.mp hT).2 d hd
    exact ⟨f, hTS hf, hfd⟩
  calc
    _ = ∑ T ∈ cuts E D, ∑ S ∈ cuts E D,
        if S ∈ inputClass E T D rank then (-1 : ℤ) ^ S.card else 0 := by
      apply sum_congr rfl
      intro T hT
      rw [← sum_filter, ← hfilter T hT]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro S hS
      obtain ⟨T, hT, hST⟩ := scan_exists hrank hS
      rw [sum_eq_single_of_mem T hT, if_pos hST]
      intro U hU hne
      exact if_neg (fun hSU => hne (scan_unique hrank hU hT hSU hST))

/-- Abstract ordered witness statement for arbitrary finite conflict
sets. Each selected edge has a private conflict, giving minimality.
Each unselected edge belongs to a private conflict of an earlier edge. -/
theorem ordered_multicut_witness (E : Finset ι) (D : Finset (Finset ι))
    {rank : ι → ℕ} (hrank : Function.Injective rank)
    (hnz : (∑ S ∈ cuts E D, (-1 : ℤ) ^ S.card) ≠ 0) :
    ∃ T ∈ cuts E D,
      (∀ s ∈ T, ∃ d ∈ D, d ∩ T = {s}) ∧
      ∀ e ∈ E, e ∉ T → ∃ s ∈ T, rank s < rank e ∧ ∃ d ∈ D, d ∩ T = {s} ∧ e ∈ d := by
  classical
  rw [← signed_partition E D hrank] at hnz
  obtain ⟨T, hT, hsum⟩ := exists_ne_zero_of_sum_ne_zero hnz
  obtain ⟨S, hS, _⟩ := exists_ne_zero_of_sum_ne_zero hsum
  refine ⟨T, hT, ?_, fun _ he he₀ => private_witness E T D rank hsum he he₀⟩
  intro s hs
  obtain ⟨d, hd, hp, _⟩ := (mem_filter.mp hS).2.2 s hs
  exact ⟨d, hd, hp⟩

end Multicut
end AKSChecks
end
