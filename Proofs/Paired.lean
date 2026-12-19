import Messages

/- Section 3. Finite sums for the paired exposure estimate. Labels in
the cover may be restricted to a finite support. A transition kernel
on that support is a restriction of a power, not a power of a restriction. -/
open Finset
noncomputable section
namespace AKSChecks.Paired

/-- Unscaled form of the paired cost estimate. u and v denote M_j/n
and M_h/n, d is the distance between the initial layers. -/
theorem absorption {δ u v g f : ℝ} {k l t d : ℕ}
    (hd : 0 < δ) (hu : 0 < u) (hv : 0 ≤ v)
    (hshift : u ≤ 2^d * v) (hl : k+l ≤ t) (ht : d ≤ t)
    (hg : max (δ^k) (Real.sqrt u) ≤ g) (hf : max (δ^l) (Real.sqrt v) ≤ f) :
    2^(k+l+d) * max (δ^(k+l)) u ≤ 2^(4*t) * (g*f) := by
  have hg0 := (pow_pos hd k).trans_le (le_max_left _ _ |>.trans hg)
  have hf0 := (pow_pos hd l).trans_le (le_max_left _ _ |>.trans hf)
  have h2 : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
  have hu' : Real.sqrt u ≤ 2^d * Real.sqrt v := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow, Real.sq_sqrt hv]
    exact ⟨by positivity, hshift.trans (mul_le_mul_of_nonneg_right (by nlinarith) hv)⟩
  have hm : max (δ^(k+l)) u ≤ 2^d * (g*f) := by
    apply max_le
    · rw [pow_add]
      exact (mul_le_mul (le_trans (le_max_left _ _) hg) (le_trans (le_max_left _ _) hf)
        (by positivity) hg0.le).trans (le_mul_of_one_le_left (by positivity) h2)
    · calc
        u = Real.sqrt u * Real.sqrt u := (Real.mul_self_sqrt hu.le).symm
        _ ≤ g * (2^d * f) := mul_le_mul (le_trans (le_max_right _ _) hg)
          (hu'.trans (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hf)
            (by positivity))) (by positivity) hg0.le
        _ = _ := by ring
  apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2:ℝ)^(k+l+d))).trans
  rw [← mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

/-- One partner, including l=0, f=1, b=1 for a fixed target. -/
theorem paired_cost {δ u v g f a b : ℝ} {k l s r d : ℕ}
    (hd : 0 < δ) (hu : 0 < u) (hv : 0 ≤ v) (ha : 0 < a) (hb : 0 < b)
    (hshift : u ≤ 2^d * v) (hl : k+l ≤ s+r) (ht : d ≤ s+r)
    (hg : max (δ^k) (Real.sqrt u) ≤ g) (hf : max (δ^l) (Real.sqrt v) ≤ f) :
    1 / ((2^(4*s) * a * g) * (2^(4*r) * b * f)) ≤
      (1/2:ℝ)^(k+l) * min (1 / δ^(k+l)) (1/u) * (1/a) * ((1/2:ℝ)^d / b) := by
  have hg0 := (pow_pos hd k).trans_le (le_max_left _ _ |>.trans hg)
  have hf0 := (pow_pos hd l).trans_le (le_max_left _ _ |>.trans hf)
  have hcost := absorption hd hu hv hshift hl ht hg hf
  have hm : 1 / max (δ^(k+l)) u = min (1 / δ^(k+l)) (1/u) := by
    rcases le_total (δ^(k+l)) u with h | h
    · rw [max_eq_right h, min_eq_right (one_div_le_one_div_of_le (by positivity) h)]
    · rw [max_eq_left h, min_eq_left (one_div_le_one_div_of_le hu h)]
  rw [← hm]
  calc
    _ ≤ 1 / ((2:ℝ)^(k+l+d) * max (δ^(k+l)) u * (a*b)) := by
      apply one_div_le_one_div_of_le (by positivity)
      apply (mul_le_mul_of_nonneg_right hcost (mul_pos ha hb).le).trans
      rw [mul_add, pow_add]
      exact le_of_eq (by ring)
    _ = _ := by rw [pow_add (2:ℝ) (k+l) d, div_pow, div_pow, one_pow, one_pow]; ring

section Kernel
variable {X I J : Type*} [Fintype X]

def pair (K : X → X → ℝ) (a b : X → ℝ) :=
  ∑ x, a x * ∑ y, K x y * b y

def mass (U : X → ℝ) := ∑ x, U x
def sqMass (U : X → ℝ) := ∑ x, U x ^ 2

theorem pair_mono {K : X → X → ℝ} (hK : ∀ x y, 0 ≤ K x y)
    {a b A B : X → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hA : ∀ x, a x ≤ A x) (hB : ∀ x, b x ≤ B x) : pair K a b ≤ pair K A B := by
  apply sum_le_sum
  intro x _
  exact mul_le_mul (hA x) (sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (hB y) (hK x y))
    (sum_nonneg fun y _ => mul_nonneg (hK x y) (hb y)) ((ha x).trans (hA x))

theorem pair_right (K : X → X → ℝ) (a : X → ℝ) (s : Finset J) (b : J → X → ℝ) :
    (∑ j ∈ s, pair K a (b j)) = pair K a (fun y => ∑ j ∈ s, b j y) := by
  unfold pair
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum, sum_comm]
  simp only [mul_sum]

theorem pair_left (K : X → X → ℝ) (b : X → ℝ) (s : Finset I) (a : I → X → ℝ) :
    (∑ i ∈ s, pair K (a i) b) = pair K (fun x => ∑ i ∈ s, a i x) b := by
  unfold pair
  rw [sum_comm]
  simp only [sum_mul]

/-- Partners may depend on the selected move. They need not coincide
with the partners used by the maximizing completion. -/
theorem two_families (S : Finset I) (P : I → Finset J)
    (a : I → X → ℝ) (b : I → J → X → ℝ) (U : X → ℝ)
    {K : X → X → ℝ} (hK : ∀ x y, 0 ≤ K x y)
    (ha : ∀ i ∈ S, ∀ x, 0 ≤ a i x)
    (hb : ∀ i ∈ S, ∀ j ∈ P i, ∀ x, 0 ≤ b i j x)
    (hA : ∀ x, ∑ i ∈ S, a i x ≤ U x)
    (hB : ∀ i ∈ S, ∀ x, ∑ j ∈ P i, b i j x ≤ U x) :
    ∑ i ∈ S, ∑ j ∈ P i, pair K (a i) (b i j) ≤ pair K U U := by
  have hu (x : X) : 0 ≤ U x := (sum_nonneg fun i hi => ha i hi x).trans (hA x)
  calc
    _ ≤ ∑ i ∈ S, pair K (a i) U := by
      apply sum_le_sum
      intro i hi
      rw [pair_right]
      exact pair_mono hK (ha i hi) (fun y => sum_nonneg fun j hj => hb i hi j hj y)
        (fun _ => le_rfl) (hB i hi)
    _ ≤ _ := by
      rw [pair_left]
      exact pair_mono hK (fun x => sum_nonneg fun i hi => ha i hi x) hu hA (fun _ => le_rfl)

theorem spectral_pair (K : X → X → ℝ) (U : X → ℝ) (μ : ℝ) {z : ℝ} (hz : 0 ≤ z)
    (hc : ∑ x, (∑ y, (K x y - μ) * U y)^2 ≤ z^2 * sqMass U) :
    pair K U U ≤ z * sqMass U + μ * (mass U)^2 := by
  let V (x : X) := ∑ y, (K x y - μ) * U y
  have hm : 0 ≤ sqMass U := sum_nonneg fun _ _ => sq_nonneg _
  have hbound : ∑ x, U x * V x ≤ z * sqMass U := by
    have hsq : (∑ x, U x * V x)^2 ≤ (z * sqMass U)^2 := by
      apply (sum_mul_sq_le_sq_mul_sq univ U V).trans
      apply (mul_le_mul_of_nonneg_left hc hm).trans
      change sqMass U * _ ≤ _
      exact le_of_eq (by ring)
    nlinarith [mul_nonneg hz hm]
  have he : pair K U U = (∑ x, U x * V x) + μ * (mass U)^2 := by
    have hv (x : X) : V x = (∑ y, K x y * U y) - μ * mass U := by
      simp only [V, sub_mul, sum_sub_distrib, mass, mul_sum]
    simp only [hv, mul_sub, sum_sub_distrib, ← sum_mul, pair, mass]
    ring
  rw [he]
  exact add_le_add_right hbound _

theorem pair_scale (K : X → X → ℝ) (a b : X → ℝ) (c d : ℝ) :
    pair K (fun x => c * a x) (fun x => d * b x) = c * d * pair K a b := by
  simp only [pair, mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

/-- The local bound for q_IJ/(c_I c_J) with a normalized partner. -/
theorem match_bound (K : X → X → ℝ) (α β : X → ℝ)
    {δ u v g f a b : ℝ} {k l s r d : ℕ}
    (hprob : 0 ≤ pair K α β)
    (hd : 0 < δ) (hu : 0 < u) (hv : 0 ≤ v) (ha : 0 < a) (hb : 0 < b)
    (hshift : u ≤ 2^d * v) (hl : k+l ≤ s+r) (ht : d ≤ s+r)
    (hg : max (δ^k) (Real.sqrt u) ≤ g) (hf : max (δ^l) (Real.sqrt v) ≤ f) :
    pair K α β / ((2^(4*s) * a * g) * (2^(4*r) * b * f)) ≤
      (1/2:ℝ)^(k+l) * min (1 / δ^(k+l)) (1/u) *
        pair K (fun x => 1/a * α x) (fun x => (1/2:ℝ)^d / b * β x) := by
  rw [pair_scale]
  have h := mul_le_mul_of_nonneg_left
    (paired_cost hd hu hv ha hb hshift hl ht hg hf) hprob
  rw [← mul_one_div]
  exact h.trans (le_of_eq (by ring))

/-- K l represents the power of order l+1. Set μ = 1/n in the root
block and μ = 0 in a lifted block. The parameter u is M_j/n. -/
theorem selected_energy (S : Finset I) (P : ℕ → I → Finset J) (L : ℕ)
    (a : I → X → ℝ) (b : ℕ → I → J → X → ℝ) (U : X → ℝ)
    (K : ℕ → X → X → ℝ) (A : I → ℝ)
    {δ u μ : ℝ} (hd : 0 < δ) (hu : 0 < u) (hm : 0 ≤ μ)
    (hK : ∀ l < L, ∀ x y, 0 ≤ K l x y)
    (ha : ∀ i ∈ S, ∀ x, 0 ≤ a i x)
    (hb : ∀ l < L, ∀ i ∈ S, ∀ j ∈ P l i, ∀ x, 0 ≤ b l i j x)
    (hA : ∀ x, ∑ i ∈ S, a i x ≤ U x)
    (hB : ∀ l < L, ∀ i ∈ S, ∀ x, ∑ j ∈ P l i, b l i j x ≤ U x)
    (hc : ∀ l < L, ∑ x, (∑ y, (K l x y - μ) * U y)^2 ≤
      (δ^(l+1))^2 * sqMass U)
    (hmoves : ∀ i ∈ S, A i ≤ ∑ l ∈ range L,
      ((1/2:ℝ)^(l+1) * min (1 / δ^(l+1)) (1/u)) *
        ∑ j ∈ P l i, pair (K l) (a i) (b l i j)) :
    ∑ i ∈ S, A i ≤ sqMass U + (1/u) * (μ * (mass U)^2) := by
  have hs : 0 ≤ sqMass U := sum_nonneg fun _ _ => sq_nonneg _
  apply (sum_le_sum hmoves).trans
  rw [sum_comm]
  let c := sqMass U + (1/u) * (μ * (mass U)^2)
  have hc0 : 0 ≤ c := by unfold c; positivity
  apply le_trans _ (mul_le_of_le_one_left hc0 (Messages.half_sum L))
  rw [sum_mul]
  apply sum_le_sum
  intro l hl
  have h := mem_range.mp hl
  have ht := two_families S (P l) a (b l) U (hK l h) ha (hb l h) hA (hB l h)
  have hp := spectral_pair (K l) U μ (by positivity : 0 ≤ δ^(l+1)) (hc l h)
  rw [← mul_sum, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul_of_nonneg_left (ht.trans hp) (by positivity)).trans
  unfold c
  rw [mul_add]
  apply add_le_add
  · rw [← mul_assoc]
    apply mul_le_of_le_one_left hs
    apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
    exact le_of_eq (one_div_mul_cancel (by positivity))
  · exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)

theorem aggregate_mass {G : Type*} (groups : Finset G)
    (U : G → X → ℝ) (extra : G → ℝ) {m : ℝ}
    (hU : ∀ g ∈ groups, ∀ x, 0 ≤ U g x ∧ U g x ≤ 4)
    (hmass : ∑ g ∈ groups, mass (U g) ≤ 18*m)
    (hextra : ∑ g ∈ groups, extra g ≤ 24*m) :
    ∑ g ∈ groups, (sqMass (U g) + extra g) ≤ 96 * m := by
  have h (g : G) (hg : g ∈ groups) : sqMass (U g) ≤ 4 * mass (U g) := by
    unfold sqMass mass
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    obtain ⟨h1,h2⟩ := hU g hg x
    nlinarith
  have hs := sum_le_sum h
  rw [← mul_sum] at hs
  rw [sum_add_distrib]
  linarith

end Kernel

/-- A weighted union bound, with no disjointness assumption. -/
theorem union_bound {Ω A : Type*} (s : Finset Ω) (v : Ω → ℝ) (hv : ∀ x, 0 ≤ v x)
    (J : Finset A) (t : A → Finset Ω) (cover : ∀ x ∈ s, ∃ j ∈ J, x ∈ t j) :
    ∑ x ∈ s, v x ≤ ∑ j ∈ J, ∑ x ∈ t j, v x := by
  classical
  calc
    _ ≤ ∑ x ∈ s, ∑ j ∈ J, if x ∈ t j then v x else 0 := by
      apply sum_le_sum
      intro x hx
      obtain ⟨j, hj, ht⟩ := cover x hx
      have hb := single_le_sum (f := fun i => if x ∈ t i then v x else 0)
        (fun i _ => by dsimp; split <;> simp [hv]) hj
      simpa only [if_pos ht] using hb
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      rw [sum_ite_mem]
      exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun x _ _ => hv x)

/-- Outcomes are complete labelings. A cylinder specifies only the
exposed labels, whereas good also requires a successful continuation.
The distinct actions at h may have overlapping successful events. -/
structure Process (Ω H A : Type*) where
  wt : Ω → ℝ
  cyl : H → Finset Ω
  good : H → Finset Ω
  moves : H → Finset A
  next : H → A → Finset H
  remaining : H → ℝ
  spent : H → A → ℝ
  q : H → A → ℝ
  rank : H → ℕ

namespace Process
variable {Ω H A : Type*} (p : Process Ω H A)
def prob (s : Finset Ω) := ∑ x ∈ s, p.wt x
def scale (h : H) := p.prob (p.cyl h) * p.remaining h
def Z (h : H) := p.prob (p.good h) / p.scale h
def factor (h : H) := ∑ a ∈ p.moves h, p.q h a / p.spent h a

structure Valid : Prop where
  wt0 : ∀ x, 0 ≤ p.wt x
  live : ∀ h, 0 < p.prob (p.cyl h)
  sub : ∀ h, p.good h ⊆ p.cyl h
  pos : ∀ h, 0 < p.remaining h
  terminal : ∀ h, p.rank h = 0 → p.remaining h = 1
  pay : ∀ h, ∀ a ∈ p.moves h, 0 < p.spent h a
  match0 : ∀ h, ∀ a ∈ p.moves h, 0 ≤ p.q h a
  cover : ∀ h, 0 < p.rank h → ∀ x ∈ p.good h,
    ∃ a ∈ p.moves h, ∃ t ∈ p.next h a, x ∈ p.good t
  smaller : ∀ h, ∀ a ∈ p.moves h, ∀ t ∈ p.next h a, p.rank t < p.rank h
  remove : ∀ h, ∀ a ∈ p.moves h, ∀ t ∈ p.next h a,
    p.remaining t = p.remaining h / p.spent h a
  matchMass : ∀ h, ∀ a ∈ p.moves h,
    ∑ t ∈ p.next h a, p.prob (p.cyl t) ≤ p.q h a * p.prob (p.cyl h)

variable {p} (v : p.Valid)
include v

theorem scale_pos (h : H) : 0 < p.scale h := mul_pos (v.live h) (v.pos h)
theorem Z_nonneg (h : H) : 0 ≤ p.Z h :=
  div_nonneg (sum_nonneg fun x _ => v.wt0 x) (scale_pos v h).le

theorem one_step (h : H) (hr : 0 < p.rank h) {M : ℝ} (hm : 0 ≤ M)
    (hmax : ∀ a ∈ p.moves h, ∀ t ∈ p.next h a, p.Z t ≤ M) :
    p.Z h ≤ p.factor h * M := by
  classical
  apply (div_le_iff₀ (scale_pos v h)).mpr
  let events (a : A) := (p.next h a).biUnion p.good
  have hc : ∀ x ∈ p.good h, ∃ a ∈ p.moves h, x ∈ events a := by
    intro x hx
    obtain ⟨a, ha, hn⟩ := v.cover h hr x hx
    exact ⟨a,ha,mem_biUnion.mpr hn⟩
  apply (union_bound (p.good h) p.wt v.wt0 (p.moves h) events hc).trans
  unfold factor
  rw [sum_mul, sum_mul]
  apply sum_le_sum
  intro a ha
  apply (union_bound (events a) p.wt v.wt0 (p.next h a) p.good
    (fun _ hx => mem_biUnion.mp hx)).trans
  have hp := v.pay h a ha
  have hrem := v.pos h
  calc
    _ ≤ ∑ t ∈ p.next h a, (M * (p.remaining h / p.spent h a)) * p.prob (p.cyl t) := by
      apply sum_le_sum
      intro t ht
      have hZ := (div_le_iff₀ (scale_pos v t)).mp (hmax a ha t ht)
      rw [scale, v.remove h a ha t ht] at hZ
      exact hZ.trans (le_of_eq (by ring))
    _ ≤ _ := by
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left (v.matchMass h a ha) (by positivity)).trans
      unfold scale
      exact le_of_eq (by ring)

theorem maximizing_step (h : H) (hr : 0 < p.rank h) (hz : 0 < p.Z h) :
    ∃ a ∈ p.moves h, ∃ t ∈ p.next h a,
      0 < p.Z t ∧ p.Z h ≤ p.factor h * p.Z t := by
  classical
  have hn : (p.good h).Nonempty := by
    by_contra hempty
    rw [Z, not_nonempty_iff_eq_empty.mp hempty, prob, sum_empty, zero_div] at hz
    exact lt_irrefl _ hz
  obtain ⟨x,hx⟩ := hn
  obtain ⟨a,ha,t,ht,_⟩ := v.cover h hr x hx
  let S := (p.moves h).biUnion (p.next h)
  have hS : S.Nonempty := ⟨t, mem_biUnion.mpr ⟨a,ha,ht⟩⟩
  obtain ⟨z,hzS,hmax⟩ := exists_max_image S p.Z hS
  obtain ⟨b,hb,hbz⟩ := mem_biUnion.mp hzS
  have hle := one_step v h hr (Z_nonneg v z)
    (fun i hi u hu => hmax u (mem_biUnion.mpr ⟨i,hi,hu⟩))
  have hnon : 0 ≤ p.factor h := sum_nonneg fun i hi => div_nonneg (v.match0 h i hi) (v.pay h i hi).le
  exact ⟨b,hb,z,hbz,pos_of_mul_pos_right (hz.trans_le hle) hnon,hle⟩

/-- The set records nonterminal moves. The inductive proof retains their
order. Strict rank decrease ensures no history is charged twice. -/
inductive Completion (p : Process Ω H A) [DecidableEq H] : H → Finset H → Prop
  | stop (h) (hr : p.rank h = 0) (hz : 0 < p.Z h) : Completion p h ∅
  | step {h a t S} (hr : 0 < p.rank h) (ha : a ∈ p.moves h) (ht : t ∈ p.next h a)
      (hz : 0 < p.Z h) (tail : Completion p t S) : Completion p h (insert h S)

variable [DecidableEq H]
theorem completion_rank {h : H} {S : Finset H} (c : p.Completion h S) :
    ∀ t ∈ S, p.rank t ≤ p.rank h := by
  induction c with
  | stop => simp
  | @step h a t S _ ha ht _ _ ih =>
    intro z hz
    rcases mem_insert.mp hz with rfl | hs
    · exact le_rfl
    · exact (ih z hs).trans (v.smaller h a ha t ht).le

theorem select_completion (h : H) (hz : 0 < p.Z h) :
    ∃ S, p.Completion h S ∧ p.Z h ≤ ∏ z ∈ S, p.factor z := by
  suffices ∀ n : ℕ, ∀ y : H, p.rank y = n → 0 < p.Z y →
      ∃ S, p.Completion y S ∧ p.Z y ≤ ∏ z ∈ S, p.factor z from
    this _ h rfl hz
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hyn hy
    by_cases hstop : p.rank y = 0
    · refine ⟨∅, .stop y hstop hy, ?_⟩
      rw [prod_empty, Z, div_le_one (scale_pos v y), scale, v.terminal y hstop, mul_one]
      exact sum_le_sum_of_subset_of_nonneg (v.sub y) (fun x _ _ => v.wt0 x)
    have hr := Nat.pos_of_ne_zero hstop
    obtain ⟨a,ha,t,ht,hz',hle⟩ := maximizing_step v y hr hy
    have hsmall := v.smaller y a ha t ht
    obtain ⟨S,hS,hprod⟩ := ih (p.rank t) (hyn ▸ hsmall) t rfl hz'
    have hnot : y ∉ S := fun hmem => (not_le.mpr hsmall) (completion_rank v hS y hmem)
    refine ⟨insert y S, .step hr ha ht hy hS, ?_⟩
    rw [prod_insert hnot]
    exact hle.trans (mul_le_mul_of_nonneg_left hprod
      (sum_nonneg fun i hi => div_nonneg (v.match0 y i hi) (v.pay y i hi).le))

theorem record_bound (h : H) (charge : H → ℝ) (budget : ℝ)
    (fee : ∀ z, p.factor z ≤ Real.exp (charge z))
    (cap : ∀ S, p.Completion h S → ∑ z ∈ S, charge z ≤ budget) :
    p.prob (p.good h) ≤ Real.exp budget * (p.prob (p.cyl h) * p.remaining h) := by
  apply (div_le_iff₀ (scale_pos v h)).mp
  change p.Z h ≤ _
  rcases (Z_nonneg v h).eq_or_lt with he | hz
  · rw [← he]; exact (Real.exp_pos _).le
  obtain ⟨S,hS,hprod⟩ := select_completion v h hz
  apply hprod.trans
  apply le_trans _ (Real.exp_le_exp.mpr (cap S hS))
  rw [Real.exp_sum]
  exact prod_le_prod (fun z _ => sum_nonneg fun i hi =>
    div_nonneg (v.match0 z i hi) (v.pay z i hi).le) (fun z _ => fee z)

end Process
end AKSChecks.Paired
end
