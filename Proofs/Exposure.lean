import Walk
import Profile

/- A conditional finite-space formulation of the paired exposure argument.
A slice holds all selected segments for one block and one starting layer.
Its partner set includes every available move at the corresponding history. -/
open Finset
noncomputable section
namespace AKSChecks.Paired

structure Start (X : Type*) where
  law : X → ℝ
  len : ℕ
  vol : ℕ
  size : ℝ
  gain : ℝ

namespace Start
variable {X : Type*} (s : Start X)
def cost := 2^(4*s.vol) * s.size * s.gain
def source (x : X) := 1 / s.size * s.law x
def target (d : ℕ) (x : X) := (1/2:ℝ)^d / s.size * s.law x
structure Fits (δ u : ℝ) : Prop where
  law0 : ∀ x, 0 ≤ s.law x
  length : s.len ≤ s.vol
  size0 : 0 < s.size
  lower : max (δ^s.len) (Real.sqrt u) ≤ s.gain

def fixed [DecidableEq X] (y : X) : Start X :=
  ⟨fun x => if x = y then 1 else 0, 0, 0, 1, 1⟩

theorem fixed_fits [DecidableEq X] (y : X) {δ u : ℝ} (hu : u ≤ 1) :
    (fixed y).Fits δ u := by
  refine ⟨fun x => ?_, le_rfl, zero_lt_one, ?_⟩
  · simp [fixed]; split <;> norm_num
  · simp only [fixed, pow_zero, max_le_iff, Real.sqrt_le_iff]; exact ⟨le_rfl,zero_le_one, by simpa⟩

/-- Supply the actual path tail to the budget theorem. -/
theorem path_fits {ι : Type*} {δ u : ℝ} {r : ℕ}
    (tail : Finset ι) (g : ι → ℝ) (law : X → ℝ) (a : ℝ) (t : ℕ)
    (hd : 0 < δ) (h1 : δ ≤ 1) (hu : 0 ≤ u) (hk : tail.card ≤ r)
    (hf : ∀ e ∈ tail, δ ≤ g e) (hg : gamma δ u r < 1)
    (hlaw : ∀ x, 0 ≤ law x) (ha : 0 < a) (ht : tail.card+1 ≤ t) :
    (Start.mk law (tail.card+1) t a (gamma δ u r * ∏ e ∈ tail, g e)).Fits δ u := by
  obtain ⟨hprod,hmax⟩ := path_budget tail g hd h1 hu hk hf hg
  exact ⟨hlaw,ht,ha,hmax.trans hprod⟩
end Start

structure Slice (X H A : Type*) where
  members : Finset H
  partners : ℕ → H → Finset A
  L : ℕ
  K : X → X → ℝ
  U : X → ℝ
  δ : ℝ
  u : ℝ
  μ : ℝ
  left : H → Start X
  right : H → A → Start X
  dist : H → A → ℕ
  ratio : H → A → ℝ

namespace Slice
variable {Ω H A X : Type*} [Fintype X] (s : Slice X H A) (p : Process Ω H A)

structure Realizes : Prop where
  hd : 0 < s.δ
  hu : 0 < s.u
  hm : 0 ≤ s.μ
  nonneg : ∀ x y, 0 ≤ s.K x y
  symm : ∀ x y, s.K x y = s.K y x
  row : ∀ x, ∑ z, s.K x z * s.μ = s.μ
  idemp : (∑ _ : X, s.μ * s.μ) = s.μ
  spec : ∀ f, sqMass (op (fun x y => s.K x y - s.μ) f) ≤ s.δ^2 * sqMass f
  eligible : ∀ h ∈ s.members, ∀ a ∈ p.moves h, ∃ l < s.L, a ∈ s.partners l h
  allowed : ∀ l < s.L, ∀ h ∈ s.members, s.partners l h ⊆ p.moves h
  index : ∀ l < s.L, ∀ h ∈ s.members, ∀ a ∈ s.partners l h,
    (s.left h).len + (s.right h a).len = l+1
  first : ∀ h ∈ s.members, (s.left h).Fits s.δ s.u
  other : ∀ h ∈ s.members, ∀ a ∈ p.moves h, (s.right h a).Fits s.δ (s.ratio h a)
  ratio0 : ∀ h ∈ s.members, ∀ a ∈ p.moves h, 0 ≤ s.ratio h a
  shift : ∀ h ∈ s.members, ∀ a ∈ p.moves h, s.u ≤ 2^(s.dist h a) * s.ratio h a
  close : ∀ h ∈ s.members, ∀ a ∈ p.moves h,
    s.dist h a ≤ (s.left h).vol + (s.right h a).vol
  charge : ∀ h ∈ s.members, ∀ a ∈ p.moves h, p.spent h a = (s.left h).cost * (s.right h a).cost
  collisionLaw : ∀ h ∈ s.members, ∀ a ∈ p.moves h,
    p.q h a = ∑ x, iter s.K (s.left h).law (s.left h).len x *
      iter s.K (s.right h a).law (s.right h a).len x
  selected : ∀ x, ∑ h ∈ s.members, (s.left h).source x ≤ s.U x
  offered : ∀ l < s.L, ∀ h ∈ s.members, ∀ x,
    ∑ a ∈ s.partners l h, (s.right h a).target (s.dist h a) x ≤ s.U x

variable {s p} (v : p.Valid) (b : s.Realizes p)
include v b

theorem factor_sum (h : H) (hh : h ∈ s.members) :
    p.factor h ≤ ∑ l ∈ range s.L,
    ((1/2:ℝ)^(l+1) * min (1 / s.δ^(l+1)) (1/s.u)) *
    ∑ a ∈ s.partners l h, pair (stepPower s.K l) (s.left h).source
      ((s.right h a).target (s.dist h a)) := by
  classical
  have cov : ∀ a ∈ p.moves h, ∃ l ∈ range s.L, a ∈ s.partners l h := by
    intro a ha
    obtain ⟨l,hl,hm⟩ := b.eligible h hh a ha
    exact ⟨l,mem_range.mpr hl,hm⟩
  let f (a : A) := if a ∈ p.moves h then p.q h a / p.spent h a else 0
  have hf (a : A) : 0 ≤ f a := by
    unfold f
    split
    next hm => exact div_nonneg (v.match0 _ _ hm) (v.pay _ _ hm).le
    exact le_rfl
  have he : p.factor h = ∑ a ∈ p.moves h, f a :=
    sum_congr rfl fun a ha => (if_pos ha).symm
  rw [he]
  apply (union_bound _ f hf _ _ cov).trans
  apply sum_le_sum
  intro l hl
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  have ha' := b.allowed l (mem_range.mp hl) h hh ha
  have heq := b.index l (mem_range.mp hl) h hh a ha
  have hq := (b.collisionLaw h hh a ha').trans
    (collision_pair s.K b.symm _ _ heq)
  have h0 := v.match0 h a ha'
  rw [hq] at h0
  have hleft := b.first h hh
  have hright := b.other h hh a ha'
  have ht := match_bound _ _ _ h0 b.hd b.hu (b.ratio0 h hh a ha')
    hleft.size0 hright.size0 (b.shift h hh a ha') (Nat.add_le_add hleft.length hright.length)
    (b.close h hh a ha') hleft.lower hright.lower
  rw [heq] at ht
  rw [show f a = p.q h a / p.spent h a from if_pos ha', hq, b.charge h hh a ha']
  exact ht

theorem energy_bound : ∑ h ∈ s.members, p.factor h ≤
    sqMass s.U + (1/s.u) * (s.μ * (mass s.U)^2) := by
  have hcol (y : X) : ∑ z, s.μ * s.K z y = s.μ := by
    apply Eq.trans _ (b.row y)
    apply sum_congr rfl
    intro z _
    rw [b.symm z y, mul_comm]
  apply selected_energy s.members s.partners s.L (fun h => (s.left h).source)
    (fun _ h a => (s.right h a).target (s.dist h a)) s.U (stepPower s.K) p.factor
    b.hd b.hu b.hm (fun l _ => power_nonneg b.nonneg l) _ _ b.selected b.offered
    (fun l _ => spectral_powers _ _ b.row hcol b.idemp b.spec s.U l) (factor_sum v b)
  · intro h hh x
    have H := b.first h hh
    exact mul_nonneg (one_div_nonneg.mpr H.size0.le) (H.law0 x)
  · intro l hl h hh a ha x
    have H := b.other h hh a (b.allowed l hl h hh ha)
    exact mul_nonneg (div_nonneg (by positivity) H.size0.le) (H.law0 x)
end Slice

open Profile
namespace Process
variable {Ω H A : Type*} {p : Process Ω H A} [DecidableEq H]
variable {B : Type*} {X : B → Type*} [DecidableEq B] [Fintype B]
  [∀ b, Fintype (X b)] [∀ b, DecidableEq (X b)]

/-- Data from a single completion. The mass of each target set is
accounted for only once, even if a move admits many partners. -/
structure Accounting (p : Process Ω H A) (S : Finset H)
    (B : Type*) (X : B → Type*) [DecidableEq B] [Fintype B]
    [∀ b, Fintype (X b)] [∀ b, DecidableEq (X b)]
    (m : ℝ) (segment : H → Bool) where
  targets : Targets B X
  J : Finset ℤ
  occ : targets.Occupancy m
  active : ∀ j ∈ J, 0 < targets.M j
  group : (b : B) → ℤ → Slice (X b) H A
  uses : ∀ j ∈ J, ∀ b, (group b j).Realizes p
  labels : ∀ j ∈ J, ∀ b, (group b j).U = targets.U b j
  ratio : ∀ j ∈ J, ∀ b, (group b j).u = targets.u j
  flat : ∀ j ∈ J, ∀ b, (group b j).μ = targets.μ b
  cover : ∀ h ∈ S, segment h = true → ∃ j ∈ J, ∃ b, h ∈ (group b j).members

variable {S : Finset H} {m : ℝ} {segment : H → Bool}

theorem segments_budget (v : p.Valid) (a : Accounting p S B X m segment) :
    ∑ h ∈ S, (if segment h then p.factor h else 0) ≤ 96*m := by
  classical
  let byLayer (j : ℤ) := univ.biUnion (fun b => (a.group b j).members)
  have cov : ∀ h ∈ S.filter (fun z => segment z), ∃ j ∈ a.J, h ∈ byLayer j := by
    intro h hh
    obtain ⟨hS,hseg⟩ := mem_filter.mp hh
    obtain ⟨j,hj,b,hb⟩ := a.cover h hS hseg
    exact ⟨j,hj,mem_biUnion.mpr ⟨b,mem_univ _,hb⟩⟩
  have fp (h : H) : 0 ≤ p.factor h :=
    sum_nonneg fun i hi => div_nonneg (v.match0 h i hi) (v.pay h i hi).le
  rw [← sum_filter]
  apply (union_bound _ _ fp _ _ cov).trans
  apply le_trans _ (Targets.target_budget a.occ a.J a.active)
  apply sum_le_sum
  intro j hj
  apply (union_bound (byLayer j) p.factor fp univ
    (fun b => (a.group b j).members) (fun _ hi => mem_biUnion.mp hi)).trans
  apply sum_le_sum
  intro b _
  have he := Slice.energy_bound v (a.uses j hj b)
  rw [a.labels j hj b, a.ratio j hj b, a.flat j hj b] at he
  exact he

/-- The accounting is allowed to depend on the complete successful
history, while each factor was computed using all available actions. -/
theorem paired_record (v : p.Valid) (h : H) (segment : H → Bool)
    (tax : H → ℝ) (F : ℝ)
    (other : ∀ z, segment z = false → p.factor z ≤ Real.exp (tax z))
    (spent : ∀ C, p.Completion h C →
      ∑ z ∈ C, (if segment z then 0 else tax z) ≤ F)
    (data : ∀ C, p.Completion h C → Nonempty (Accounting p C B X m segment)) :
    p.prob (p.good h) ≤ Real.exp (96*m + F) * (p.prob (p.cyl h) * p.remaining h) := by
  let charge (z : H) := (if segment z then p.factor z else 0) + (if segment z then 0 else tax z)
  apply record_bound v h charge
  · intro z
    cases he : segment z with
    | false => simpa [charge,he] using other z he
    | true =>
      simp only [charge,he,if_true,add_zero]
      exact le_trans (by linarith : p.factor z ≤ p.factor z + 1) (Real.add_one_le_exp _)
  · intro C hc
    obtain ⟨a⟩ := data C hc
    unfold charge
    rw [sum_add_distrib]
    exact add_le_add (segments_budget v a) (spent C hc)

end Process

/-- Restore the remaining factors and sum over records. The outcome
event E may in particular be the nonvanishing of the signed multicut sum. -/
theorem sum_records {Ω I : Type*} (R : Finset I) (E : Finset Ω)
    (wt : Ω → ℝ) (hw : ∀ x, 0 ≤ wt x) (events : I → Finset Ω)
    (cover : ∀ x ∈ E, ∃ i ∈ R, x ∈ events i)
    (remaining : I → ℝ) {m F D G c r : ℝ}
    (hd : 0 ≤ D) (hg : 0 ≤ G)
    (card : (R.card : ℝ) ≤ Real.exp (r*m))
    (cost : ∀ i ∈ R, remaining i ≤ Real.exp (c*m) * (D * G))
    (bound : ∀ i ∈ R, ∑ x ∈ events i, wt x ≤ Real.exp (96*m + F) * remaining i) :
    ∑ x ∈ E, wt x ≤ Real.exp ((r+c+96)*m + F) * (D * G) := by
  apply (union_bound E wt hw R events cover).trans
  apply (sum_le_sum (s := R) fun i hi =>
    (bound i hi).trans (mul_le_mul_of_nonneg_left (cost i hi) (Real.exp_pos _).le)).trans
  rw [sum_const, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right card (by positivity)).trans
  rw [show (r+c+96)*m + F = r*m + (96*m + F) + c*m by ring, Real.exp_add (r*m + (96*m + F)) (c*m), Real.exp_add (r*m) (96*m+F)]
  exact le_of_eq (by ring)

/-- A record family for a fixed choice of edge types. The combinatorial
construction of the family from a layered tree is a separate obligation. -/
theorem finite_exposure {Ω I H A B : Type*} {X : B → Type*} [DecidableEq H]
    [DecidableEq B] [Fintype B] [∀ b, Fintype (X b)] [∀ b, DecidableEq (X b)]
    (R : Finset I) (E : Finset Ω) (wt : Ω → ℝ) (hw : ∀ x, 0 ≤ wt x)
    (p : I → Process Ω H A) (init : I → H) (segment : I → H → Bool) (tax : I → H → ℝ)
    {m f D G c r : ℝ} (hd : 0 ≤ D) (hg : 0 ≤ G)
    (card : (R.card : ℝ) ≤ Real.exp (r*m))
    (cover : ∀ x ∈ E, ∃ i ∈ R, x ∈ (p i).good (init i))
    (same : ∀ i ∈ R, (p i).wt = wt)
    (norm : ∀ i ∈ R, (p i).prob ((p i).cyl (init i)) = 1)
    (cost : ∀ i ∈ R, (p i).remaining (init i) ≤ Real.exp (c*m) * (D * G))
    (valid : ∀ i ∈ R, (p i).Valid)
    (other : ∀ i ∈ R, ∀ z, segment i z = false → (p i).factor z ≤ Real.exp (tax i z))
    (spent : ∀ i ∈ R, ∀ C, (p i).Completion (init i) C →
      ∑ z ∈ C, (if segment i z then 0 else tax i z) ≤ f*m)
    (data : ∀ i ∈ R, ∀ C, (p i).Completion (init i) C →
      Nonempty (Process.Accounting (p i) C B X m (segment i))) :
    ∑ x ∈ E, wt x ≤ Real.exp ((r+c+96+f)*m) * (D * G) := by
  rw [add_mul (r+c+96) f]
  apply sum_records R E wt hw (fun i => (p i).good (init i)) cover
    (fun i => (p i).remaining (init i)) hd hg card cost
  intro i hi
  have h := Process.paired_record (valid i hi) (init i) (segment i)
    (tax i) (f*m) (other i hi) (spent i hi) (data i hi)
  rw [norm i hi, one_mul, Process.prob, same i hi] at h
  exact h

end AKSChecks.Paired
end
