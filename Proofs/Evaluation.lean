import Lists
import Profile

/- Transfer from the evaluated complex recursion to the ordered-list
calculation. All integers representing a position or a height are
zero-based. The interval of width k is [lo,lo+k] and has k+1 layers. -/
open Finset
noncomputable section
namespace AKSChecks.Messages

def doubled (l : ℤ) (k : ℕ) (mark : Bool) : Finset ℤ :=
  Icc (2*l - if mark then 1 else 0) (2*(l+k)+1)

theorem doubled_intersection (l h : ℤ) (k r : ℕ) (a b : Bool) :
    (∃ z, z ∈ doubled l k a ∧ z ∈ doubled h r b) ↔
      (l ≤ h+r ∧ h ≤ l+k) ∨ (l+k+1 = h ∧ b = true) ∨ (h+r+1 = l ∧ a = true) := by
  simp only [doubled,mem_Icc]
  constructor
  · rintro ⟨z,hz,hz'⟩
    cases a <;> cases b <;> simp_all <;> omega
  · intro ht
    refine ⟨max (2*l - if a then 1 else 0) (2*h - if b then 1 else 0), ?_⟩
    cases a <;> cases b <;> simp_all <;> omega

theorem local_root (Z : ℤ → ℂ) (hz : ∀ i, ‖Z i‖ = 2)
    (l : ℤ) (k : ℕ) (a : Bool) :
    ‖∏ i ∈ doubled l k a, Z i‖ ≤ 8^(k+1) := by
  have hc : (doubled l k a).card ≤ 3*(k+1) := by
    rw [doubled, Int.card_Icc]
    cases a <;> simp <;> omega
  rw [norm_prod]
  simp only [hz, prod_const]
  apply (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hc).trans
  rw [pow_mul]
  norm_num

namespace Data
variable {T X : Type*} [Fintype X] (d : Data X T)

/-- The child contribution is the actual complex number used in g. -/
def child (ξ : ℤ → ℕ → ℕ → X → ℂ) (i : ℤ) (x : X) (p : ℕ) (y : Child T) :=
  ξ i y.1 p x * sent d.W (tau d.δ (d.u i) y.1) (d.g i y.1) y.2 x /
    (((p:ℝ)+1 : ℝ) : ℂ)

def evalList (f : ℕ → Child T → ℂ) : ℕ → List (Child T) → ℂ
  | _, [] => 1
  | p, y::w => f p y * evalList f (p+1) w

theorem list_norm (ξ : ℤ → ℕ → ℕ → X → ℂ)
    (hξ : ∀ i u p x, ‖ξ i u p x‖ = d.R i u p x)
    (i : ℤ) (x : X) (p : ℕ) (z : List (Child T)) :
    ‖evalList (d.child ξ i x) p z‖^2 = Words.weight (d.entry i x) p z := by
  induction z generalizing p with
  | nil => simp [evalList, Words.weight]
  | cons y z ih =>
    rw [evalList, norm_mul, mul_pow, ih, Words.weight, child, norm_div, norm_mul,
      hξ, Complex.norm_of_nonneg (by positivity), div_pow, mul_pow, entry]
    ring

/-- The description of a rooted type uses an interval, one bit and
one ordered list for each layer. No summation estimate is part of it. -/
structure TreeTypes where
  width : T → ℕ
  lo : T → ℤ
  mark : T → Bool
  children : T → ℕ → List (Child T)
  P : ℕ
  short : ∀ j r, ∀ t ∈ d.types j r, width t < d.K
  incoming : ∀ j r, ∀ t ∈ d.types j r, lo t ≤ j ∧ j ≤ lo t + width t
  unique : ∀ j r, ∀ t ∈ d.types j r, ∀ u ∈ d.types j r,
    width t = width u → lo t = lo u → mark t = mark u →
    (∀ i ≤ width t, children t i = children u i) → t = u
  below : ∀ j r, ∀ t ∈ d.types j r, ∀ i ≤ width t,
    (children t i).length ≤ P ∧ ∀ y ∈ children t i,
      y.1 < r ∧ y.2 ∈ d.types (lo t + i) y.1
  height : ∀ j r, ∀ t ∈ d.types j (r+1),
    ∃ i ≤ width t, ∃ y ∈ children t i, y.1 = r

namespace TreeTypes
open Words
variable {d} (t : d.TreeTypes)

def byInterval (j : ℤ) (r k a : ℕ) : Finset T := by
  classical
  exact (d.types j r).filter fun u => t.width u = k ∧ t.lo u = j-a

def description (k : ℕ) (u : T) : Code (Child T) k :=
  (t.mark u, fun i => t.children u i)

structure Evaluation where
  L : ℝ
  large : 1024 ≤ L
  scale : d.q = 512 / L^2
  Z : ℤ → X → ℂ
  ξ : ℤ → ℕ → ℕ → X → ℂ
  hz : ∀ i x, ‖Z i x‖ = 2
  hξ : ∀ i u p x, ‖ξ i u p x‖ = d.R i u p x
  recursion : ∀ j r, ∀ u ∈ d.types j r, ∀ x,
    d.g j r u x =
      ((∏ i ∈ doubled (t.lo u) (t.width u) (t.mark u), Z i x) /
      ((L:ℂ)^(t.width u + 1))) *
      ∏ i : Fin (t.width u + 1), evalList (d.child ξ (t.lo u + i) x) 0 (t.children u i)

variable {t} (e : t.Evaluation)
include e

theorem scale_bounds : 0 ≤ d.q ∧ d.q ≤ 1/2048 := by
  rw [e.scale]
  have hL := e.large
  have hp : 0 < e.L := by linarith
  refine ⟨by positivity, (div_le_div_iff₀ (by positivity) (by norm_num)).mpr ?_⟩
  nlinarith

theorem evaluation_bound (j : ℤ) (r : ℕ) (u : T) (hu : u ∈ d.types j r) (x : X) :
    ‖d.g j r u x‖^2 ≤ (d.q/8)^(t.width u+1) *
      ∏ i : Fin (t.width u+1),
        weight (d.entry (t.lo u + i) x) 0 (t.children u i) := by
  have hL : 0 < e.L := by linarith [e.large]
  rw [e.recursion j r u hu x, norm_mul, mul_pow, norm_div, norm_pow,
    Complex.norm_of_nonneg hL.le, norm_prod (univ : Finset (Fin (t.width u+1))), ← prod_pow]
  simp only [list_norm d e.ξ e.hξ]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun i _ => weight_pos (d.entry_pos _ _) _ _)
  apply (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
    (local_root (fun i => e.Z i x) (fun i => e.hz i x) _ _ _) (pow_nonneg hL.le _)) 2).trans
  rw [← div_pow, ← pow_mul, Nat.mul_comm (t.width u+1) 2, pow_mul, e.scale]
  apply le_of_eq
  congr 1
  rw [div_pow]
  ring

def toEncoding (e : t.Evaluation) : d.Encoding where
  maxList := t.P
  bucket := t.byInterval
  code := fun _ _ k _ => t.description k
  cover := by
    intro j r u hu
    obtain ⟨ha,hb⟩ := t.incoming j r u hu
    refine ⟨t.width u,t.short j r u hu,(j-t.lo u).toNat,by omega,?_⟩
    exact mem_filter.mpr ⟨hu,rfl,by omega⟩
  inj := by
    intro j r k a u hu v hv hcode
    obtain ⟨hum,huk,hul⟩ := mem_filter.mp hu
    obtain ⟨hvm,hvk,hvl⟩ := mem_filter.mp hv
    apply t.unique j r u hum v hvm (huk.trans hvk.symm) (hul.trans hvl.symm)
      (congrArg Prod.fst hcode)
    intro i hi
    exact congrFun (congrArg Prod.snd hcode) ⟨i,by omega⟩
  nil := by
    intro j k a u hu i
    obtain ⟨hum,huk,_⟩ := mem_filter.mp hu
    have hl := t.below j 0 u hum i (by omega)
    change t.children u i = []
    cases he : t.children u i with
    | nil => rfl
    | cons y ys =>
      have hy : y ∈ t.children u i := by rw [he]; simp
      exact (Nat.not_lt_zero _ (hl.2 y hy).1).elim
  valid := by
    intro j r k a u hu i
    obtain ⟨hum,huk,hul⟩ := mem_filter.mp hu
    obtain ⟨hlen,hchild⟩ := t.below j (r+1) u hum i (by omega)
    refine ⟨hlen,?_⟩
    intro y hy
    obtain ⟨hheight,hmem⟩ := hchild y hy
    rw [hul] at hmem
    exact ⟨Nat.le_of_lt_succ hheight,hmem⟩
  maximal := by
    intro j r k a u hu
    obtain ⟨hum,huk,_⟩ := mem_filter.mp hu
    obtain ⟨i,hi,y,hy,hh⟩ := t.height j r u hum
    exact ⟨⟨i,by omega⟩,y,hy,hh⟩
  localWeight := by
    intro j r k a u hu x
    obtain ⟨hum,huk,hul⟩ := mem_filter.mp hu
    subst k
    have he := evaluation_bound e j r u hum x
    rw [hul] at he
    exact he

/-- Derive the entire estimate from the type descriptions and the
evaluated local recursion, with u_j obtained from the original counts. -/
theorem evaluated_messages (S : Finset ℤ) (count : ℤ → ℝ) (m : ℝ)
    (hn : 0 < d.n) (hm : ∀ i ∈ S, 0 ≤ count i)
    (hsize : ∑ i ∈ S, count i ≤ 2*m)
    (hu : ∀ j, d.u j = Profile.smooth S count j / d.n)
    (hd : 0 < d.δ) (h1 : d.δ ≤ 1)
    (row : ∀ x, ∑ y, ‖d.W x y‖ ≤ 2)
    (spec : ∀ f, ∑ x, ‖act d.W f x‖ ^ 2 ≤ d.δ ^ 2 * ∑ x, ‖f x‖ ^ 2) :
    (∀ j r x, d.B j r x ≤ (1/2:ℝ)^r / 100) ∧
    (∀ j r, ∑ x, d.C j r x ≤ d.n * (1/4:ℝ)^(r+1) * w d.δ (d.u j) (r+1)) ∧
    (∀ (J : Finset ℤ) (H P : ℕ),
      (∏ j ∈ J, ∏ r ∈ range H, ∏ k ∈ range P, ∏ x, d.fee j r k x) ≤ Real.exp (48*m)) := by
  have hpos (j : ℤ) : 0 ≤ d.u j := by
    rw [hu]
    exact div_nonneg (Profile.smooth_bounds _ hm _).1 hn.le
  have hshift (j : ℤ) (k a i : ℕ) (ha : a < k+1) (hi : i < k+1) :
      d.u (layer j a i) ≤ 2^(k+1) * d.u j := by
    rw [hu,hu]
    exact Profile.normalized_shift _ hm hn _ _ _ _ ha hi
  obtain ⟨hq,hs⟩ := scale_bounds e
  obtain ⟨hb,hc,hcost⟩ := message_bounds (toEncoding e) hd h1 hq hs hpos hshift row spec
  refine ⟨hb,hc,?_⟩
  intro J H P
  apply hcost J H P m
  simp_rw [hu, mul_div_cancel₀ _ hn.ne']
  linarith [Profile.smooth_total S J hm]
end TreeTypes
end Data
end AKSChecks.Messages
end
