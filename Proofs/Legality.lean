import Adaptive

/- Sections 2 and 4. An exponent is a fibre cardinality, counted
directly on the vertices or the edges of the layered tree. -/
open Finset
noncomputable section
namespace AKSChecks.Messages
open Data.TreeTypes
variable {V E X : Type*}

structure Layout (V E : Type*) where
  lo : V → ℤ
  width : V → ℕ
  mark : V → Bool
  parent : E → V
  layer : E → ℤ
  height : E → ℕ
  pos : E → ℕ
  lives : ∀ a, lo (parent a) ≤ layer a ∧ layer a ≤ lo (parent a) + width (parent a)
  slot : ∀ a b, parent a = parent b → layer a = layer b → pos a = pos b → a = b

namespace Layout
variable (l : Layout V E)

def sites (u : V) := doubled (l.lo u) (l.width u) (l.mark u)

def forbidden (u v : V) : Prop :=
  (l.lo u ≤ l.lo v + l.width v ∧ l.lo v ≤ l.lo u + l.width u) ∨
  (l.lo u + l.width u + 1 = l.lo v ∧ l.mark v = true) ∨
  (l.lo v + l.width v + 1 = l.lo u ∧ l.mark u = true)

def Legal (f : V → X) : Prop := ∀ u v, l.forbidden u v → f u = f v → u = v

instance (f : V → X) : Decidable (l.Legal f) := Classical.propDecidable _

theorem legal_iff (f : V → X) : l.Legal f ↔
    ∀ i u v, i ∈ l.sites u → i ∈ l.sites v → f u = f v → u = v := by
  constructor
  · intro h i u v hu hv
    exact h u v ((doubled_intersection _ _ _ _ _ _).mp ⟨i,hu,hv⟩)
  · intro h u v huv
    obtain ⟨i,hi,hj⟩ := (doubled_intersection _ _ _ _ _ _).mpr huv
    exact h i u v hi hj

theorem slot_unique (f : V → X) (hf : l.Legal f) (a b : E)
    (hl : l.layer a = l.layer b) (hp : l.pos a = l.pos b)
    (hx : f (l.parent a) = f (l.parent b)) : a = b := by
  obtain ⟨h₁,h₂⟩ := l.lives a
  obtain ⟨h₃,h₄⟩ := l.lives b
  exact l.slot _ _ (hf _ _ (Or.inl ⟨by omega,by omega⟩) hx) hl hp

variable [Fintype V] [Fintype E] [DecidableEq X] [Fintype X]

def exponent : Var X → (V → X) → ℕ
  | .inl (i,x), f =>
      (univ.filter fun u => i ∈ l.sites u ∧ f u = x).card
  | .inr (j,r,p,x), f =>
      (univ.filter fun a => l.layer a = j ∧ l.height a = r ∧
        l.pos a = p ∧ f (l.parent a) = x).card

theorem squarefree (f : V → X) (Z J : Finset ℤ) (H P : ℕ)
    (cover : ∀ u, l.sites u ⊆ Z) :
    Coefficient.legal (box Z J H P) l.exponent f ↔ l.Legal f := by
  rw [legal_iff]
  constructor
  · intro h i u v hu hv hx
    have hb := h (.inl (i,f v)) (by simp [box,cover u hu])
    rw [exponent,card_le_one] at hb
    exact hb u (mem_filter.mpr ⟨mem_univ _,hu,hx⟩) v (mem_filter.mpr ⟨mem_univ _,hv,rfl⟩)
  · intro hf a _
    rcases a with ⟨i,x⟩ | ⟨j,r,p,x⟩
    · rw [exponent,card_le_one]
      intro u hu v hv
      obtain ⟨_,hu,hx⟩ := mem_filter.mp hu
      obtain ⟨_,hv,hy⟩ := mem_filter.mp hv
      exact hf i u v hu hv (hx.trans hy.symm)
    · rw [exponent,card_le_one]
      intro a ha b hb
      obtain ⟨_,ha,_,pa,xa⟩ := mem_filter.mp ha
      obtain ⟨_,hb,_,pb,xb⟩ := mem_filter.mp hb
      exact l.slot_unique f ((l.legal_iff f).mpr hf) a b (ha.trans hb.symm)
        (pa.trans pb.symm) (xa.trans xb.symm)

def legalSum (F : Finset (V → X)) (c : (V → X) → ℂ) :=
  ∑ f ∈ F, if l.Legal f then c f else 0

theorem exact_sieve (F : Finset (V → X)) (c : (V → X) → ℂ)
    (Z J : Finset ℤ) (H P : ℕ) (cover : ∀ u, l.sites u ⊆ Z) :
    Coefficient.sieve F (box Z J H P) l.exponent c = l.legalSum F c := by
  unfold Coefficient.sieve legalSum
  apply sum_congr rfl
  intro f _
  simp only [l.squarefree f Z J H P cover]

/-- The position and mass estimates are the only numerical information
about the tree used in restoring the normalization. -/
theorem second_estimate {T : Type*} {d : Data X T} (t : d.TreeTypes)
    (F : Finset (V → X)) (c : (V → X) → ℂ) (Z J : Finset ℤ) (H : ℕ)
    (cover : ∀ u, l.sites u ⊆ Z) (support : t.Covers Z J H)
    (S : Finset ℤ) (count : ℤ → ℝ) (m b : ℕ)
    (hn : 0 < d.n) (hm : ∀ i ∈ S, 0 ≤ count i)
    (hsize : ∑ i ∈ S, count i ≤ 2*(m:ℝ))
    (hu : ∀ j, d.u j = Profile.smooth S count j / d.n)
    (hd : 0 < d.δ) (h1 : d.δ ≤ 1)
    (row : ∀ x, ∑ y, ‖d.W x y‖ ≤ 2)
    (spec : ∀ f, ∑ x, ‖act d.W f x‖ ^ 2 ≤ d.δ ^ 2 * ∑ x, ‖f x‖ ^ 2)
    (j : ℤ) (r : ℕ) (root : T) (mem : root ∈ d.types j r)
    (D p τ : ℝ) (hp : 0 < p) (ht : 0 < τ)
    (pos : p ≤ D) (mass : b ≤ 2*m)
    (expansion : ∀ v : Val X,
      (∑ a ∈ F, c a * ∏ i ∈ box Z J H t.P, v i ^ l.exponent i a) =
      (((1024:ℝ)^b*p*τ:ℝ):ℂ) * ∑ x, t.gen v r root x) :
    ‖l.legalSum F c‖ ≤ d.n * ((1024:ℝ)^2 * Real.exp 48)^m * D * τ := by
  let α : ℝ := (1024:ℝ)^b*p*τ
  have ha : 0 < α := by unfold α; positivity
  have ha' : (α:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have h := t.adaptive_root F l.exponent (fun f => c f / α) Z J H support S count m hn
    hm hsize hu hd h1 row spec j r root mem (by
      intro v
      simp_rw [div_mul_eq_mul_div]
      rw [← sum_div,expansion]
      exact mul_div_cancel_left₀ _ ha')
  rw [l.exact_sieve F _ Z J H t.P cover] at h
  have he : l.legalSum F (fun f => c f / α) = l.legalSum F c / α := by
    rw [legalSum,legalSum,sum_div]
    apply sum_congr rfl
    intro f _
    split <;> simp
  rw [he,norm_div,Complex.norm_of_nonneg ha.le,div_le_iff₀ ha] at h
  apply h.trans
  have hnorm : α ≤ (1024:ℝ)^(2*m) * D * τ := by
    apply mul_le_mul_of_nonneg_right _ ht.le
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) mass) pos hp.le (by positivity)
  apply (mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ Real.exp (48*(m:ℝ)) * d.n)).trans
  rw [mul_comm (48:ℝ),Real.exp_nat_mul,mul_pow,pow_mul]
  exact le_of_eq (by ring)

end Layout
end AKSChecks.Messages
end
