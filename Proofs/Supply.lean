import Exposure

/- A common proof of the pointwise majorants for selected and offered
starting measures. Edge lists may contain both local and uniform starts.
They are counted separately. -/
open Finset
noncomputable section
namespace AKSChecks.Profile.Targets

variable {B : Type*} {X : B → Type*} [DecidableEq B] [Fintype B]
  [∀ b, Fintype (X b)] [∀ b, DecidableEq (X b)]
  {I : Type*} {t : Targets B X} {b : B} {j : ℤ}

/-- A family is either the selected starts or the partners for one
move and one length. A fixed target has size one. -/
structure Family (t : Targets B X) (b : B) (j : ℤ) (I : Type*) where
  indices : Finset I
  tier : I → ℤ
  flat : I → Bool
  label : I → X b
  size : I → ℝ
  wt : I → X b → ℝ

namespace Family
variable (a : t.Family b j I)

def locals (i : ℤ) (x : X b) :=
  a.indices.filter fun h => a.tier h = i ∧ a.flat h = false ∧ a.label h = x

def uniforms (i : ℤ) := a.indices.filter fun h => a.tier h = i ∧ a.flat h = true

structure Counts : Prop where
  tier : ∀ h ∈ a.indices, a.tier h ∈ t.layers
  local_label : ∀ h ∈ a.indices, a.flat h = false → a.label h ∈ t.Z b (a.tier h)
  list : ∀ h ∈ a.indices, a.flat h = false →
    ((a.locals (a.tier h) (a.label h)).card : ℝ) ≤ a.size h
  uniform_count : ∀ i ∈ t.layers, ((a.uniforms i).card : ℝ) ≤ t.count i
  weight : ∀ h ∈ a.indices, ∀ x, a.wt h x ≤ dyad (a.tier h) j *
    (if a.flat h then t.μ b else if a.label h = x then 1/a.size h else 0)

variable {a} (c : a.Counts)
include c
omit [Fintype B] in
theorem local_unit (i : ℤ) (x : X b) :
    ∑ h ∈ a.locals i x, 1 / a.size h ≤ if x ∈ t.Z b i then 1 else 0 := by
  classical
  by_cases h0 : (a.locals i x).Nonempty
  · have hp : 0 < ((a.locals i x).card : ℝ) := by exact_mod_cast card_pos.mpr h0
    obtain ⟨z,hz⟩ := h0
    obtain ⟨hz',he,hf,hl⟩ := mem_filter.mp hz
    have hin := c.local_label z hz' hf
    rw [he,hl] at hin
    rw [if_pos hin]
    calc
      _ ≤ ∑ _h ∈ a.locals i x, 1 / ((a.locals i x).card : ℝ) := by
        apply sum_le_sum
        intro h hh
        obtain ⟨hh',he',hf',hl'⟩ := mem_filter.mp hh
        have hle := c.list h hh' hf'
        rw [he',hl'] at hle
        exact one_div_le_one_div_of_le hp hle
      _ = 1 := by rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']
  · rw [not_nonempty_iff_eq_empty.mp h0, sum_empty]
    split <;> norm_num

omit [Fintype B] in
theorem one_tier (hn : 0 < t.n) (i : ℤ) (hi : i ∈ t.layers) (x : X b) :
    (∑ h ∈ a.indices.filter (fun h => a.tier h = i), a.wt h x) ≤
      dyad i j * ((if x ∈ t.Z b i then 1 else 0) + t.count i * t.μ b) := by
  classical
  let S := a.indices.filter fun h => a.tier h = i
  have he (h : I) (hh : h ∈ S) :
      a.wt h x ≤ dyad i j *
        ((if a.tier h = i ∧ a.flat h = false ∧ a.label h = x then 1/a.size h else 0) +
         (if a.tier h = i ∧ a.flat h = true then t.μ b else 0)) := by
    obtain ⟨hm,ht⟩ := mem_filter.mp hh
    have hw := c.weight h hm x
    cases hf : a.flat h <;> simpa [hf,ht] using hw
  apply (sum_le_sum (s := S) he).trans
  rw [← mul_sum, sum_add_distrib, ← sum_filter, ← sum_filter]
  have he1 : S.filter (fun h => a.tier h = i ∧ a.flat h = false ∧ a.label h = x) = a.locals i x := by
    ext h
    simp [S,locals,and_assoc]
  have he2 : S.filter (fun h => a.tier h = i ∧ a.flat h = true) = a.uniforms i := by
    ext h
    simp [S,uniforms,and_assoc]
  rw [he1,he2,sum_const,nsmul_eq_mul]
  have hμ : 0 ≤ t.μ b := by unfold μ; split <;> positivity
  exact mul_le_mul_of_nonneg_left
    (add_le_add (local_unit c i x) (mul_le_mul_of_nonneg_right (c.uniform_count i hi) hμ))
    (dyad_pos _ _).le

omit [Fintype B] in
theorem dominates (hn : 0 < t.n) (x : X b) :
    ∑ h ∈ a.indices, a.wt h x ≤ t.U b j x := by
  rw [← sum_fiberwise_of_maps_to (g := a.tier) c.tier (fun h => a.wt h x)]
  apply (sum_le_sum (fun i hi => one_tier c hn i hi x)).trans
  unfold U u M smooth μ
  simp only [mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul]
  split <;> simp [div_eq_mul_inv]
end Family
end AKSChecks.Profile.Targets
end
