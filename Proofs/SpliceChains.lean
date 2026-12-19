import Splices

/- Descending links give a unique initial vertex. Two points of the
same height on a chain coincide because the links are injective. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest.Splices
open Trees
variable {n : ℕ} {F : Edges n} (a : Splices F)

def bases := vertices F \ a.chosen

theorem down {x : Fin n} (h : x ∈ a.chosen) : a.level (a.partner x) < a.level x :=
  (a.step x h).le

def rep (x : Fin n) : Fin n :=
  if _h : x ∈ a.chosen then rep (a.partner x) else x
termination_by a.level x
decreasing_by exact a.down _h

theorem linked {x : Fin n} (h : x ∈ a.chosen) : a.rep x = a.rep (a.partner x) := by
  rw [rep,dif_pos h]

theorem free {x : Fin n} (h : x ∉ a.chosen) : a.rep x = x := by rw [rep,dif_neg h]

theorem fixed (v : ↥a.bases) : a.rep v.val = v.val := a.free (mem_sdiff.mp v.property).2

theorem first_mem (v : ↥a.bases) : v.val ∈ vertices F := (mem_sdiff.mp v.property).1

theorem rep_mem (x : Fin n) (h : x ∈ vertices F) : a.rep x ∈ a.bases := by
  by_cases hx : x ∈ a.chosen
  · rw [a.linked hx]
    exact rep_mem (a.partner x) (a.target x hx)
  · rw [a.free hx]
    exact mem_sdiff.mpr ⟨h,hx⟩
termination_by a.level x
decreasing_by exact a.down hx

theorem earlier (x : Fin n) : a.level (a.rep x) ≤ a.level x := by
  by_cases hx : x ∈ a.chosen
  · rw [a.linked hx]
    exact (earlier (a.partner x)).trans (a.down hx).le
  · rw [a.free hx]
termination_by a.level x
decreasing_by exact a.down hx

theorem first_strict {x : Fin n} (h : x ∈ a.chosen) : a.level (a.rep x) < a.level x := by
  rw [a.linked h]
  exact (a.earlier _).trans_lt (a.down h)

theorem layer_inj (x y : Fin n) (he : a.rep x = a.rep y) (hl : a.level x = a.level y) :
    x = y := by
  by_cases hx : x ∈ a.chosen
  · have hy : y ∈ a.chosen := by
      by_contra h
      have hi := a.first_strict hx
      rw [he,a.free h,hl] at hi
      exact (lt_irrefl _ hi)
    rw [a.linked hx,a.linked hy] at he
    apply a.separate hx hy
    exact layer_inj _ _ he (by have := a.step _ hx; have := a.step _ hy; omega)
  · rw [a.free hx] at he
    by_cases hy : y ∈ a.chosen
    · have hi := a.first_strict hy
      rw [← he,hl] at hi
      exact (lt_irrefl _ hi).elim
    rwa [a.free hy] at he
termination_by a.level x
decreasing_by exact a.down hx

theorem slice (x : Fin n) (hx : x ∈ vertices F) (i : ℕ)
    (hl : a.level (a.rep x) ≤ i) (hu : i ≤ a.level x) :
    ∃ y ∈ vertices F, a.rep y = a.rep x ∧ a.level y = i := by
  by_cases hi : a.level x = i
  · exact ⟨x,hx,rfl,hi⟩
  have hc : x ∈ a.chosen := by
    by_contra hn
    rw [a.free hn] at hl
    omega
  rw [a.linked hc] at hl ⊢
  exact slice (a.partner x) (a.target _ hc) i hl (by have := a.step _ hc; omega)
termination_by a.level x
decreasing_by exact a.down hc

def point (x : ↥(vertices F)) : ↥a.bases := ⟨a.rep x.val,a.rep_mem _ x.property⟩

def chain (v : ↥a.bases) := (vertices F).filter fun x => a.rep x = v.val

def high (v : ↥a.bases) := (a.chain v).sup a.level

theorem top (v : ↥a.bases) :
    ∃ x ∈ vertices F, a.rep x = v.val ∧ a.level x = a.high v := by
  have hn : (a.chain v).Nonempty := ⟨v.val,mem_filter.mpr ⟨a.first_mem v,a.fixed v⟩⟩
  obtain ⟨x,hx,he⟩ := exists_mem_eq_sup _ hn a.level
  obtain ⟨hm,hr⟩ := mem_filter.mp hx
  exact ⟨x,hm,hr,he.symm⟩

theorem high_le (v : ↥a.bases) (x : Fin n) (hx : x ∈ vertices F) (he : a.rep x = v.val) :
    a.level x ≤ a.high v :=
  le_sup (s := a.chain v) (f := a.level) (mem_filter.mpr ⟨hx,he⟩)

theorem range_nonempty (v : ↥a.bases) : a.level v.val ≤ a.high v :=
  a.high_le v v.val (a.first_mem v) (a.fixed v)

theorem occurs_iff (v : ↥a.bases) (i : ℤ) :
    (∃ y ∈ vertices F, a.rep y = v.val ∧ (a.level y : ℤ) = i) ↔
    (a.level v.val : ℤ) ≤ i ∧ i ≤ (a.high v : ℤ) := by
  constructor
  · rintro ⟨x,hx,he,rfl⟩
    have h₁ := a.earlier x
    rw [he] at h₁
    have h₂ := a.high_le v x hx he
    omega
  · rintro ⟨h₁,h₂⟩
    obtain ⟨x,hx,he,ht⟩ := a.top v
    obtain ⟨y,hy,hr,hi⟩ := a.slice x hx i.toNat (by rw [he]; omega) (by omega)
    exact ⟨y,hy,hr.trans he,by omega⟩

end AKSChecks.Sampling.Forest.Splices
end
