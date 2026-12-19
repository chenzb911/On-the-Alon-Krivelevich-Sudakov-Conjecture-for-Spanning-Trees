import OneWitness

/- The identifications for one choice of witnesses and partners.
Each positive layer component chooses exactly one downward link.
Distinct chosen vertices have distinct partners. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest
variable {n : ℕ} {F : Edges n}

structure Splices (F : Edges n) where
  level : Fin n → ℕ
  chosen : Finset (Fin n)
  partner : Fin n → Fin n
  mark : Fin n → Bool
  root : Fin n
  root_mem : root ∈ vertices F
  root_zero : level root = 0
  first : ∀ x ∈ vertices F, level x = 0 → part F x = part F root
  uniform : ∀ x ∈ vertices F, ∀ y ∈ vertices F, part F x = part F y → level x = level y
  source : chosen ⊆ vertices F
  target : ∀ x ∈ chosen, partner x ∈ vertices F
  step : ∀ x ∈ chosen, level (partner x) + 1 = level x
  unmarked : ∀ x ∈ chosen, mark x = false
  once : Set.InjOn (part F) ↑chosen
  separate : Set.InjOn partner ↑chosen
  active : ∀ x ∈ vertices F, level x ≠ 0 → ∃ y ∈ chosen, part F y = part F x

def extendLabel (f : ↥(vertices F) → Fin n) (x : Fin n) :=
  if h : x ∈ vertices F then f ⟨x,h⟩ else x

namespace Splices
variable (a : Splices F)

def Valid (f : Fin n → Fin n) : Prop :=
  (∀ x ∈ a.chosen, f x = f (a.partner x)) ∧
  (∀ x ∈ vertices F, ∀ y ∈ vertices F, a.level x = a.level y → f x = f y → x = y) ∧
  (∀ x ∈ vertices F, ∀ y ∈ vertices F, a.level x + 1 = a.level y → a.mark y = true → f x ≠ f y)

def labelSum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :=
  ∑ f : ↥(vertices F) → Fin n, if a.Valid (extendLabel f) then
    ∏ e : ↥F, W G k (f (fstV e)) (f (sndV e)) else 0

end Splices
end AKSChecks.Sampling.Forest
end
