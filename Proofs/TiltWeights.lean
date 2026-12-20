import TiltLaw
import DrawCycles

/- Degree factors and short-cycle exclusions. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Tilt
open Draw Paired.Seeds
variable {n : ℕ}

def trim (w : Ω n) : Ω n := fun e => if w e = 1 ∨ w e = 2 then w e else 0
def kept (S : Finset (Edge n)) (w : Ω n) := survive S (trim w)
def clear (A : Family n) (w : Ω n) := ∀ S ∈ A, ¬ kept S w
def mark (S : Finset (Edge n)) (w : Ω n) : ℝ := if kept S w then 1 else 0

theorem kept_iff (S : Finset (Edge n)) (w : Ω n) :
    kept S w ↔ ∀ e ∈ S, w e = 1 ∨ w e = 2 := by
  unfold kept survive trim
  apply forall_congr'
  intro e
  apply forall_congr'
  intro _
  split
  · rename_i h
    exact iff_of_true (by rcases h with h|h <;> rw [h] <;> decide) h
  · simp_all

theorem mark_nn (S : Finset (Edge n)) (w : Ω n) : 0 ≤ mark S w := by
  unfold mark; split <;> norm_num

theorem mark_insert {e : Edge n} {S : Finset (Edge n)} (w : Ω n) :
    mark (insert e S) w = (bit e 1 w + bit e 2 w) * mark S w := by
  simp only [mark,kept_iff,forall_mem_insert,bit]
  by_cases h : w e = 1
  · simp [h]
  · by_cases k : w e = 2 <;> simp [h,k]

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℝ)

def loss (v : Fin n) (w : Ω n) :=
  (|deg G w v true true - D| + |deg G w v true false - D|) / (100 * Real.sqrt D)
def factor (v : Fin n) (w : Ω n) := max 0 (1 - loss G D v w)
def weight (U : Finset (Fin n)) (A : Family n) (w : Ω n) :=
  if clear A w then ∏ v ∈ U, factor G D v w else 0
def Z (p : ℝ) (U : Finset (Fin n)) (A : Family n) := avg p (weight G D U A)
def cyclesAt := univ.biUnion (shortAt G D)
def selected (U : Finset (Fin n)) (v : Fin n) (w : Ω n) :=
  if v ∈ U then factor G D v w else 1

theorem factor_nn (v : Fin n) (w : Ω n) : 0 ≤ factor G D v w := le_max_left _ _
theorem factor_le (v : Fin n) (w : Ω n) : factor G D v w ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by unfold loss; positivity))

variable (U : Finset (Fin n)) (A : Family n)

theorem weight_nn (w : Ω n) : 0 ≤ weight G D U A w := by
  unfold weight; split
  · exact prod_nonneg fun i _ => factor_nn G D i w
  · exact le_rfl

theorem weight_le (w : Ω n) : weight G D U A w ≤ 1 := by
  unfold weight; split
  · exact prod_le_one (fun i _ => factor_nn G D i w) (fun i _ => factor_le G D i w)
  · exact zero_le_one

theorem weight_split (v : Fin n) (w : Ω n) :
    weight G D U A w = selected G D U v w * weight G D (U.erase v) A w := by
  by_cases h : v ∈ U
  · unfold weight selected
    rw [if_pos h]
    split
    · exact (mul_prod_erase U _ h).symm
    · simp
  · simp [selected,h,erase_eq_of_not_mem h]

theorem drop (v : Fin n) (w : Ω n) :
    weight G D U A w ≤ weight G D (U.erase v) A w := by
  rw [weight_split G D U A v w]
  apply mul_le_of_le_one_left (weight_nn _ _ _ _ _)
  unfold selected; split
  · exact factor_le G D v w
  · exact le_rfl

theorem factor_fixed {e : Edge n} {v : Fin n} (h : v ∉ e) (a : Fin 5) (w : Ω n) :
    factor G D v (Function.update w e a) = factor G D v w := by
  have he (b : Bool) : deg G (Function.update w e a) v true b = deg G w v true b := by
    apply deg_reads G v true b
    intro i hi
    apply Function.update_of_ne
    rintro rfl
    obtain ⟨y,_,rfl⟩ := mem_image.mp hi
    exact h (by simp)
  simp only [factor,loss,he]

theorem prod_fixed {e : Edge n} (h : ∀ v ∈ U, v ∉ e) (a : Fin 5) (w : Ω n) :
    (∏ v ∈ U, factor G D v (Function.update w e a)) = ∏ v ∈ U, factor G D v w :=
  prod_congr rfl fun v hv => factor_fixed G D (h v hv) a w

theorem clear_le {A B : Family n} (h : B ⊆ A) (w : Ω n) :
    weight G D U A w ≤ weight G D U B w := by
  by_cases ha : clear A w
  · have hb : clear B w := fun S hs => ha S (h hs)
    simp [weight,ha,hb]
  · simpa only [weight,if_neg ha] using weight_nn G D U B w

end AKSChecks.Arcs.Tilt
end
