import LightDeviation
import ArcMatrices

/- Splitting the matrix according to the order of the endpoints gives
two sums of independent terms. No independence between them is used. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw
open Paired.Seeds ProductLaw
variable {n : ℕ} {p D : ℝ}

variable (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]

def fluctuation (p : ℝ) (red : Bool) (L : Fin n → Fin n → ℝ) (w : Ω n) :=
  ∑ i, ∑ j, (mat (arcs F red w) i j - p*F.adjMatrix ℝ i j) * L i j

namespace Light

def domain (dir : Bool) := (univ : Finset (Fin n × Fin n)).filter
  fun e => F.Adj e.1 e.2 ∧ decide (e.1 < e.2) = dir

def key (e : Fin n × Fin n) := s(e.1,e.2)

theorem key_inj (dir : Bool) : Set.InjOn (key (n := n)) ↑(domain F dir) := by
  rintro ⟨i,j⟩ h ⟨k,l⟩ h' he
  obtain ⟨had,hd⟩ := (mem_filter.mp h).2
  have hd' := (mem_filter.mp h').2.2
  rcases Sym2.eq_iff.mp he with h|h
  · exact Prod.ext h.1 h.2
  · change i = l ∧ j = k at h
    obtain ⟨rfl,rfl⟩ := h
    have hx : decide (i < j) = decide (j < i) := hd.trans hd'.symm
    rcases lt_or_gt_of_ne (show i ≠ j from had.ne) with ht|ht <;>
      simp [ht,not_lt.mpr ht.le] at hx

def direction (p : ℝ) (red dir : Bool) (L : Fin n → Fin n → ℝ) (w : Ω n) :=
  sumTerms p (domain F dir) key (code red dir) (fun e => L e.1 e.2) w

theorem decompose (p : ℝ) (red : Bool) (L : Fin n → Fin n → ℝ) (w : Ω n) :
    fluctuation F p red L w =
      direction F p red true L w + direction F p red false L w := by
  simp only [fluctuation,direction,sumTerms,domain,sum_filter,Fintype.sum_prod_type,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : F.Adj i j <;> by_cases h' : i < j <;>
    simp [key,term,mat,arcs,SimpleGraph.adjMatrix_apply,h,h']

theorem variance (hp : 0 ≤ p) (dir : Bool) (L : Fin n → Fin n → ℝ) :
    (∑ e ∈ domain F dir, p*(L e.1 e.2)^2) ≤
      ∑ i, ∑ j, p*F.adjMatrix ℝ i j * (L i j)^2 := by
  rw [domain,sum_filter,Fintype.sum_prod_type]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases h : F.Adj i j
  · simp only [SimpleGraph.adjMatrix_apply,h,if_true,mul_one]
    split <;> first | exact le_rfl | positivity
  · simp [SimpleGraph.adjMatrix_apply,h]

theorem combine (hn : 0 < n) :
    2*Real.exp (-300*(n:ℝ)) + 2*Real.exp (-300*(n:ℝ)) ≤ Real.exp (-100*(n:ℝ)) := by
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : 4 ≤ Real.exp (200*(n:ℝ)) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  rw [show -100*(n:ℝ) = 200*n + -300*n by ring,Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_right he (Real.exp_pos (-300*(n:ℝ))).le]

end Light

open Light

theorem light_tail (hp : 0 ≤ p) (hu : 4*p ≤ 1) (hd : 0 < D) (hn : 0 < n)
    (red : Bool) (L : Fin n → Fin n → ℝ)
    (hl : ∀ i j, |L i j| ≤ 4*Real.sqrt D)
    (hv : (∑ i, ∑ j, p*F.adjMatrix ℝ i j * (L i j)^2) ≤ 100*D*n) :
    prob p (fun w => 10000*Real.sqrt D*n ≤ |fluctuation F p red L w|) ≤
      Real.exp (-100*(n:ℝ)) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have h (dir : Bool) :
      prob p (fun w => 5000*Real.sqrt D*n ≤ |direction F p red dir L w|) ≤
        2*Real.exp (-300*(n:ℝ)) :=
    tail hp hu hd (key_inj F dir) (code_ne_zero red dir) (L := fun e => L e.1 e.2)
      (fun e _ => hl _ _) ((variance F hp dir L).trans hv)
  apply le_trans _ ((add_le_add (h true) (h false)).trans (combine hn))
  apply union_bound hp hu
  intro w hw
  rw [decompose] at hw
  by_contra! h'
  linarith only [h'.1,h'.2,hw.trans (abs_add_le _ _)]

end AKSChecks.Arcs.Draw
end

