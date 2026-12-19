import SupportSum
import Halving

/- It suffices to impose a discrepancy test on connected supports. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Support
open Paired Halving
variable {n : ℕ}

theorem absolute {G : SimpleGraph (Fin n)} {M : Fin n → Fin n → ℝ}
    (hz : ∀ i j, ¬G.Adj i j → M i j = 0) {C : ℝ}
    (h : ∀ z ∈ pairs G, |∑ i ∈ z.1, ∑ j ∈ z.2, M i j| ≤ C*(z.1.card+z.2.card))
    (X Y : Finset (Fin n)) :
    |∑ i ∈ X, ∑ j ∈ Y, M i j| ≤ C*(X.card+Y.card) := by
  apply abs_le.mpr
  constructor
  · rw [neg_le]
    have hs : ∀ z ∈ pairs G, (∑ i ∈ z.1, ∑ j ∈ z.2, -M i j) ≤
        linear 0 C C z.1.card z.2.card := by
      intro z hz'
      simpa [linear,sum_neg_distrib,mul_add] using (neg_le_abs _).trans (h z hz')
    simpa [linear,sum_neg_distrib,mul_add] using
      (transfer G (fun i j => -M i j) (fun i j hu => by simp [hz i j hu]) le_rfl hs X Y)
  · have hs : ∀ z ∈ pairs G, (∑ i ∈ z.1, ∑ j ∈ z.2, M i j) ≤
        linear 0 C C z.1.card z.2.card := by
      intro z hz'
      simpa [linear,mul_add] using (le_abs_self _).trans (h z hz')
    simpa [linear,mul_add] using (transfer G M hz le_rfl hs X Y)

theorem row_loss (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
    (hs : H ≤ F) (i : Fin n) :
    (∑ j, |H.adjMatrix ℝ i j - F.adjMatrix ℝ i j / 2|) ≤ F.degree i := by
  have he : ∑ j, F.adjMatrix ℝ i j = (F.degree i:ℝ) := by
    simpa [dotProduct] using F.adjMatrix_dotProduct i (fun _ => (1:ℝ))
  rw [← he]
  apply sum_le_sum
  intro j _
  by_cases h : H.Adj i j
  · norm_num [SimpleGraph.adjMatrix_apply,h,hs h,abs_div]
  · by_cases hf : F.Adj i j <;> norm_num [SimpleGraph.adjMatrix_apply,h,hf,abs_div]

def InverseMixing : Prop :=
  ∀ {n : ℕ} (M : Fin n → Fin n → ℝ) {t : ℝ}, 1 ≤ t →
    (∀ i, ∑ j, |M i j| ≤ 2*t^6) → (∀ j, ∑ i, |M i j| ≤ 2*t^6) →
    (∀ X Y : Finset (Fin n), |∑ i ∈ X, ∑ j ∈ Y, M i j| ≤ t^4*(X.card+Y.card)) →
    ∀ u, sqMass (op M u) ≤ (5000*t^5)^2 * sqMass u

theorem half (hi : InverseMixing) : ∃ C q₀ : ℝ, 1 ≤ C ∧ Thin.Halving C q₀ := by
  refine ⟨5000,threshold,by norm_num,?_⟩
  intro q hq n F inst hd
  have h1 : 1 ≤ q := threshold_one.trans hq
  have hp : 0 ≤ q := by linarith
  obtain ⟨H,ih,hs,hv,hc⟩ := halve F hq hd (U := pairs F)
    (fun _ hz => (mem_filter.mp hz).2.1) (counts F h1 hd)
  let M := fun i j => H.adjMatrix ℝ i j - F.adjMatrix ℝ i j / 2
  have hz : ∀ i j, ¬F.Adj i j → M i j = 0 := by
    intro i j h
    have h' : ¬H.Adj i j := fun hw => h (hs hw)
    simp [M,SimpleGraph.adjMatrix_apply,h,h']
  let t := q^(1/6:ℝ)
  have ht : 1 ≤ t := Real.one_le_rpow h1 (by norm_num)
  have h6 : t^6 = q := by unfold t; rw [← Real.rpow_mul_natCast hp]; norm_num
  have h5 : t^5 = q^(5/6:ℝ) := by unfold t; rw [← Real.rpow_mul_natCast hp]; norm_num
  have h4 : t^4 = q^(2/3:ℝ) := by unfold t; rw [← Real.rpow_mul_natCast hp]; norm_num
  have hr : ∀ i, ∑ j, |M i j| ≤ 2*t^6 := by
    intro i
    rw [h6]
    exact (row_loss F H hs i).trans (hd i)
  have hcol : ∀ j, ∑ i, |M i j| ≤ 2*t^6 := by
    intro j
    have he (i : Fin n) : M i j = M j i := by
      simp [M,SimpleGraph.adjMatrix_apply,F.adj_comm i j,H.adj_comm i j]
    simp_rw [he]
    exact hr j
  refine ⟨H,ih,hs,hv,?_⟩
  rw [← h5]
  apply hi M ht hr hcol
  rw [h4]
  exact absolute hz hc

end AKSChecks.Arcs.Support
end
