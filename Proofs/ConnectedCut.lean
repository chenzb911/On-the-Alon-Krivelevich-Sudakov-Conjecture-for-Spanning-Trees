import SupportSum
import CutLaw
import CutCandidates

/- At a fixed admissible parameter, the error is linear in the two
sizes and the main term is superadditive over disjoint supports. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw
open Paired.Seeds ProductLaw Rings
variable {n : ℕ} {p q D : ℝ}

variable (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]

omit [DecidableRel F.Adj] in
theorem cut_of_connected (hD : 0 < D) (M : Fin n → Fin n → ℝ)
    (hz : ∀ i j, ¬ F.Adj i j → M i j = 0)
    (h : ∀ z ∈ Support.pairs F, ∀ r : ℝ, 1 ≤ r → r^3 ≤ D →
      (∑ i ∈ z.1, ∑ j ∈ z.2, M i j) ≤
      cutConstant*(D*z.1.card*z.2.card/n+z.1.card+z.2.card+D/r^2*z.1.card+r*z.2.card)) :
    Cut M D cutConstant := by
  intro X Y r hr hr'
  have he (x y : ℝ) : cutConstant*(D*x*y/n+x+y+D/r^2*x+r*y) =
      Support.linear (cutConstant*D/n) (cutConstant*(1+D/r^2)) (cutConstant*(1+r)) x y := by
    unfold Support.linear
    ring
  rw [he]
  apply Support.transfer F M hz (by unfold cutConstant; positivity)
  intro z hz
  rw [← he]
  exact h z hz r hr hr'

theorem fail_connected (hD : 0 < D) (w : Ω n) (hw : ¬ BothCuts F D cutConstant w) :
    ∃ z ∈ Support.pairs F, fails F D z.1 z.2 w := by
  by_contra! h
  apply hw
  intro red
  have hz (i j : Fin n) (ha : ¬ F.Adj i j) : mat (arcs F red w) i j = 0 := by
    simp [mat,arcs,ha]
  constructor
  · apply cut_of_connected F hD _ hz
    intro z hmem r hr hu
    rw [entry_block]
    by_contra! hbad
    exact h z hmem ⟨r,hr,hu,red,lt_max_of_lt_left hbad⟩
  · apply cut_of_connected F hD _ (fun i j ha => hz j i (fun h => ha h.symm))
    intro z hmem r hr hu
    rw [sum_comm,entry_block]
    by_contra! hbad
    exact h z hmem ⟨r,hr,hu,red,lt_max_of_lt_right hbad⟩

end AKSChecks.Arcs.Draw
end

