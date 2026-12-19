import CycleKernelBound
import DrawSpace

/- Only the edge coordinates of the original route determine whether
it survives in the union of the two sampled digraphs. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs
open Routes
variable {n : ℕ} (G : SimpleGraph (Fin n))

def Draw.CycleCounts (D c : ℝ) (w : Draw.Ω n) :=
  ∀ y s, (n:ℝ) < (240*D)^s → s ≤ n →
    ((cycles (Draw.unionGraph G w) y s).card:ℝ) ≤ c^s * (D^s / n + (Real.log D)^s)

namespace Rings
open Draw

theorem survive_union (Q R : Edges n) (w : Ω n) :
    survive (Q ∪ R) w ↔ survive Q w ∧ survive R w := by
  simp [survive,or_imp,forall_and]

theorem trace_sample (r : Fin n) (w : Ω n) (v : List (Fin n)) :
    trace (unionGraph G w) r v ↔ trace G r v ∧ survive (edgeSet r v) w := by
  induction v with
  | nil => simp [trace,survive,edgeSet]
  | cons x v ih =>
    rw [trace,trace,ih,edgeSet]
    simp only [unionGraph,survive,forall_mem_insert]
    tauto

theorem cycles_sample (r : Fin n) (s : ℕ) (w : Ω n) :
    cycles (unionGraph G w) r s = (cycles G r s).filter (fun v => survive (edgeSet r v) w) := by
  ext v
  simp only [cycles,mem_filter,mem_runs,trace_sample]
  tauto

end Rings
end AKSChecks.Arcs
end
