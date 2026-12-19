import SpliceLabels

/- The change of variables for an arbitrary number of components.
This identity does not require any spectral estimate. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest.Splices
open Trees Messages
variable {n : ℕ} {F : Edges n}

theorem Frame.transport {a : Splices F} (z : a.Frame)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) (g : ↥a.bases → Fin n)
    (e : ↥F) :
    W G k (g (z.q.parent (z.vertex e))) (g (z.vertex e)) =
      W G k (a.pull g (fstV e)) (a.pull g (sndV e)) := by
  rcases Sym2.eq_iff.mp (z.ends e) with hh|hh
  · rw [hh.1,hh.2]
    rfl
  · rw [hh.1,hh.2]
    exact symmetric_W _ _ _ _

theorem Frame.change_variables {a : Splices F} (z : a.Frame)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    a.labelSum G k = z.intervals.layout.legalSum (univ : Finset (↥a.bases → Fin n))
      (fun g => ∏ e : ↥F, W G k (g (z.q.parent (z.vertex e))) (g (z.vertex e))) := by
  rw [labelSum,Layout.legalSum,← sum_filter,← sum_filter]
  symm
  apply sum_bij (fun g _ => a.pull g)
  · intro g hg
    exact mem_filter.mpr ⟨mem_univ _,z.valid_of_legal (mem_filter.mp hg).2⟩
  · intro g _ h _ he
    exact (a.recover g).symm.trans ((congrArg a.descend he).trans (a.recover h))
  · intro f hf
    have h := (mem_filter.mp hf).2
    have hi := a.inverse h
    exact ⟨a.descend f,mem_filter.mpr ⟨mem_univ _,z.legal_of_valid (by rw [hi]; exact h)⟩,hi⟩
  · exact fun g _ => prod_congr rfl fun e _ => z.transport G k g e

theorem geometric (a : Splices F) {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (tree : T.IsTree) (hF : F ⊆ edges T)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    geometricTerm G k F (a.labelSum G k) := by
  obtain ⟨z⟩ := a.frame tree hF
  exact ⟨↥a.bases,inferInstance,inferInstance,z.intervals,a.original,z.identification,
    z.change_variables G k⟩

end AKSChecks.Sampling.Forest.Splices
end
