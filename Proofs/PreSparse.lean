import HalvingIteration

/- Pre-sparsification from the one-step statement. The cut-off D^12
absorbs the geometric sum of the relative q^(-1/6) errors. -/
noncomputable section
namespace AKSChecks.Arcs.Thin
open Paired Rings

theorem prepare {C q₀ D : ℝ} (hc : 1 ≤ C) (hh : Halving C q₀)
    (hD : max (3200*C) q₀ ≤ D) {n d : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : G.IsRegularOfDegree d) (hd : 100*D ≤ d)
    (hs : ∀ f, sqMass (op (fun i j => basis G d i j - 1/(n:ℝ)) f) ≤
      (1/(100*D))^2 * sqMass f) : Obtained G D := by
  obtain ⟨hb,hq₀⟩ := max_le_iff.mp hD
  have hp : 0 < D := by linarith
  have hc' : 0 < C := by linarith
  have hd' : 0 < (d:ℝ) := by linarith
  have hz : Balanced G d D 0 := by
    refine ⟨?_,?_⟩
    · intro v
      rw [hr v,div_self hd'.ne',sub_self,abs_zero]
    · simpa only [add_zero] using hs
  by_cases h : (d:ℝ) ≤ 2*D^12
  · exact ⟨G,d,_,le_rfl,hz.prepared hn hp hd' le_rfl (by positivity) (by norm_num),
      hd,h,hz.degrees hd' (by norm_num)⟩
  have hq : D^12 ≤ (d:ℝ) := by linarith [show 0 < D^12 by positivity]
  exact iterate hn hc hb hq₀ hh d le_rfl hq
    (hz.mono hp le_rfl (by unfold loss; positivity)) le_rfl

theorem pre_sparsify (h : ∃ C q₀ : ℝ, 1 ≤ C ∧ Halving C q₀) :
    ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ (n d : ℕ), 0 < n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsRegularOfDegree d → 100*D ≤ d →
      (∀ f, sqMass (op (fun i j => basis G d i j - 1/(n:ℝ)) f) ≤
        (1/(100*D))^2 * sqMass f) → Obtained G D := by
  obtain ⟨C,q₀,hc,hh⟩ := h
  exact ⟨max (3200*C) q₀, fun _ hD _ _ hn _ _ hr hd hs => prepare hc hh hD hn _ hr hd hs⟩

end AKSChecks.Arcs.Thin
end
