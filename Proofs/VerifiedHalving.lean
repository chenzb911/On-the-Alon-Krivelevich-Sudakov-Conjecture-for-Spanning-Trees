import SupportHalving
import InverseMixing

namespace AKSChecks.Arcs.Thin

theorem halving_exists : ∃ C q₀ : ℝ, 1 ≤ C ∧ Halving C q₀ :=
  Support.half (by intro n M t ht hr hs hc u; exact Draw.inverse_mixing M ht hr hs hc u)

end AKSChecks.Arcs.Thin
