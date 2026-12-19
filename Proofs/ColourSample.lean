import DegreeCorrection
import SampleReduction

/- The cycle bounds for the undirected union descend along both
selection steps. The two colour estimates therefore suffice. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs
open Sampling Paired Kernels
variable {n D : ℕ} {c : ℝ} {A J R : Edges n} {r : Fin n → ℕ}

open Routes Trees
variable {G : SimpleGraph (Fin n)}

structure PairSample (G : SimpleGraph (Fin n)) (J R : Edges n) (D c : ℝ) : Prop where
  sub : ∀ e ∈ J ∪ R, G.Adj e.1 e.2
  orient : Oriented (J ∪ R)
  disjoint : Disjoint J R
  first : Colour J D c
  second : Colour R D c
  girth : ∀ y s, (cycles (graph (J ∪ R) orient) y s).Nonempty → (n:ℝ) < (240*D)^s
  counts : ∀ y s, (n:ℝ) < (240*D)^s → s ≤ n →
    ((cycles (graph (J ∪ R) orient) y s).card:ℝ) ≤ c^s * (D^s / n + (Real.log D)^s)

theorem correction_ge (hc : 1 ≤ c) : c ≤ correctionConstant c := by
  unfold correctionConstant
  nlinarith

theorem PairSample.sample (hn : 0 < n) (hd : 0 < D) (hc : 1 ≤ c)
    (h : PairSample G J R D c) : ∃ A : Edges n, Sample G A D (correctionConstant c) := by
  obtain ⟨A,ha,hr⟩ := correct_colours hn hd hc h.disjoint h.first h.second
  have ho := orient_sub h.orient ha
  have hs : graph A ho ≤ graph (J ∪ R) h.orient := graph_sub _ ha (fun _ he => .inl he)
  refine ⟨A,fun e he => h.sub e (ha he),ho,hr,?_,?_⟩
  · exact fun y s hy => h.girth y s (hy.mono (cycles_mono hs y s))
  · intro y s hy hs'
    have hlog := Real.log_nonneg (show 1 ≤ (D:ℝ) by exact_mod_cast hd)
    exact (Nat.cast_le.mpr (card_le_card (cycles_mono hs y s))).trans
      ((h.counts y s hy hs').trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by linarith) (correction_ge hc) _) (by positivity)))

def PairSamplingLemma : Prop :=
  ∃ (c : ℝ) (D₀ : ℕ), 1 ≤ c ∧ ∀ n D d : ℕ, 0 < n → D₀ ≤ D → 4 ≤ D → 100*D ≤ d →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsRegularOfDegree d → spectral G ((d:ℝ)/(100*D)) →
      ∃ J R : Edges n, PairSample G J R D c

theorem sampling_of_pair (h : PairSamplingLemma) : SamplingLemma := by
  obtain ⟨c,D₀,hc,h⟩ := h
  refine ⟨correctionConstant c,D₀,hc.trans (correction_ge hc),?_⟩
  intro n D d hn hD hd hdeg G idec reg spec
  obtain ⟨J,R,hpair⟩ := h n D d hn hD hd hdeg G reg spec
  exact hpair.sample hn (by omega) hc

end AKSChecks.Arcs
end

