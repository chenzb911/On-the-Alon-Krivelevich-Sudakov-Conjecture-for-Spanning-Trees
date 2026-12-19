import HostParameters

/- The host construction and the exact representation of cumulants
by legal sums imply the quantitative spanning-tree theorem. -/
open Finset
noncomputable section
namespace AKSChecks.Reduction
open Trees Routes Sampling Sampling.Forest

def HostLemma : Prop :=
  ∃ (c : ℝ) (D₀ : ℕ), 0 ≤ c ∧ ∀ n D d : ℕ, 0 < n → D₀ ≤ D → 0 < d →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsRegularOfDegree d → spectral G ((d:ℝ)/(100*D)) →
      ∃ (H : SimpleGraph (Fin n)) (k : ℕ) (_ : DecidableRel H.Adj), H ≤ G ∧ Controlled H k c D

def WitnessExpansion : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    H.IsRegularOfDegree k → ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], T.IsTree →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → Forest.Expansion H k ρ (edges T)

theorem from_host_and_witnesses (supply : HostLemma) (expand : WitnessExpansion) :
    MainStatement := by
  obtain ⟨c,D₀,hc,supply⟩ := supply
  let C := max 3840 c
  have hC : 3840 ≤ C := le_max_left _ _
  have hc' : c ≤ C := le_max_right _ _
  have hpos : 0 < C := by linarith
  let a := max (max 1 (D₀:ℝ)) (max ((3*C)^2) (threshold (factor C) (3*C)))
  have ha1 : 1 ≤ a := le_trans (le_max_left _ _) (le_max_left _ _)
  have hD₀ : (D₀:ℝ) ≤ a := le_trans (le_max_right _ _) (le_max_left _ _)
  have hs : (3*C)^2 ≤ a := le_trans (le_max_left _ _) (le_max_right _ _)
  have ht : threshold (factor C) (3*C) ≤ a := le_trans (le_max_right _ _) (le_max_right _ _)
  have ha : 0 < a := by linarith
  refine ⟨100*(a+1),by positivity,?_⟩
  intro Δ hΔ n d hd G idec reg spec T tdec tree deg
  obtain ⟨x⟩ := tree.isConnected.nonempty
  have hn := Nat.zero_lt_of_lt x.isLt
  let D := ⌈a * (Δ:ℝ)^4⌉₊
  have hd1 : (1:ℝ) ≤ Δ := by exact_mod_cast (show 1 ≤ Δ by omega)
  obtain ⟨hlo,hhi⟩ := round_parameter ha1 hΔ
  have haD : a ≤ (D:ℝ) :=
    (le_mul_of_one_le_right ha.le (one_le_pow₀ hd1)).trans hlo
  have hD : D₀ ≤ D := by exact_mod_cast hD₀.trans haD
  have hDpos : (0:ℝ) < D := ha.trans_le haD
  have hspec : spectral G ((d:ℝ) / (100*D)) := by
    apply spectral_mono G (by positivity : 0 ≤ (d:ℝ) / (100*(a+1)*(Δ:ℝ)^4)) _ spec
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hhi (by norm_num))
  obtain ⟨H,k,hdec,hsub,good⟩ := supply n D d hn hD hd G reg hspec
  have h1 : 3*(C/Real.sqrt D) ≤ 1 := by
    rw [← mul_div_assoc]
    exact (div_le_one (by positivity)).mpr ((Real.le_sqrt (by positivity) hDpos.le).mpr (hs.trans haD))
  have hhost := (good.enlarge hc (ha1.trans haD) hc').host hn (ha1.trans haD) hC h1
  have hsmall := parameter_small (factor_pos C).le (by positivity : 0 < 3*C) hDpos
    (Nat.cast_nonneg Δ) ((mul_le_mul_of_nonneg_right ht (by positivity)).trans hlo)
  rw [mul_div_assoc] at hsmall
  exact Forest.embeds tree hsub hhost h1 (by positivity) hsmall (ordered tree deg)
    (expand n k hn hhost.deg H hhost.reg T tree _ (by positivity) h1)

end AKSChecks.Reduction
end
