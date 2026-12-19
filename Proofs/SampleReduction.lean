import SparseHost

/- A single adjacent pair already forces the needed lower bound on
the degree of the original regular graph. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs
open Sampling Routes Paired Kernels Reduction Trees
variable {n d : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

theorem spectral_lower {x y : Fin n} (hxy : G.Adj x y) {L : ℝ} (hl : 0 ≤ L)
    (h : Trees.spectral G L) : 1 ≤ L := by
  let f := fun i => (if i = x then (1:ℝ) else 0) - (if i = y then 1 else 0)
  have hz : ∑ i, f i = 0 := by simp [f,sum_sub_distrib]
  have hm : ∑ i, (f i)^2 = 2 := by
    have he (i : Fin n) : (f i)^2 =
        (if i = x then (1:ℝ) else 0) + (if i = y then 1 else 0) := by
      by_cases hi : i = x
      · simp [f,hi,hxy.ne]
      by_cases hj : i = y <;> simp [f,hi,hj,Ne.symm hxy.ne]
    simp_rw [he]
    norm_num [sum_add_distrib]
  have he (i : Fin n) : ∑ j, G.adjMatrix ℝ i j * f j =
      G.adjMatrix ℝ i x - G.adjMatrix ℝ i y := by
    simp [f,mul_sub,mul_ite,sum_sub_distrib]
  let v := fun i => (G.adjMatrix ℝ i x - G.adjMatrix ℝ i y)^2
  have hh := h f hz
  simp_rw [he,hm] at hh
  have h2 : (2:ℝ) ≤ ∑ i, v i := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ {x,y})
      (fun i _ _ => sq_nonneg (G.adjMatrix ℝ i x - G.adjMatrix ℝ i y)))
    norm_num [v,hxy.ne,SimpleGraph.adjMatrix_apply,hxy,hxy.symm]
  nlinarith [h2.trans hh]

theorem degree_lower (hn : 0 < n) (hd : 0 < d) (reg : G.IsRegularOfDegree d) {D : ℕ}
    (hD : 0 < D) (spec : spectral G ((d:ℝ)/(100*D))) : 100*D ≤ d := by
  let x : Fin n := ⟨0,hn⟩
  have hx : 0 < (G.neighborFinset x).card := by
    rw [G.card_neighborFinset_eq_degree,reg.degree_eq]
    exact hd
  obtain ⟨y,hy⟩ := card_pos.mp hx
  have h := spectral_lower (G.mem_neighborFinset x y |>.mp hy) (by positivity : 0 ≤ (d:ℝ)/(100*D)) spec
  rw [le_div_iff₀ (by positivity),one_mul] at h
  exact_mod_cast h

def SamplingLemma : Prop :=
  ∃ (c : ℝ) (D₀ : ℕ), 1 ≤ c ∧ ∀ n D d : ℕ, 0 < n → D₀ ≤ D → 4 ≤ D → 100*D ≤ d →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsRegularOfDegree d → spectral G ((d:ℝ)/(100*D)) →
      ∃ A : Edges n, Sample G A D c

theorem host_from_sample (h : SamplingLemma) : HostLemma := by
  obtain ⟨c,D₀,hc,h⟩ := h
  refine ⟨16*c,max (max D₀ 4) ⌈(12*c)^2⌉₊,by linarith,?_⟩
  intro n D d hn hD hd G idec reg spec
  have h4 : 4 ≤ D := by omega
  have hh : (12*c)^2 ≤ D := Nat.le_ceil _ |>.trans
    (Nat.cast_le.mpr (show ⌈(12*c)^2⌉₊ ≤ D by omega))
  obtain ⟨A,ha⟩ := h n D d hn (by omega) h4 (degree_lower hn hd reg (by omega) spec) G reg spec
  exact ha.finish hc (by exact_mod_cast h4) hh

theorem from_sampling_and_witnesses (h : SamplingLemma) (e : WitnessExpansion) :
    MainStatement :=
  from_host_and_witnesses (host_from_sample h) e

end AKSChecks.Arcs
end
