import CycleKernels

/- The rooted count used for the short-cycle events in the local lemma. -/
open Finset
noncomputable section
namespace AKSChecks.Arcs.Rings
open Paired Paired.Fork Routes
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem basis_nonneg {q : ℝ} (hq : 0 < q) (i j : Fin n) : 0 ≤ basis G q i j := by
  rw [basis,SimpleGraph.adjMatrix_apply]
  split <;> positivity

theorem basis_symm (q : ℝ) (i j : Fin n) : basis G q i j = basis G q j i := by
  simp only [basis,SimpleGraph.adjMatrix_apply,G.adj_comm i j]

theorem run_mass (q : ℝ) (r : Fin n) (s : ℕ) (x : Fin n) :
    ((runs G r s x).card:ℝ) * (1/q)^s = iter (basis G q) (point r) s x := by
  induction s generalizing x with
  | zero =>
    have he : runs G r 0 x = if x = r then {[]} else ∅ := by
      ext w
      cases w <;> by_cases hx : x = r <;> simp [mem_runs,hx,tip,trace,Ne.symm]
    rw [he]
    simp [iter,point]
    split <;> simp
  | succ s ih =>
    rw [runs_succ,iter,op,sum_mul]
    apply sum_congr rfl
    intro y _
    rw [← ih y,pow_succ,basis]
    ring

theorem short_bound (q D : ℝ) (r : Fin n) (s : ℕ) (h : Prepared G q D) :
    ((cycles G r s).card:ℝ) * (8 * (D/q))^s ≤ (24*D)^s / n + (8/50:ℝ)^s := by
  have hd := h.dpos
  have hq := h.qpos
  have hh := diagonal (K := basis G q) (β := 1) (L := 2) (δ := 1/(50*D))
    h.npos (by norm_num) (by norm_num) (by positivity) (basis_nonneg G hq) (basis_symm G q)
    h.row h.spec r s
  have hs : cycles G r s ⊆ runs G r s r := filter_subset _ _
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs))
    (by positivity : 0 ≤ (8*(D/q))^s)).trans
  rw [show 8*(D/q) = (1/q)*(8*D) by ring,mul_pow,← mul_assoc,run_mass]
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (8*D)^s)).trans
  rw [add_mul,div_mul_eq_mul_div,← mul_pow,← mul_pow]
  rw [show ((2:ℝ)+1)*(8*D) = 24*D by ring,show 1/(50*D)*(8*D)=8/50 by field_simp; ring]

end AKSChecks.Arcs.Rings
end
