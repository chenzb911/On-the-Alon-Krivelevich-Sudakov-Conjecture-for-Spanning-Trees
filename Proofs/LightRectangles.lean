import CycleKernels
import LightTail

/- A rectangular estimate for the light-pair variance. Only one
vector is partitioned. The other is truncated at the reciprocal scale. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw
open Paired.Seeds ProductLaw
variable {n : ℕ} {p D : ℝ}

namespace Light
open Paired Rings
variable {F : SimpleGraph (Fin n)} [DecidableRel F.Adj] {q : ℝ}

def mean (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (q D : ℝ) (i j : Fin n) :=
  D/q * F.adjMatrix ℝ i j

theorem mean_nonneg (h : Prepared F q D) (i j : Fin n) : 0 ≤ mean F q D i j := by
  have hp := div_nonneg h.dpos.le h.qpos.le
  unfold mean
  rw [SimpleGraph.adjMatrix_apply]
  split <;> positivity

theorem scaled_norm (h : Prepared F q D) (f : Fin n → ℝ) :
    sqMass (op (fun i j => mean F q D i j - D/n) f) ≤ (1/50:ℝ)^2 * sqMass f := by
  let K := fun i j => basis F q i j - 1/(n:ℝ)
  have he : op (fun i j => mean F q D i j - D/n) f = fun i => D * op K f i := by
    funext i
    simp only [op,K,mean,basis,mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [he,Kernels.scale_mass]
  apply (mul_le_mul_of_nonneg_left (h.spec f) (sq_nonneg D)).trans
  have hd := h.dpos
  apply le_of_eq
  field_simp
  ring

theorem rectangle (h : Prepared F q D) {u v : Fin n → ℝ} {a : ℝ}
    (hu : ∀ i, 0 ≤ u i) (hu' : sqMass u ≤ 4*a^2*(∑ i, u i))
    (hv : (∑ j, v j) ≤ 4*n) :
    (∑ i, ∑ j, mean F q D i j * (u i*v j)) ≤
      4*D*(∑ i, u i) + ((∑ i, u i) + a^2*sqMass v) := by
  let w := op (fun i j => mean F q D i j - D/n) v
  have hs := sum_mul_sq_le_sq_mul_sq univ u w
  have hw : sqMass w ≤ sqMass v := by
    exact (scaled_norm h v).trans (by
      linarith only [show 0 ≤ sqMass v from sum_nonneg fun _ _ => sq_nonneg _])
  have hp : 0 ≤ ∑ i, u i := sum_nonneg fun _ _ => hu _
  have hp' : 0 ≤ sqMass v := sum_nonneg fun _ _ => sq_nonneg _
  have he : (∑ i, u i*w i) ≤ (∑ i, u i) + a^2*sqMass v := by
    apply le_of_sq_le_sq _ (by positivity)
    apply hs.trans
    have hh := mul_le_mul hu' hw (show 0 ≤ sqMass w from sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity)
    change sqMass u * sqMass w ≤ _
    linarith only [hh,sq_nonneg ((∑ i, u i) - a^2*sqMass v)]
  have hdecomp : (∑ i, u i*w i) =
      (∑ i, ∑ j, mean F q D i j * (u i*v j)) - D/n*(∑ i, u i)*(∑ j, v j) := by
    rw [mul_sum univ u (D/(n:ℝ)),sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,← sum_sub_distrib]
    simp only [w,op,mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast h.npos.ne'
  have hm := mul_le_mul_of_nonneg_left hv
    (mul_nonneg (div_nonneg h.dpos.le (Nat.cast_nonneg n)) hp)
  rw [show D/n*(∑ i, u i)*(4*n) = 4*D*(∑ i, u i) by field_simp; ring] at hm
  linarith only [he,hdecomp,hm]

end Light

end AKSChecks.Arcs.Draw
end

