import Cylinder

/- Resampling arbitrary sets of coordinates preserves product measure.
The first identity allows a random common stem to be frozen and both
arms to be resampled, even if one of them is empty. -/
open Finset
noncomputable section
namespace AKSChecks.Paired.Seeds
variable {I B : Type*} [DecidableEq I] [Fintype I] [Fintype B]
variable (p : I → B → ℝ) (hp : ∀ i, ∑ b, p i b = 1)
include hp

theorem resample (s : Finset I) (f : (I → B) → ℝ) :
    ∑ w, wt p w * f w = ∑ w, wt p w * ∑ v, wt p v * f (splice s v w) := by
  let g := fun u : (I → B) × (I → B) => wt p u.1 * wt p u.2 * f u.2
  let e := (invol (B := B) s).toPerm
  have h := (Equiv.sum_comp e g).symm
  have hcomp (w v : I → B) : g (e (w,v)) =
      wt p w * (wt p v * f (splice s v w)) := by
    change wt p (splice s w v) * wt p (splice s v w) * f (splice s v w) = _
    rw [preserve,mul_assoc]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [hcomp,← mul_sum] at h
  refine Eq.trans ?_ h
  simp only [g,mul_assoc,← mul_sum,← sum_mul,total p hp,one_mul]

theorem marginal (i : I) (f : B → ℝ) :
    ∑ v, wt p v * f (v i) = ∑ b, p i b * f b := by
  let k := fun j b => p j b * (if j = i then f b else 1)
  have he (v : I → B) : wt p v * f (v i) = ∏ j, k j (v j) := by
    simp only [k,prod_mul_distrib,wt]; simp
  simp_rw [he]
  rw [← Fintype.prod_sum k,← mul_prod_erase _ _ (mem_univ i)]
  have hh : ∏ j ∈ univ.erase i, ∑ b, k j b = 1 := prod_eq_one (by
    intro j hj; simp [k,(mem_erase.mp hj).1,hp])
  rw [hh,mul_one]
  simp [k]

theorem resample_one (i : I) (f : (I → B) → ℝ) :
    ∑ w, wt p w * f w = ∑ w, wt p w * ∑ b, p i b * f (Function.update w i b) := by
  rw [resample p hp {i} f]
  refine sum_congr rfl fun w _ => congrArg (wt p w * ·) ?_
  have he (v : I → B) : splice {i} v w = Function.update w i (v i) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [splice]
    · simp [splice,hj]
  simp_rw [he]
  exact marginal p hp i (fun b => f (Function.update w i b))

end AKSChecks.Paired.Seeds
end
