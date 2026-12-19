import HalvingLoss

/- Squared Euclidean estimates with additive, rather than multiplicative,
loss in the operator norm. -/
open Finset
noncomputable section
namespace AKSChecks.Arcs.Thin
open Paired Rings
variable {n : ℕ}

theorem triangle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v f : Fin n → ℝ)
    (hu : sqMass u ≤ a^2*sqMass f) (hv : sqMass v ≤ b^2*sqMass f) :
    sqMass (fun i => u i + v i) ≤ (a+b)^2 * sqMass f := by
  have hh : a*b*sqMass (fun i => u i + v i) ≤ (a+b)*(b*sqMass u + a*sqMass v) := by
    unfold sqMass
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro i _
    dsimp only
    nlinarith only [sq_nonneg (b*u i - a*v i)]
  apply le_of_mul_le_mul_left _ (show 0 < a*b by positivity)
  apply hh.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hu hb.le)
    (mul_le_mul_of_nonneg_left hv ha.le)) (add_pos ha hb).le).trans
  exact le_of_eq (by ring)

structure Balanced (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (q D ε : ℝ) : Prop where
  deg : ∀ v, |(F.degree v:ℝ)/q - 1| ≤ ε
  spec : ∀ f, sqMass (op (fun i j => basis F q i j - 1/(n:ℝ)) f) ≤
    (1/(100*D)+ε)^2 * sqMass f

variable {C D q ε : ℝ} {F H : SimpleGraph (Fin n)} [DecidableRel F.Adj] [DecidableRel H.Adj]

theorem Balanced.mono (hd : 0 < D) (hp : 0 ≤ ε) {t : ℝ} (ht : ε ≤ t)
    (h : Balanced F q D ε) : Balanced F q D t := by
  refine ⟨fun i => (h.deg i).trans ht,fun f => (h.spec f).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _)
    (sum_nonneg fun _ _ => sq_nonneg _)

theorem Balanced.degrees (hq : 0 < q) (he : ε ≤ 1/32) (h : Balanced F q D ε)
    (v : Fin n) : 31*q/32 ≤ (F.degree v:ℝ) ∧ (F.degree v:ℝ) ≤ 33*q/32 := by
  obtain ⟨hl,hu⟩ := abs_le.mp ((h.deg v).trans he)
  have hl' := (le_div_iff₀ hq).mp (show 31/32 ≤ (F.degree v:ℝ)/q by linarith)
  have hu' := (div_le_iff₀ hq).mp (show (F.degree v:ℝ)/q ≤ 33/32 by linarith)
  constructor <;> linarith

theorem Balanced.prepared (hn : 0 < n) (hd : 0 < D) (hq : 0 < q) (hp : 0 ≤ ε)
    (hs : ε ≤ 1/(100*D)) (he : ε ≤ 1/32) (h : Balanced F q D ε) :
    Prepared F q D := by
  refine ⟨hn,hq,hd,?_,?_⟩
  · intro v
    have ha : ∑ j, F.adjMatrix ℝ v j = (F.degree v:ℝ) := by
      simpa [dotProduct] using F.adjMatrix_dotProduct v (fun _ => (1:ℝ))
    unfold basis
    simp_rw [div_eq_mul_inv,← sum_mul,ha,← div_eq_mul_inv,div_le_iff₀ hq]
    linarith [(h.degrees hq he v).2]
  intro f
  apply (h.spec f).trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  rw [show 1/(50*D) = 1/(100*D) + 1/(100*D) by ring]
  linarith

theorem spec_step (hc : 1 ≤ C) (hd : 0 < D) (hq : 0 < q)
    (h : Balanced F q D (loss C q))
    (hs : ∀ f, sqMass (op (fun i j => H.adjMatrix ℝ i j - F.adjMatrix ℝ i j /2) f) ≤
      (C*q^(5/6:ℝ))^2 * sqMass f) (f : Fin n → ℝ) :
    sqMass (op (fun i j => basis H (q/2) i j - 1/(n:ℝ)) f) ≤
      (1/(100*D) + (loss C q + increment C q))^2 * sqMass f := by
  let K := fun i j => H.adjMatrix ℝ i j - F.adjMatrix ℝ i j /2
  let U := fun i j => basis F q i j - 1/(n:ℝ)
  have he : op (fun i j => basis H (q/2) i j - 1/(n:ℝ)) f =
      fun i => op U f i + (2/q) * op K f i := by
    funext i
    rw [op,op,op,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold U K basis
    ring
  have hc' : 0 < C := by linarith
  rw [he,← add_assoc]
  apply triangle (by unfold loss; positivity) (by unfold increment; positivity) _ _ _ (h.spec f)
  rw [Kernels.scale_mass,← step_factor hq C,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs f) (sq_nonneg _)

end AKSChecks.Arcs.Thin
end
