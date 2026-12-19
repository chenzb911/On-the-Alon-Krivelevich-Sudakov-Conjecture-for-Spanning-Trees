import CycleSupports

/- The diagonal walk estimate for a nonnegative symmetric kernel.
The rank-one term is treated by induction on the walk length, without
any stationarity assumption for the uniform law. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Rings
open Routes Paired Paired.Fork
variable {n : ℕ}

def basis (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (q : ℝ) (i j : Fin n) :=
  G.adjMatrix ℝ i j / q

structure Prepared (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (q D : ℝ) : Prop where
  npos : 0 < n
  qpos : 0 < q
  dpos : 0 < D
  row : ∀ i, ∑ j, basis G q i j ≤ 2
  spec : ∀ f, sqMass (op (fun i j => basis G q i j - 1/(n:ℝ)) f) ≤ (1/(50*D))^2 * sqMass f

variable {K : Fin n → Fin n → ℝ} {β L δ : ℝ}

theorem mass_step (K : Fin n → Fin n → ℝ) (L : ℝ) (hcol : ∀ j, ∑ i, |K i j| ≤ L)
    (f : Fin n → ℝ) : ∑ i, |op K f i| ≤ L * ∑ j, |f j| := by
  apply (sum_le_sum fun i _ => abs_sum_le_sum_abs (fun j => K i j * f j) univ).trans
  simp_rw [abs_mul]
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun j _ => by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol j) (abs_nonneg _)

theorem mass_pow (K : Fin n → Fin n → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hcol : ∀ j, ∑ i, |K i j| ≤ L) (r : Fin n) (s : ℕ) :
    ∑ i, |iter K (point r) s i| ≤ L^s := by
  induction s with
  | zero => simp [iter,point,apply_ite abs]
  | succ s ih =>
    rw [iter,pow_succ']
    exact (mass_step K L hcol _).trans (mul_le_mul_of_nonneg_left ih hL)

def centered (K : Fin n → Fin n → ℝ) (β : ℝ) (i j : Fin n) := K i j - β/n

theorem abs_columns (hn : 0 < n) (hb : 0 ≤ β) (hp : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, K i j = K j i) (hr : ∀ i, ∑ j, K i j ≤ L) (j : Fin n) :
    ∑ i, |centered K β i j| ≤ L+β := by
  calc
    _ ≤ ∑ i, (K j i + β/(n:ℝ)) := by
      apply sum_le_sum
      intro i _
      rw [centered,hs i j]
      simpa only [abs_of_nonneg (hp j i),abs_of_nonneg (by positivity : 0 ≤ β/(n:ℝ))]
        using abs_sub (K j i) (β/(n:ℝ))
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
        mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
      exact add_le_add_right (hr j) _

theorem telescope (hn : 0 < n) (hb : 0 ≤ β) (hL : 0 ≤ L) (hp : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, K i j = K j i) (hr : ∀ i, ∑ j, K i j ≤ L)
    (r : Fin n) (s : ℕ) (i : Fin n) :
    iter K (point r) s i - iter (centered K β) (point r) s i ≤ (L+β)^s / n := by
  induction s generalizing i with
  | zero => rw [iter,iter,sub_self]; positivity
  | succ s ih =>
    let f := iter (centered K β) (point r) s
    have hm := mass_pow _ _ (add_nonneg hL hb) (abs_columns hn hb hp hs hr) r s
    have hmass : ∑ j, f j ≤ (L+β)^s := (sum_le_sum fun j _ => le_abs_self (f j)).trans hm
    rw [iter,iter,op,op,← sum_sub_distrib]
    calc
      _ ≤ ∑ j, (K i j * ((L+β)^s/n) + β/n*f j) := by
        apply sum_le_sum
        intro j _
        rw [centered,sub_mul,sub_sub_eq_add_sub]
        exact (show K i j * _ + β/n*f j - K i j*f j ≤ _ from by
          linarith only [mul_le_mul_of_nonneg_left (ih j) (hp i j)])
      _ ≤ _ := by
        rw [sum_add_distrib,← sum_mul,← mul_sum]
        apply (add_le_add (mul_le_mul_of_nonneg_right (hr i) (by positivity : 0 ≤ (L+β)^s/n))
          (mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ β/(n:ℝ)))).trans
        rw [pow_succ]
        exact le_of_eq (by ring)

theorem diagonal (hn : 0 < n) (hb : 0 ≤ β) (hL : 0 ≤ L) (hd : 0 ≤ δ)
    (hp : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i) (hr : ∀ i, ∑ j, K i j ≤ L)
    (spec : ∀ f, sqMass (op (centered K β) f) ≤ δ^2 * sqMass f) (r : Fin n) (s : ℕ) :
    iter K (point r) s r ≤ (L+β)^s / n + δ^s := by
  have h := contraction_iter _ spec (point r) s
  have h₀ : sqMass (point r) = 1 := by simp [sqMass,point]
  rw [h₀,mul_one] at h
  have h₁ := (single_le_sum (s := univ)
    (f := fun i => (iter (centered K β) (point r) s i)^2)
    (fun _ _ => sq_nonneg _) (mem_univ r)).trans h
  have h₂ := le_of_sq_le_sq h₁ (pow_nonneg hd _)
  exact (sub_le_iff_le_add.mp (telescope hn hb hL hp hs hr r s r)).trans
    (add_le_add_left h₂ _)

end AKSChecks.Arcs.Rings
end
