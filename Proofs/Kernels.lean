import Bridge
import Fork

/- Equations (0) and (1). Derive the bounds for both real and complex
vectors from a real adjacency bound on the orthogonal complement of
the constants. Also treat killed restrictions of tree transitions. -/
open Finset
noncomputable section
namespace AKSChecks.Kernels
open Paired Messages Trees
variable {X : Type*} [Fintype X]

theorem complex_bound (K : X → X → ℝ) {δ : ℝ}
    (h : ∀ f, sqMass (op K f) ≤ δ^2 * sqMass f) (f : X → ℂ) :
    ∑ x, ‖act (fun i j => (K i j:ℂ)) f x‖^2 ≤ δ^2 * ∑ x, ‖f x‖^2 := by
  have he (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  simp only [he,act,Complex.re_sum,Complex.im_sum,Complex.re_ofReal_mul,
    Complex.im_ofReal_mul,sum_add_distrib,mul_add]
  exact add_le_add (h (fun i => (f i).re)) (h (fun i => (f i).im))

theorem schur (K : X → X → ℝ) (f : X → ℝ) {a b : ℝ}
    (hp : ∀ x y, 0 ≤ K x y) (ha : 0 ≤ a)
    (row : ∀ x, ∑ y, K x y ≤ a) (col : ∀ y, ∑ x, K x y ≤ b) :
    sqMass (op K f) ≤ a * b * sqMass f := by
  have hx (x : X) : (op K f x)^2 ≤ a * ∑ y, K x y * (f y)^2 := by
    have hc := sum_mul_sq_le_sq_mul_sq (univ : Finset X)
      (fun y => Real.sqrt (K x y)) (fun y => Real.sqrt (K x y) * f y)
    simp only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (hp _ _)] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right (row x)
      (sum_nonneg fun i _ => mul_nonneg (hp _ _) (sq_nonneg _)))
  apply (sum_le_sum (fun x _ => hx x)).trans
  rw [← mul_sum,mul_assoc,sum_comm]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [sqMass,mul_sum]
  exact sum_le_sum (fun i _ => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (col i) (sq_nonneg _))

theorem add_mass (f g : X → ℝ) : sqMass (fun i => f i + g i) ≤
    2 * (sqMass f + sqMass g) := by
  rw [sqMass,sqMass,sqMass,← sum_add_distrib,mul_sum]
  exact sum_le_sum (fun i _ => by nlinarith [sq_nonneg (f i - g i)])

theorem scale_mass (a : ℝ) (f : X → ℝ) :
    sqMass (fun i => a * f i) = a^2 * sqMass f := by
  simp only [sqMass,mul_pow,mul_sum]

/-- Split the adjacency matrix into the child operator and its transpose.
A finite ball may lose edges at its boundary. -/
theorem killed_tree (A : X → X → ℝ) {d : ℝ} (hd : 0 < d)
    (hp : ∀ x y, 0 ≤ A x y) (children : ∀ x, ∑ y, A x y ≤ d)
    (parent : ∀ y, ∑ x, A x y ≤ 1) (f : X → ℝ) :
    sqMass (op (fun x y => A x y + A y x) f) ≤ 4*d * sqMass f := by
  have h := schur A f hp hd.le children parent
  have ht := schur (fun x y => A y x) f (fun x y => hp y x) (by norm_num : (0:ℝ) ≤ 1)
    parent children
  have eq : op (fun x y => A x y + A y x) f =
      fun x => op A f x + op (fun i j => A j i) f x := by
    funext x
    simp [op,add_mul,sum_add_distrib]
  rw [eq]
  apply (add_mass _ _).trans
  linarith

/-- Common estimate for the holding term in the base and lifted chains. -/
theorem lazy_bound (g f : X → ℝ) {α β δ : ℝ} (hg : sqMass g ≤ α * sqMass f)
    (hb : 0 ≤ β) (hb1 : β ≤ 1) (hδ : 2*(α + β^2) ≤ δ^2) :
    sqMass (fun x => (1-β)*g x + β*f x) ≤ δ^2 * sqMass f := by
  apply (add_mass (fun x => (1-β)*g x) (fun x => β*f x)).trans
  rw [scale_mass,scale_mass]
  have ht : (1-β)^2 * sqMass g ≤ α * sqMass f :=
    (mul_le_of_le_one_left (sum_nonneg (fun _ _ => sq_nonneg _))
      (show (1-β)^2 ≤ 1 by nlinarith)).trans hg
  have h0 : 0 ≤ sqMass f := sum_nonneg fun _ _ => sq_nonneg _
  linarith [mul_le_mul_of_nonneg_right hδ h0]

theorem lifted_bound [DecidableEq X] (A : X → X → ℝ) {d β δ : ℝ} (hd : 0 < d)
    (hp : ∀ x y, 0 ≤ A x y) (children : ∀ x, ∑ y, A x y ≤ d)
    (parent : ∀ y, ∑ x, A x y ≤ 1) (hb : 0 ≤ β) (hb1 : β ≤ 1)
    (hδ : 2*(4/d + β^2) ≤ δ^2) (f : X → ℝ) :
    sqMass (op (fun x y => (1-β)*((A x y+A y x)/d) + if x = y then β else 0) f)
      ≤ δ^2 * sqMass f := by
  let g := op (fun x y => A x y + A y x) f
  have h : sqMass (fun x => (1/d)*g x) ≤ 4/d * sqMass f := by
    rw [scale_mass]
    apply (mul_le_mul_of_nonneg_left (killed_tree A hd hp children parent f)
      (sq_nonneg (1/d))).trans
    exact le_of_eq (by field_simp; ring)
  have eq : op (fun x y => (1-β)*((A x y+A y x)/d) + if x = y then β else 0) f =
      fun x => (1-β)*((1/d)*g x) + β*f x := by
    funext x
    change (∑ y, ((1-β)*((A x y+A y x)/d) + if x = y then β else 0) * f y) =
      (1-β)*((1/d)*(∑ y, (A x y + A y x) * f y)) + β*f x
    rw [show (∑ y, ((1-β)*((A x y+A y x)/d) + if x = y then β else 0) * f y) =
        (∑ y, (1-β)*((A x y+A y x)/d)*f y) + β*f x by
          simp only [add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]]
    simp only [mul_sum]
    congr 1
    exact sum_congr rfl (fun y _ => by ring)
  rw [eq]
  exact lazy_bound _ f h hb hb1 hδ

variable {n d : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]

def prob (d : ℕ) (x y : Fin n) := (1-1/(n:ℝ))*(H.adjMatrix ℝ x y / d) +
  (if x = y then (1:ℝ) else 0)/n
def centered (d : ℕ) (x y : Fin n) := prob H d x y - 1/(n:ℝ)

theorem row_adj (reg : H.IsRegularOfDegree d) (x : Fin n) : ∑ y, H.adjMatrix ℝ x y = d := by
  simpa [dotProduct, reg x] using H.adjMatrix_dotProduct x (fun _ => (1:ℝ))

theorem constant_bounds (hn : 0 < n) : 0 ≤ 1/(n:ℝ) ∧ 1/(n:ℝ) ≤ 1 := by
  constructor
  · positivity
  · exact (div_le_iff₀ (by positivity)).mpr (by simpa using (show (1:ℝ) ≤ n by exact_mod_cast hn))

theorem prob_rows (hd : 0 < d) (reg : H.IsRegularOfDegree d) (x : Fin n) :
    ∑ y, prob H d x y = 1 := by
  simp only [prob,sum_add_distrib,← mul_sum,div_eq_mul_inv,← sum_mul,row_adj H reg x,sum_ite_eq,mem_univ,if_true]
  rw [mul_inv_cancel₀ (by positivity : (d:ℝ) ≠ 0)]
  ring

theorem prob_nonneg (hn : 0 < n) (d : ℕ) (x y : Fin n) : 0 ≤ prob H d x y := by
  have h := sub_nonneg.mpr (constant_bounds hn).2
  unfold prob
  rw [SimpleGraph.adjMatrix_apply]
  split <;> split <;> positivity

theorem real_W (d : ℕ) (x y : Fin n) : W H d x y = (centered H d x y : ℂ) := by
  simp [W,centered,prob,SimpleGraph.adjMatrix_apply,apply_ite Complex.ofReal]

theorem row (hn : 0 < n) (hd : 0 < d) (reg : H.IsRegularOfDegree d) (x : Fin n) :
    ∑ y, ‖W H d x y‖ ≤ 2 := by
  simp only [real_W,Complex.norm_real,Real.norm_eq_abs,centered]
  calc
    _ ≤ ∑ y, (prob H d x y + 1/(n:ℝ)) := by
      apply sum_le_sum
      intro y _
      simpa only [abs_of_nonneg (prob_nonneg H hn d x y),abs_of_nonneg (constant_bounds hn).1] using
        (abs_sub (prob H d x y) (1/(n:ℝ)))
    _ = 2 := by
      rw [sum_add_distrib,prob_rows H hd reg,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
      ring

def deviation (f : Fin n → ℝ) (x : Fin n) := f x - (∑ z, f z) / n

theorem dev_sum (hn : 0 < n) (f : Fin n → ℝ) : ∑ x, deviation f x = 0 := by
  rw [show deviation f = fun x => f x - (∑ z, f z) / n from rfl,sum_sub_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),sub_self]

theorem dev_bound (hn : 0 < n) (f : Fin n → ℝ) : sqMass (deviation f) ≤ sqMass f := by
  let c := (∑ z, f z) / n
  have he (x : Fin n) : f x^2 = deviation f x ^ 2 + 2*c * deviation f x + c^2 := by
    unfold deviation c
    ring
  unfold sqMass
  simp_rw [he,sum_add_distrib,← mul_sum,dev_sum hn,mul_zero,add_zero]
  exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => sq_nonneg _))

theorem centered_action (hn : 0 < n) (hd : 0 < d) (reg : H.IsRegularOfDegree d)
    (f : Fin n → ℝ) : op (centered H d) f =
      fun x => (1 - 1/(n:ℝ)) * (1/(d:ℝ) * op (H.adjMatrix ℝ) (deviation f) x) +
        (1/(n:ℝ))*deviation f x := by
  funext x
  have he (i : Fin n) : centered H d x i * f i =
      ((1-1/(n:ℝ)) * (1/(d:ℝ))) * (H.adjMatrix ℝ x i * f i) +
        (if x = i then 1/(n:ℝ)*f i else 0) - (1/(n:ℝ))*f i := by
    unfold centered prob
    split <;> ring
  have ea : op (H.adjMatrix ℝ) (deviation f) x =
      op (H.adjMatrix ℝ) f x - (d:ℝ) * ((∑ z, f z) / n) := by
    simp only [op,deviation,mul_sub,sum_sub_distrib,← sum_mul,row_adj H reg x]
  rw [ea]
  change ∑ i, centered H d x i * f i = _
  simp only [he,sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,if_true,← mul_sum]
  unfold op deviation
  field_simp
  ring

theorem centered_bound (hn : 0 < n) (hd : 0 < d) (reg : H.IsRegularOfDegree d)
    {lam δ : ℝ} (spec : spectral H lam)
    (hδ : 2*((lam / d)^2 + (1/(n:ℝ))^2) ≤ δ^2) (f : Fin n → ℝ) :
    sqMass (op (centered H d) f) ≤ δ^2 * sqMass f := by
  have h : sqMass (op (H.adjMatrix ℝ) (deviation f)) ≤ lam^2 * sqMass (deviation f) :=
    spec _ (dev_sum hn f)
  have hp : sqMass (fun x => 1/(d:ℝ)*op (H.adjMatrix ℝ) (deviation f) x) ≤
      (lam / d)^2 * sqMass (deviation f) := by
    rw [scale_mass]
    apply (mul_le_mul_of_nonneg_left h (sq_nonneg (1/(d:ℝ)))).trans
    exact le_of_eq (by ring)
  rw [centered_action H hn hd reg]
  exact (lazy_bound _ _ hp (constant_bounds hn).1 (constant_bounds hn).2 hδ).trans
    (mul_le_mul_of_nonneg_left (dev_bound hn f) (sq_nonneg _))

theorem message_bound (hn : 0 < n) (hd : 0 < d) (reg : H.IsRegularOfDegree d)
    {lam δ : ℝ} (spec : spectral H lam)
    (hδ : 2*((lam / d)^2 + (1/(n:ℝ))^2) ≤ δ^2) (f : Fin n → ℂ) :
    ∑ x, ‖act (W H d) f x‖^2 ≤ δ^2 * ∑ x, ‖f x‖^2 := by
  rw [show W H d = fun x y => (centered H d x y:ℂ) from funext fun x => funext (real_W H d x)]
  exact complex_bound _ (centered_bound H hn hd reg spec hδ) f

end AKSChecks.Kernels
end
