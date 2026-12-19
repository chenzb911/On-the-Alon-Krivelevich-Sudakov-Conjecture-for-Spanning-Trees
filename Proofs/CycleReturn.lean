import Routes

/- Section 3. Numerical estimates after the deletion of a simple cycle.
The spectral hypothesis is on the original adjacency operator. -/
open Finset
noncomputable section
namespace AKSChecks.Routes
open Paired Paired.Fork Kernels
variable {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def walk (d : ℕ) (i j : Fin n) := G.adjMatrix ℝ i j / d

theorem centered_walk (hd : 0 < d) (reg : G.IsRegularOfDegree d) (f : Fin n → ℝ) :
    op (fun i j => walk G d i j - 1/(n:ℝ)) f =
    fun x => (1/(d:ℝ)) * op (G.adjMatrix ℝ) (deviation f) x := by
  funext x
  have hr : op (G.adjMatrix ℝ) (deviation f) x =
      op (G.adjMatrix ℝ) f x - d * ((∑ i, f i)/n) := by
    simp only [op,deviation,mul_sub,sum_sub_distrib,← sum_mul,row_adj G reg]
  rw [hr,op,op]
  simp only [walk,sub_mul,sum_sub_distrib,div_mul_eq_mul_div,← sum_mul,← mul_sum]
  simp only [div_eq_mul_inv,← sum_mul,← mul_sum]
  field_simp


theorem ordinary_bound (hn : 0 < n) (hd : 0 < d) (reg : G.IsRegularOfDegree d)
    {δ : ℝ} (hδ : 0 < δ) (spec : Trees.spectral G (δ*d)) (r : Fin n) (h : ℕ) :
    ((runs G r h r).card:ℝ) * (1/(d:ℝ))^h ≤ 1/(n:ℝ) + δ^h := by
  let μ := 1/(n:ℝ)
  have row (x : Fin n) : ∑ y, walk G d x y * μ = μ := by
    rw [← sum_mul]
    simp only [walk,div_eq_mul_inv,← sum_mul,row_adj G reg, mul_inv_cancel₀
      (by positivity : (d:ℝ) ≠ 0),one_mul]
  have col (y : Fin n) : ∑ x, μ * walk G d x y = μ := by
    apply Eq.trans _ (row y)
    apply sum_congr rfl
    intro x _
    simp only [walk,SimpleGraph.adjMatrix_apply,show G.Adj x y ↔ G.Adj y x from G.adj_comm x y,
      mul_comm]
  have idem : ∑ _ : Fin n, μ * μ = μ := by
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_assoc]
    unfold μ
    field_simp
  have hs (f : Fin n → ℝ) :
      sqMass (op (fun i j => walk G d i j - μ) f) ≤ δ^2 * sqMass f := by
    rw [centered_walk G hd reg,scale_mass]
    have hh : sqMass (op (G.adjMatrix ℝ) (deviation f)) ≤ (δ*d)^2 * sqMass (deviation f) :=
      spec _ (dev_sum hn f)
    apply (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans
    rw [← mul_assoc,← mul_pow,show (1:ℝ)/d*(δ*d)=δ by field_simp]
    exact mul_le_mul_of_nonneg_left (dev_bound hn f) (sq_nonneg _)
  rw [ordinary G r]
  cases h with
  | zero => simp [iter,point]
  | succ k =>
    have hh := spectral_powers (walk G d) μ row col idem hs (point r) k
    simp [point,sqMass] at hh
    have he := (single_le_sum (s := univ) (f := fun x => (stepPower (walk G d) k x r - μ)^2)
      (fun _ _ => sq_nonneg _) (mem_univ r)).trans hh
    change iter (walk G d) (point r) (k+1) r ≤ μ + δ^(k+1)
    rw [← power_action]
    simp [op,point]
    nlinarith [pow_pos hδ (k+1)]

def rate (μ δ : ℝ) (h : ℕ) := μ + Real.sqrt (μ * δ^h)
variable {δ μ C : ℝ}

theorem rate_nonneg (hm : 0 ≤ μ) (δ : ℝ) (h : ℕ) : 0 ≤ rate μ δ h :=
  add_nonneg hm (Real.sqrt_nonneg _)

theorem rate_shift (hm : 0 ≤ μ) (hd : 0 < δ) (h1 : δ ≤ 1) (k s : ℕ) :
    δ^k * rate μ δ s ≤ rate μ δ (k+s) := by
  have h := pow_le_one₀ hd.le h1 (n := k)
  rw [rate,rate,mul_add]
  apply add_le_add (mul_le_of_le_one_left hm h)
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  rw [mul_pow,Real.sq_sqrt (by positivity),pow_add]
  have ht := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hd.le h1
    (show k ≤ k*2 by omega)) (by positivity : 0 ≤ μ * δ^s)
  rw [pow_mul] at ht
  linarith

theorem rate_product (hm : 0 ≤ μ) (hm1 : μ ≤ 1) (hd : 0 < δ) (h1 : δ ≤ 1)
    (k s : ℕ) : (μ + δ^k) * rate μ δ s ≤ 3 * rate μ δ (k+s) := by
  have h : rate μ δ s ≤ 2 := by
    have h' : Real.sqrt (μ * δ^s) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using
        (mul_le_of_le_one_right hm (pow_le_one₀ hd.le h1 (n := s))).trans hm1⟩
    unfold rate
    linarith
  rw [add_mul]
  have hh : μ ≤ rate μ δ (k+s) := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  linarith [mul_le_mul_of_nonneg_left h hm,rate_shift hm hd h1 k s]

/-- The host lemma counts oriented cycles starting at a prescribed vertex.
Girth is stated in its power form, so no logarithm base conversion enters
the finite counting argument. -/
structure Host (d : ℕ) (δ C D : ℝ) : Prop where
  npos : 0 < n
  deg : 0 < d
  reg : G.IsRegularOfDegree d
  spec : Trees.spectral G (δ*d)
  pos : 0 < δ
  small : δ ≤ 1
  large : 1 ≤ C
  Dpos : 1 ≤ D
  Dle : D ≤ d
  rateD : (Real.log D / d)^2 * (240*D) ≤ δ
  inverse : 1/(d:ℝ) ≤ δ^2
  girth : ∀ y s, (cycles G y s).Nonempty → (n:ℝ) < (240*D)^s
  counts : ∀ y s, (n:ℝ) < (240*D)^s → s ≤ n →
    ((cycles G y s).card:ℝ) ≤ C^s * (D^s / n + (Real.log D)^s)

variable {G} {D : ℝ} (a : Host G d δ C D)

include a

theorem normalized (y : Fin n) (s : ℕ) :
    ((cycles G y s).card:ℝ)*(1/(d:ℝ))^s ≤ C^s * rate (1/n) δ s := by
  have hn := a.npos
  have hd := a.deg
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one a.Dpos
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one a.large
  have hδ := a.pos
  rcases (cycles G y s).eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) (rate_nonneg (by positivity) _ _)
  have hg := a.girth y s h
  have hs := (length_bounds G y h.choose_spec).2
  rw [Fintype.card_fin] at hs
  apply (mul_le_mul_of_nonneg_right (a.counts y s hg hs) (by positivity : 0 ≤ (1/(d:ℝ))^s)).trans
  rw [mul_assoc,add_mul,rate]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · rw [div_mul_eq_mul_div,← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (by positivity)
      (by rw [← mul_div_assoc,mul_one]; exact (div_le_one (by positivity)).mpr a.Dle)) (by positivity)
  · rw [← mul_pow,← mul_div_assoc,mul_one]
    have hlog := Real.log_nonneg a.Dpos
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [← pow_mul,mul_comm s,pow_mul,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_left hg.le (by positivity : 0 ≤ ((Real.log D / d)^2)^s)).trans
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) a.rateD s

theorem shell (r : Fin n) (h : ℕ) :
    ((reduced G r h).card:ℝ) * (1/(d:ℝ))^h ≤
      ((h:ℝ)+1)^2 * (C^h * (3 * rate (1/n) δ h)) := by
  let N (s : ℕ) := C^s * rate (1/n) δ s / (1/(d:ℝ))^s
  have hd := a.deg
  have hn := a.npos
  have hc := a.large
  have hm := constant_bounds hn
  have hn' (y : Fin n) (s : ℕ) : (cycles G y s).card ≤ N s :=
    (le_div_iff₀ (by positivity : 0 < (1/(d:ℝ))^s)).mpr (normalized a y s)
  apply (mul_le_mul_of_nonneg_right (shell_count G r h N hn') (by positivity : 0 ≤ (1/(d:ℝ))^h)).trans
  rw [sum_mul]
  calc
    _ ≤ ∑ _ ∈ range (h+1), ((h:ℝ)+1) * (C^h * (3 * rate (1/n) δ h)) := by
      apply sum_le_sum
      intro s hs
      have hs' : s ≤ h := Nat.le_of_lt_succ (mem_range.mp hs)
      have hk := Nat.sub_add_cancel hs'
      have hr : 0 ≤ rate (1/n) δ s := rate_nonneg hm.1 _ _
      have hg := ordinary_bound G hn hd a.reg a.pos a.spec r (h-s)
      let R := ((runs G r (h-s) r).card:ℝ)
      have he : ((h:ℝ)+1) * R * N s * (1/(d:ℝ))^h =
          ((h:ℝ)+1) * (C^s * (R * (1/(d:ℝ))^(h-s) * rate (1/n) δ s)) := by
        have hw : (1/(d:ℝ))^h = (1/(d:ℝ))^(h-s) * (1/(d:ℝ))^s := by
          rw [← pow_add,hk]
        rw [hw]
        unfold N
        have hh : (1/(d:ℝ))^s ≠ 0 := by positivity
        field_simp
        ring
      rw [he]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hprod := rate_product hm.1 hm.2 a.pos a.small (h-s) s
      rw [hk] at hprod
      exact mul_le_mul (pow_le_pow_right₀ hc hs')
        ((mul_le_mul_of_nonneg_right hg hr).trans hprod) (by unfold R; positivity) (by positivity)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,sq,mul_assoc]

end AKSChecks.Routes
end
