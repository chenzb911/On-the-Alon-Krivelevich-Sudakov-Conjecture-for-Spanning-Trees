import Paired

/- Section 4. Finite generating functions for ordered lists. Word
positions start at zero, so position p in this file is p+1 in the paper. -/
open Finset
noncomputable section
namespace AKSChecks.Messages
namespace Words
variable {Y : Type*} [DecidableEq Y]

def words (A : Finset Y) : ℕ → Finset (List Y)
  | 0 => {[]}
  | n+1 => insert [] ((A ×ˢ words A n).image (fun t => t.1 :: t.2))

theorem words_iff (A : Finset Y) (n : ℕ) (w : List Y) :
    w ∈ words A n ↔ w.length ≤ n ∧ ∀ y ∈ w, y ∈ A := by
  induction n generalizing w with
  | zero => simp [words]; aesop
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons y w => simp [words, ih]; tauto

theorem words_sum (A : Finset Y) (N : ℕ) (f : List Y → ℝ) :
    ∑ w ∈ words A (N+1), f w =
      f [] + ∑ y ∈ A, ∑ w ∈ words A N, f (y :: w) := by
  have hn : [] ∉ (A ×ˢ words A N).image (fun t => t.1 :: t.2) := by simp
  rw [words, sum_insert hn, sum_image, sum_product]
  rintro ⟨y,w⟩ _ ⟨z,v⟩ _ h
  simpa using h

variable (f : ℕ → Y → ℝ)
def weight : ℕ → List Y → ℝ
  | _, [] => 1
  | p, y::w => f p y * weight (p+1) w

variable {f}
omit [DecidableEq Y] in
theorem weight_pos (hf : ∀ p y, 0 ≤ f p y) (p : ℕ) (w : List Y) :
    0 ≤ weight f p w := by
  induction w generalizing p with
  | nil => simp [weight]
  | cons a w ih => exact mul_nonneg (hf p a) (ih _)

theorem free_list {A : Finset Y} (hf : ∀ p y, 0 ≤ f p y)
    (half : ∀ p, ∑ y ∈ A, f p y ≤ 1/2) (N p : ℕ) :
    ∑ w ∈ words A N, weight f p w ≤ 2 := by
  induction N generalizing p with
  | zero => simp [words, weight]
  | succ N ih =>
    rw [words_sum]
    simp only [weight, ← mul_sum, ← sum_mul]
    have h0 := sum_nonneg (s := A) fun y _ => hf p y
    linarith [mul_le_mul_of_nonneg_left (ih (p+1)) h0, half p]

/-- A list containing at least one child of maximal height. We use
a union bound over head and tail, allowing multiple maximal children. -/
theorem marked_list {A : Finset Y} (hf : ∀ p y, 0 ≤ f p y)
    (half : ∀ p, ∑ y ∈ A, f p y ≤ 1/2)
    (D : Y → Prop) [DecidablePred D] {U : ℝ} (hu : 0 ≤ U)
    (deep : ∀ p, ∑ y ∈ A, (if D y then f p y else 0) ≤ U)
    (N p : ℕ) :
    ∑ w ∈ words A N, (if ∃ y ∈ w, D y then weight f p w else 0) ≤ 4 * U := by
  induction N generalizing p with
  | zero => simp [words]; positivity
  | succ N ih =>
    rw [words_sum]
    let g (w : List Y) := if ∃ y ∈ w, D y then weight f (p+1) w else 0
    have hle (y : Y) (w : List Y) :
        (if ∃ z ∈ y :: w, D z then weight f p (y :: w) else 0) ≤
          (if D y then f p y else 0) * weight f (p+1) w + f p y * g w := by
      have hn := weight_pos hf (p+1) w
      have hx := hf p y
      by_cases h : D y
      · simp only [weight, g, List.mem_cons, exists_eq_or_imp, h, true_or, if_true]
        split <;> simp [mul_nonneg hx hn]
      · simp [weight, g, h, mul_ite]
    have hg : ∑ w ∈ words A N, g w ≤ 4*U := ih (p+1)
    have hs : ∑ y ∈ A, (if D y then f p y else 0) ≤ U := deep p
    have hz : 0 ≤ ∑ y ∈ A, (if D y then f p y else 0) :=
      sum_nonneg fun y _ => by split; exact hf _ _; exact le_rfl
    have hf0 := sum_nonneg (s := A) fun y _ => hf p y
    have he : (if ∃ y ∈ ([] : List Y), D y then weight f p [] else 0) = 0 := by simp
    rw [he, zero_add]
    apply (sum_le_sum (s := A) fun y _ =>
      sum_le_sum (s := words A N) fun w _ => hle y w).trans
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul]
    linarith [mul_le_mul_of_nonneg_left (free_list hf half N (p+1)) hz,
      mul_le_mul_of_nonneg_left hg hf0, mul_le_mul_of_nonneg_right (half p) hu]

variable {T : Type*} {k : ℕ}
abbrev Code (Y : Type*) (k : ℕ) := Bool × (Fin (k+1) → List Y)

theorem code_sum {s : Finset T} (encode : T → Code Y k)
    (hinj : ∀ t ∈ s, ∀ u ∈ s, encode t = encode u → t = u)
    (W : Fin (k+1) → Finset (List Y))
    (hmem : ∀ t ∈ s, ∀ i, (encode t).2 i ∈ W i)
    (w : Fin (k+1) → List Y → ℝ) (hn : ∀ i z, 0 ≤ w i z) :
    (∑ t ∈ s, ∏ i, w i ((encode t).2 i)) ≤
    2 * ∏ i, ∑ z ∈ W i, w i z := by
  classical
  let val (c : Code Y k) := ∏ i, w i (c.2 i)
  have hsub : s.image encode ⊆ (univ : Finset Bool) ×ˢ Fintype.piFinset W := by
    intro c hc
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hc
    exact mem_product.mpr ⟨mem_univ _, Fintype.mem_piFinset.mpr (hmem t ht)⟩
  calc
    _ = ∑ c ∈ s.image encode, val c := (sum_image hinj).symm
    _ ≤ ∑ c ∈ (univ : Finset Bool) ×ˢ Fintype.piFinset W, val c :=
      sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ => prod_nonneg fun i _ => hn i _)
    _ = _ := by
      rw [sum_product, Fintype.sum_bool, prod_univ_sum W w]
      unfold val
      simp only [two_mul]

theorem one_interval {s : Finset T} (encode : T → Code Y k)
    (hinj : ∀ t ∈ s, ∀ u ∈ s, encode t = encode u → t = u)
    (A : Fin (k+1) → Finset Y) (N : ℕ)
    (hmem : ∀ t ∈ s, ∀ i, (encode t).2 i ∈ words (A i) N)
    (F : Fin (k+1) → ℕ → Y → ℝ) (hf : ∀ i p y, 0 ≤ F i p y)
    (half : ∀ i p, ∑ y ∈ A i, F i p y ≤ 1/2)
    (D : Y → Prop) [DecidablePred D] (U : Fin (k+1) → ℝ)
    (hu : ∀ i, 0 ≤ U i)
    (deep : ∀ i p, ∑ y ∈ A i, (if D y then F i p y else 0) ≤ U i)
    (witness : ∀ t ∈ s, ∃ i, ∃ y ∈ (encode t).2 i, D y)
    {q : ℝ} (hq : 0 ≤ q) (v : T → ℝ) (hv : ∀ t, 0 ≤ v t)
    (bound : ∀ t ∈ s, v t ≤ (q/8)^(k+1) *
      ∏ i, weight (F i) 0 ((encode t).2 i)) :
    ∑ t ∈ s, v t ≤ q^(k+1) * ∑ i, U i := by
  classical
  let family (i : Fin (k+1)) := s.filter fun t => ∃ y ∈ (encode t).2 i, D y
  have cov : ∀ t ∈ s, ∃ i ∈ univ, t ∈ family i := by
    intro t ht
    obtain ⟨i,hi⟩ := witness t ht
    exact ⟨i, mem_univ _, mem_filter.mpr ⟨ht,hi⟩⟩
  apply (AKSChecks.Paired.union_bound s v hv univ family cov).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  let W (j : Fin (k+1)) := words (A j) N
  let w (j : Fin (k+1)) (z : List Y) :=
    if j = i then (if ∃ y ∈ z, D y then weight (F j) 0 z else 0) else weight (F j) 0 z
  have wn (j : Fin (k+1)) (z : List Y) : 0 ≤ w j z := by
    unfold w
    split_ifs <;> first | exact weight_pos (hf j) 0 z | exact le_rfl
  have hcode : ∑ t ∈ family i, ∏ j, w j ((encode t).2 j) ≤ 2 * ∏ j, ∑ z ∈ W j, w j z :=
    code_sum encode (fun t ht u hu => hinj t (mem_filter.mp ht).1 u (mem_filter.mp hu).1)
      W (fun t ht => hmem t (mem_filter.mp ht).1) w wn
  have hprod : (∏ j, ∑ z ∈ W j, w j z) ≤ (4 * U i) * 2^k := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    have hfree : (∏ j ∈ univ.erase i, ∑ z ∈ W j, w j z) ≤ (2:ℝ)^k := by
      calc
        _ ≤ ∏ _j ∈ univ.erase i, (2:ℝ) := by
          apply prod_le_prod (fun j _ => sum_nonneg fun z _ => wn j z)
          intro j hj
          have hne := (mem_erase.mp hj).1
          simpa only [W, w, if_neg hne] using free_list (hf j) (half j) N 0
        _ = _ := by simp [prod_const, card_erase_of_mem]
    have hmark : ∑ z ∈ W i, w i z ≤ 4 * U i := by
      simpa only [W, w, if_pos rfl] using marked_list (hf i) (half i) D (hu i) (deep i) N 0
    exact mul_le_mul hmark hfree (prod_nonneg fun j _ => sum_nonneg fun z _ => wn j z)
      (mul_nonneg (by norm_num) (hu _))
  calc
    _ ≤ (q/8)^(k+1) * ∑ t ∈ family i, ∏ j, w j ((encode t).2 j) := by
      rw [mul_sum]
      apply sum_le_sum
      intro t ht
      obtain ⟨ht',hw⟩ := mem_filter.mp ht
      apply (bound t ht').trans
      apply le_of_eq
      congr 1
      apply prod_congr rfl
      intro j _
      by_cases hji : j = i
      · subst j; simp [w,hw]
      · simp [w,hji]
    _ ≤ (q/8)^(k+1) * (2 * ((4 * U i) * 2^k)) := by
      exact mul_le_mul_of_nonneg_left
        (hcode.trans (mul_le_mul_of_nonneg_left hprod (by norm_num))) (by positivity)
    _ ≤ _ := by
      have hpow : (2:ℝ)^k ≤ 8^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num : (0:ℝ)≤4) (hu i)))
        (by norm_num : (0:ℝ)≤2)) (by positivity : 0 ≤ (q/8)^(k+1))).trans
      rw [div_pow, pow_succ (8:ℝ) k]
      exact le_of_eq (by field_simp; ring)

end Words

namespace Data
open Words
variable {T X : Type*} [Fintype X] (d : Data X T)

abbrev Child (T : Type*) := Σ _ : ℕ, T

def choices (i : ℤ) (r : ℕ) := (range (r+1)).sigma (fun u => d.types i u)

def entry (i : ℤ) (x : X) (p : ℕ) (y : Child T) :=
  (d.R i y.1 p x)^2 / ((p:ℝ)+1)^2 *
  ‖sent d.W (tau d.δ (d.u i) y.1) (d.g i y.1) y.2 x‖^2

theorem entry_pos (i : ℤ) (x : X) (p : ℕ) (y : Child T) : 0 ≤ d.entry i x p y :=
  mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

theorem one_height (i : ℤ) (x : X) (p r : ℕ) :
    (∑ t ∈ d.types i r, d.entry i x p ⟨r,t⟩) ≤ d.U i r x := by
  have h := (radius_bounds (by positivity : 0 < (2:ℝ)^(r+2))
    (show 0 ≤ d.C i r x from energy_nonneg _ _ _) (by simp : 1 ≤ (p:ℝ)+1)).2.2
  simp only [entry]
  rw [← mul_sum, div_mul_eq_mul_div]
  exact h

theorem all_heights (i : ℤ) (x : X) (r p : ℕ) :
    ∑ y ∈ d.choices i r, d.entry i x p y ≤ 1/2 := by
  unfold choices
  rw [sum_sigma]
  calc
    _ ≤ ∑ u ∈ range (r+1), (1/2:ℝ)^(u+1) * (1/2) := by
      apply sum_le_sum
      intro u _
      apply (d.one_height i x p u).trans
      apply (min_le_right _ _).trans
      exact le_of_eq (by rw [← pow_succ, div_pow, one_pow])
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (by norm_num) (half_sum _)

theorem highest (i : ℤ) (x : X) (r p : ℕ) :
    ∑ y ∈ d.choices i r, (if y.1 = r then d.entry i x p y else 0) ≤ d.U i r x := by
  unfold choices
  rw [sum_sigma]
  rw [sum_eq_single_of_mem r (mem_range.mpr (Nat.lt_succ_self r))]
  · simpa only [if_true] using d.one_height i x p r
  · intro a _ ha
    simp [ha]

/-- Local coding conditions on the distinct types. For fixed j and r,
bucket k a contains the types with interval length k+1 and left offset a.
No hypothesis here bounds a sum over types. -/
structure Encoding where
  maxList : ℕ
  bucket : ℤ → ℕ → ℕ → ℕ → Finset T
  code : ℤ → ℕ → (k : ℕ) → ℕ → T → Code (Child T) k
  cover : ∀ j r, ∀ t ∈ d.types j r, ∃ k < d.K, ∃ a < k+1, t ∈ bucket j r k a
  inj : ∀ j r k a, ∀ t ∈ bucket j r k a, ∀ u ∈ bucket j r k a,
    code j r k a t = code j r k a u → t = u
  nil : ∀ j k a, ∀ t ∈ bucket j 0 k a, ∀ i, (code j 0 k a t).2 i = []
  valid : ∀ j r k a, ∀ t ∈ bucket j (r+1) k a, ∀ i,
    ((code j (r+1) k a t).2 i).length ≤ maxList ∧
    ∀ y ∈ (code j (r+1) k a t).2 i, y.1 ≤ r ∧ y.2 ∈ d.types (layer j a i) y.1
  maximal : ∀ j r k a, ∀ t ∈ bucket j (r+1) k a,
    ∃ i, ∃ y ∈ (code j (r+1) k a t).2 i, y.1 = r
  localWeight : ∀ j r k a, ∀ t ∈ bucket j r k a, ∀ x,
    ‖d.g j r t x‖^2 ≤ (d.q/8)^(k+1) *
      ∏ i : Fin (k+1), weight (d.entry (layer j a i) x) 0 ((code j r k a t).2 i)

variable {d} (e : d.Encoding)
include e

theorem sum_buckets (j : ℤ) (r : ℕ) (x : X) :
    d.B j r x ≤ ∑ k ∈ range d.K, ∑ a ∈ range (k+1),
      ∑ t ∈ e.bucket j r k a, ‖d.g j r t x‖ ^ 2 := by
  classical
  let b (k : ℕ) := (range (k+1)).biUnion (e.bucket j r k)
  have hcov : ∀ t ∈ d.types j r, ∃ k ∈ range d.K, t ∈ b k := by
    intro t ht
    obtain ⟨k,hk,a,ha,hm⟩ := e.cover j r t ht
    exact ⟨k,mem_range.mpr hk,mem_biUnion.mpr ⟨a,mem_range.mpr ha,hm⟩⟩
  apply (Paired.union_bound (d.types j r) (fun t => ‖d.g j r t x‖^2)
    (fun _ => sq_nonneg _) _ _ hcov).trans
  exact sum_le_sum fun k _ => Paired.union_bound (b k) (fun t => ‖d.g j r t x‖^2)
    (fun _ => sq_nonneg _) _ _ (fun _ ht => mem_biUnion.mp ht)

theorem derive_H4 (hq : 0 ≤ d.q) (j : ℤ) (r : ℕ) (x : X) :
    d.B j (r+1) x ≤ major d.K d.q (fun i => d.U i r x) j := by
  classical
  apply (sum_buckets e j (r+1) x).trans
  apply sum_le_sum
  intro k _
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  rw [sum_range]
  apply one_interval (e.code j (r+1) k a) (e.inj j (r+1) k a)
    (fun i => d.choices (layer j a i) r) e.maxList _
    (fun i => d.entry (layer j a i) x) (fun i => d.entry_pos _ x)
    (fun i => d.all_heights _ x r) (fun y => y.1 = r)
    (fun i => d.U (layer j a i) r x) _ (fun i => d.highest _ x r)
    (e.maximal j r k a) hq _ (fun _ => sq_nonneg _) (fun t ht => e.localWeight j _ k a t ht x)
  · intro t ht i
    obtain ⟨hlen,hel⟩ := e.valid j r k a t ht i
    apply (words_iff _ _ _).mpr
    refine ⟨hlen, fun y hy => mem_sigma.mpr ⟨mem_range.mpr ?_,(hel y hy).2⟩⟩
    exact Nat.lt_succ_of_le (hel y hy).1
  · intro i
    have h0 : 0 ≤ d.C (layer j a i) r x := energy_nonneg _ _ _
    unfold U
    positivity

theorem derive_leaf (hq : 0 ≤ d.q) (hs : d.q ≤ 1/2048) (j : ℤ) (x : X) :
    d.B j 0 x ≤ 1/100 := by
  classical
  apply (sum_buckets e j 0 x).trans
  apply le_trans _ (small_kernel d.K hq hs)
  apply sum_le_sum
  intro k _
  have hlen (a : ℕ) : ∑ t ∈ e.bucket j 0 k a, ‖d.g j 0 t x‖^2 ≤ (2*d.q)^(k+1) := by
    have hinj : ∀ t ∈ e.bucket j 0 k a, ∀ u ∈ e.bucket j 0 k a,
        (e.code j 0 k a t).1 = (e.code j 0 k a u).1 → t = u := by
      intro t ht u hu he
      apply e.inj j 0 k a t ht u hu
      apply Prod.ext he
      funext i
      rw [e.nil j k a t ht i, e.nil j k a u hu i]
    have hc : (e.bucket j 0 k a).card ≤ 2 := by
      let enc (t : T) := (e.code j 0 k a t).1
      have him := card_le_univ ((e.bucket j 0 k a).image enc)
      rw [card_image_of_injOn (show Set.InjOn enc ↑(e.bucket j 0 k a) from
        fun _ ht _ hu => hinj _ ht _ hu)] at him
      simpa using him
    calc
      _ ≤ ∑ _t ∈ e.bucket j 0 k a, (d.q/8)^(k+1) := by
        apply sum_le_sum
        intro t ht
        simpa only [e.nil j k a t ht, weight, prod_const_one, mul_one] using
          e.localWeight j 0 k a t ht x
      _ ≤ 2 * (d.q)^(k+1) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul (by exact_mod_cast hc)
          (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by norm_num)
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
  apply (sum_le_sum (s := range (k+1)) fun a _ => hlen a).trans
  rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)

/-- Simultaneous version of the message lemma. The hypotheses are on
individual types, the scaled mass profile, and the matrix. In particular
neither H4 nor a bound on the sum over leaves is assumed. -/
theorem message_bounds (hd : 0 < d.δ) (h1 : d.δ ≤ 1)
    (hq : 0 ≤ d.q) (hs : d.q ≤ 1/2048) (hu : ∀ j, 0 ≤ d.u j)
    (shift : ∀ (j : ℤ) (k a i : ℕ), a < k+1 → i < k+1 →
      d.u (layer j a i) ≤ 2^(k+1) * d.u j)
    (row : ∀ x, ∑ y, ‖d.W x y‖ ≤ 2)
    (spec : ∀ f, ∑ x, ‖act d.W f x‖ ^ 2 ≤ d.δ ^ 2 * ∑ x, ‖f x‖ ^ 2) :
    (∀ j r x, d.B j r x ≤ (1/2:ℝ)^r / 100) ∧
    (∀ j r, ∑ x, d.C j r x ≤ d.n * (1/4:ℝ)^(r+1) * w d.δ (d.u j) (r+1)) ∧
    (∀ (J : Finset ℤ) (H P : ℕ) (m : ℝ), ∑ j ∈ J, d.n * d.u j ≤ 6*m →
      (∏ j ∈ J, ∏ r ∈ range H, ∏ k ∈ range P, ∏ x, d.fee j r k x) ≤ Real.exp (48*m)) := by
  have h : d.Assumptions :=
    ⟨hd,h1,hq,hs,hu,shift,row,spec,derive_leaf e hq hs,derive_H4 e hq⟩
  exact ⟨pointwise h, total h, fun J H P _ => total_factor h J H P⟩
end Data
end AKSChecks.Messages
end
