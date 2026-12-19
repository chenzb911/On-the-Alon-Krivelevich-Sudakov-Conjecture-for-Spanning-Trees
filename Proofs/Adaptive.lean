import Evaluation
import Coefficient

/- Sections 2 and 4. Evaluate the complex messages by recursion on height
before choosing the radii. Prove their independence of the current and
later variables, and apply the finite coefficient inequality. -/
open Finset
noncomputable section
namespace AKSChecks.Messages.Data.TreeTypes
variable {X T : Type*} [Fintype X] {d : Data X T} (t : d.TreeTypes)

abbrev Var (X : Type*) := (ℤ × X) ⊕ (ℤ × ℕ × ℕ × X)
abbrev Val (X : Type*) := Var X → ℂ

def rank : Var X → ℕ
  | .inl _ => 0
  | .inr (_,r,_,_) => r+1

def zfun (v : Val X) (i : ℤ) (x : X) := v (.inl (i,x))
def xfun (v : Val X) (i : ℤ) (r p : ℕ) (x : X) := v (.inr (i,r,p,x))

def base (v : Val X) (u : T) (x : X) :=
  (∏ i ∈ doubled (t.lo u) (t.width u) (t.mark u), zfun v i x) /
    ((1024:ℂ)^(t.width u + 1))

def gen (v : Val X) (r : ℕ) (u : T) (x : X) : ℂ :=
  t.base v u x * ∏ i : Fin (t.width u + 1),
    evalList (fun p y =>
      if _h : y.1 < r then
        xfun v (t.lo u+i) y.1 p x *
          (act d.W (gen v y.1 y.2) x /
            (tau d.δ (d.u (t.lo u+i)) y.1 : ℂ)) / (((p:ℝ)+1:ℝ) : ℂ)
      else 0) 0 (t.children u i)
termination_by r

def filled (v : Val X) : Data X T := {d with
  q := 512/(1024:ℝ)^2
  g := fun _ r => t.gen v r }

def typed (v : Val X) : (t.filled v).TreeTypes where
  width := t.width
  lo := t.lo
  mark := t.mark
  children := t.children
  P := t.P
  short := t.short
  incoming := t.incoming
  unique := t.unique
  below := t.below
  height := t.height

theorem evalList_ext (f g : ℕ → Child T → ℂ) (p : ℕ) (w : List (Child T))
    (h : ∀ k, k < p+w.length → ∀ y ∈ w, f k y = g k y) : evalList f p w = evalList g p w := by
  induction w generalizing p with
  | nil => rfl
  | cons y w ih =>
    rw [evalList,evalList,h p (by simp) y (by simp),ih (p+1)]
    intro k hk a ha
    exact h k (by simp only [List.length_cons]; omega) a (by simp [ha])

theorem gen_past (v w : Val X) (r : ℕ)
    (h : ∀ a, rank a < r+1 → v a = w a) : t.gen v r = t.gen w r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    funext u x
    rw [gen,gen]
    congr 1
    · unfold base zfun
      congr 1
      exact prod_congr rfl fun i _ => h (.inl (i,x)) (by simp [rank])
    · apply prod_congr rfl
      intro i _
      apply evalList_ext
      intro k _ y _
      split
      next hy =>
        have he := ih y.1 hy (fun a ha => h a (by omega))
        rw [he,xfun,xfun,h (.inr (_,y.1,k,x)) (by simp [rank,hy])]
      next => rfl

def chooseR (v : Val X) : Var X → ℝ
  | .inl _ => 2
  | .inr (i,r,p,x) => (t.filled v).R i r p x

theorem radius_past (a : Var X) (v w : Val X)
    (h : ∀ b, rank b < rank a → v b = w b) : t.chooseR v a = t.chooseR w a := by
  rcases a with a | ⟨i,r,p,x⟩
  · rfl
  have he := t.gen_past v w r h
  simp only [chooseR,R,C,filled,he]

theorem radius_pos (a : Var X) (v : Val X) : 0 < t.chooseR v a := by
  rcases a with a | ⟨i,r,p,x⟩
  · exact (by norm_num : (0:ℝ) < 2)
  exact (radius_bounds (by positivity : (0:ℝ) < 2^(r+2))
    (show 0 ≤ (t.filled v).C i r x from energy_nonneg _ _ _)
    (by simp : 1 ≤ (p:ℝ)+1)).1

variable [DecidableEq X]
def box (Z J : Finset ℤ) (H P : ℕ) : Finset (Var X) :=
  ((Z ×ˢ (univ : Finset X)).image Sum.inl) ∪
    ((J ×ˢ range H ×ˢ range P ×ˢ (univ : Finset X)).image Sum.inr)

theorem fee_product (v : Val X) (Z J : Finset ℤ) (H P : ℕ) :
    (∏ a ∈ box Z J H P, (1/t.chooseR v a + t.chooseR v a/4)) =
      ∏ j ∈ J, ∏ r ∈ range H, ∏ p ∈ range P, ∏ x, (t.filled v).fee j r p x := by
  have h : Disjoint ((Z ×ˢ (univ : Finset X)).image (Sum.inl : ℤ × X → Var X))
      ((J ×ˢ range H ×ˢ range P ×ˢ (univ : Finset X)).image Sum.inr) := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨z,_,rfl⟩ := mem_image.mp ha
    simp at hb
  rw [box,prod_union h,prod_image Sum.inl_injective.injOn,prod_image Sum.inr_injective.injOn]
  simp only [prod_product,chooseR,fee,one_div]
  norm_num

structure Covers (Z J : Finset ℤ) (H : ℕ) : Prop where
  root : ∀ j r, ∀ u ∈ d.types j r, doubled (t.lo u) (t.width u) (t.mark u) ⊆ Z
  levels : ∀ j r, (d.types j r).Nonempty → j ∈ J ∧ r < H

def evaluate (Z J : Finset ℤ) (H : ℕ) (support : t.Covers Z J H)
    (v : Val X) (valid : ∀ a ∈ box Z J H t.P, ‖v a‖ = t.chooseR v a) :
    (t.typed v).Evaluation where
  L := 1024
  large := le_rfl
  scale := rfl
  Z := fun i x => if i ∈ Z then zfun v i x else 2
  ξ := fun i r p x => if i ∈ J ∧ r < H ∧ p < t.P then xfun v i r p x
    else ((t.filled v).R i r p x : ℂ)
  hz := by
    intro i x
    split
    next hi => exact valid (.inl (i,x)) (by simp [box,hi])
    next => norm_num
  hξ := by
    intro i r p x
    split
    next h => exact valid (.inr (i,r,p,x)) (by simp [box,h])
    next => exact Complex.norm_of_nonneg (t.radius_pos (.inr (i,r,p,x)) v).le
  recursion := by
    intro j r u hu x
    change t.gen v r u x = _
    rw [gen]
    congr 1
    · unfold base
      change _ = (∏ i ∈ doubled (t.lo u) (t.width u) (t.mark u),
        if i ∈ Z then zfun v i x else 2) / ((1024:ℂ)^(t.width u + 1))
      congr 1
      exact prod_congr rfl fun i hi => (if_pos (support.root j r u hu hi)).symm
    · apply prod_congr rfl
      intro i _
      apply evalList_ext
      intro k hk y hy
      obtain ⟨hp,hm⟩ := t.below j r u hu i (by omega)
      obtain ⟨hlo,hm'⟩ := hm y hy
      obtain ⟨hj,hh⟩ := support.levels _ _ ⟨_,hm'⟩
      have hk' : k < t.P := by omega
      rw [dif_pos hlo,child,if_pos ⟨hj,hh,hk'⟩]
      rfl

/-- This is the second estimate before restoring the normalization
of the monomials. The equality 'expansion' is a polynomial identity
for all assignments, with no norm bound on its coefficients. -/
theorem adaptive_root {A : Type*} (F : Finset A) (e : Var X → A → ℕ) (c : A → ℂ)
    (Z J : Finset ℤ) (H : ℕ) (support : t.Covers Z J H)
    (S : Finset ℤ) (count : ℤ → ℝ) (m : ℝ)
    (hn : 0 < d.n) (hm : ∀ i ∈ S, 0 ≤ count i)
    (hsize : ∑ i ∈ S, count i ≤ 2*m)
    (hu : ∀ j, d.u j = Profile.smooth S count j / d.n)
    (hd : 0 < d.δ) (h1 : d.δ ≤ 1)
    (row : ∀ x, ∑ y, ‖d.W x y‖ ≤ 2)
    (spec : ∀ f, ∑ x, ‖act d.W f x‖ ^ 2 ≤ d.δ ^ 2 * ∑ x, ‖f x‖ ^ 2)
    (j : ℤ) (r : ℕ) (root : T) (mem : root ∈ d.types j r)
    (expansion : ∀ v : Val X, (∑ a ∈ F, c a * ∏ i ∈ box Z J H t.P, v i ^ e i a) =
      ∑ x, t.gen v r root x) :
    ‖Coefficient.sieve F (box Z J H t.P) e c‖ ≤ Real.exp (48*m) * d.n := by
  obtain ⟨v,_,hv,hb⟩ := Coefficient.adaptive F e rank (fun i w => t.chooseR w i)
    t.radius_pos t.radius_past (box Z J H t.P) c 0
  rw [fee_product,expansion v] at hb
  obtain ⟨hp,_,hc⟩ := evaluated_messages (t.evaluate Z J H support v hv) S count m hn hm
    hsize hu hd h1 row spec
  apply hb.trans
  apply (mul_le_mul_of_nonneg_right (hc J H t.P) (norm_nonneg _)).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : X, (1:ℝ) := by
      apply sum_le_sum
      intro x _
      have hu' : ‖t.gen v r root x‖^2 ≤ (t.filled v).B j r x :=
        single_le_sum (f := fun w => ‖t.gen v r w x‖^2) (fun _ _ => sq_nonneg _) mem
      have hpow : (1/2:ℝ)^r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [hu'.trans (hp j r x)]
    _ = d.n := by simp [Data.n]

end AKSChecks.Messages.Data.TreeTypes
end
