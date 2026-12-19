import Exposure

/- A finite product space for the conditional matching calculation in
Section 3. The coordinates exposed by the current history need not be
the coordinates exposed by another possible history. -/
open Finset
noncomputable section
namespace AKSChecks.Paired.Seeds
variable {I B X : Type*} [DecidableEq I] [Fintype I] [Fintype B]
variable (p : I → B → ℝ)

def wt (w : I → B) := ∏ i, p i (w i)

omit [Fintype I] [Fintype B] [DecidableEq I] in
def Reads {A : Type*} (s : Finset I) (f : (I → B) → A) :=
  ∀ u v, (∀ i ∈ s, u i = v i) → f u = f v

def splice (s : Finset I) (u v : I → B) := fun i => if i ∈ s then u i else v i
def flip (s : Finset I) (a : (I → B) × (I → B)) := (splice s a.1 a.2,splice s a.2 a.1)

omit [Fintype B] [Fintype I] in
theorem invol (s : Finset I) : Function.Involutive (flip (B := B) s) := by
  rintro ⟨u,v⟩
  apply Prod.ext <;> funext i <;> by_cases h : i ∈ s <;> simp [flip,splice,h]

omit [Fintype B] in
theorem preserve (s : Finset I) (u v : I → B) :
    wt p (splice s u v) * wt p (splice s v u) = wt p u * wt p v := by
  rw [wt,wt,wt,wt,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [splice,hi,mul_comm]

theorem total (hp : ∀ i, ∑ b, p i b = 1) : ∑ w, wt p w = 1 := by
  unfold wt
  rw [← Fintype.prod_sum p]
  simp [hp]

theorem independent (hp : ∀ i, ∑ b, p i b = 1) (s t : Finset I) (h : Disjoint s t)
    (F G : (I → B) → ℝ) (hf : Reads s F) (hg : Reads t G) :
    (∑ w, wt p w * F w * G w) = (∑ w, wt p w * F w) * ∑ w, wt p w * G w := by
  let e := (invol (B := B) s).toPerm
  let f := fun a : (I → B) × (I → B) => wt p a.1 * F a.1 * G a.1 * wt p a.2
  have hm (u v : I → B) : f (e (u,v)) = (wt p u * F u) * (wt p v * G v) := by
    have he := hf (splice s u v) u (fun i hi => if_pos hi)
    have he' := hg (splice s u v) v (fun i hi => if_neg (disjoint_left.mp h.symm hi))
    change wt p (splice s u v) * F (splice s u v) * G (splice s u v) * wt p (splice s v u) = _
    rw [he,he']
    calc
      _ = wt p (splice s u v) * wt p (splice s v u) * (F u * G v) := by ring
      _ = _ := by rw [preserve]; ring
  have hsum := (Equiv.sum_comp e f).symm
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hsum
  simp only [hm] at hsum
  unfold f at hsum
  simpa only [← mul_sum,← sum_mul,total p hp,mul_one] using hsum

variable [Fintype X] [DecidableEq X]
def law (f : (I → B) → X) (x : X) := ∑ w, wt p w * if f w = x then 1 else 0

theorem collision_mass (hp : ∀ i, ∑ b, p i b = 1) (s t : Finset I) (h : Disjoint s t)
    (f g : (I → B) → X) (hf : Reads s f) (hg : Reads t g) :
    (∑ w, wt p w * if f w = g w then 1 else 0) = ∑ x, law p f x * law p g x := by
  have he (x : X) := independent p hp s t h (fun w => if f w = x then 1 else 0)
    (fun w => if g w = x then 1 else 0)
    (fun u v hh => by simp only [hf u v hh]) (fun u v hh => by simp only [hg u v hh])
  unfold law
  simp_rw [← he]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_eq_single_of_mem (g w) (mem_univ _)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]

theorem match_mass (hp : ∀ i, ∑ b, p i b = 1) (r s t : Finset I) (h : Disjoint s t)
    (hr : Disjoint r (s ∪ t)) (hist : Finset (I → B)) [DecidableEq B]
    (hread : Reads r (fun w => w ∈ hist))
    (f g : (I → B) → X) (hf : Reads s f) (hg : Reads t g) :
    ∑ w ∈ hist.filter (fun w => f w = g w), wt p w =
      (∑ x, law p f x * law p g x) * ∑ w ∈ hist, wt p w := by
  have he := independent p hp r (s ∪ t) hr (fun w => if w ∈ hist then 1 else 0)
    (fun w => if f w = g w then 1 else 0)
    (fun u v hh => by simp only [hread u v hh])
    (fun u v hh => by
      simp only [hf u v (fun i hi => hh i (mem_union_left _ hi)),
          hg u v (fun i hi => hh i (mem_union_right _ hi))])
  rw [collision_mass p hp s t h f g hf hg,mul_comm] at he
  simpa only [mul_ite_zero,mul_one,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,filter_inter,univ_inter]
    using he

theorem law_step (hp : ∀ i, ∑ b, p i b = 1) (s t : Finset I) (h : Disjoint s t)
    (f : (I → B) → X) (g : X → (I → B) → X) (hf : Reads s f) (hg : ∀ x, Reads t (g x))
    (K : X → X → ℝ) (hk : ∀ x, law p f x ≠ 0 → ∀ y, law p (g x) y = K y x) :
    law p (fun w => g (f w) w) = op K (law p f) := by
  funext y
  have hh (x : X) := independent p hp s t h (fun w => if f w = x then 1 else 0)
    (fun w => if g x w = y then 1 else 0)
    (fun u v hm => by simp only [hf u v hm]) (fun u v hm => by simp only [hg x u v hm])
  have he (x : X) : K y x * law p f x =
      ∑ w, wt p w * (if f w = x then 1 else 0) * if g x w = y then 1 else 0 := by
    rw [hh x]
    change K y x * law p f x = law p f x * law p (g x) y
    by_cases hx : law p f x = 0
    · rw [hx,mul_zero,zero_mul]
    rw [hk x hx y,mul_comm]
  rw [op]
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_eq_single_of_mem (f w) (mem_univ _)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]

/-- A segment may start with a point mass or any other starting law.
A path of length zero reads no further coordinate. -/
inductive Path (K : X → X → ℝ) (ν : X → ℝ) :
    ℕ → Finset I → ((I → B) → X) → Prop
  | zero {s f} : Reads s f → law p f = ν → Path K ν 0 s f
  | step {k s t f} (g : X → (I → B) → X) :
      Path K ν k s f → Disjoint s t → (∀ x, Reads t (g x)) →
      (∀ x, law p f x ≠ 0 → ∀ y, law p (g x) y = K y x) → Path K ν (k+1) (s ∪ t) (fun w => g (f w) w)

theorem path_law (hp : ∀ i, ∑ b, p i b = 1) {K : X → X → ℝ} {ν : X → ℝ}
    {k : ℕ} {s : Finset I} {f : (I → B) → X} (h : Path p K ν k s f) :
    Reads s f ∧ law p f = iter K ν k := by
  induction h with
  | zero hs hl => exact ⟨hs,hl⟩
  | @step k s t f g h hst hg hk ih =>
    refine ⟨?_,?_⟩
    · intro u v hv
      change g (f u) u = g (f v) v
      rw [ih.1 u v (fun i hi => hv i (mem_union_left _ hi))]
      exact hg _ u v (fun i hi => hv i (mem_union_right _ hi))
    · rw [law_step p hp s t hst f g ih.1 hg K hk,ih.2,iter]

/-- Derive the one-step cylinder inequality used in Process.Valid.
Only the successors of a single move must be disjoint. The sets of
successful histories arising from different partners may overlap. -/
theorem extension_bound [DecidableEq B] {H A : Type*}
    (hp : ∀ i, ∑ b, p i b = 1) (hp0 : ∀ i b, 0 ≤ p i b)
    (r s t : Finset I) (h : Disjoint s t) (hr : Disjoint r (s ∪ t))
    (P : Process (I → B) H A) (hist : H) (a : A) (hw : P.wt = wt p)
    (hread : Reads r (fun w => w ∈ P.cyl hist))
    {K : X → X → ℝ} {μ ν : X → ℝ} {k j : ℕ}
    {f g : (I → B) → X} (hf : Path p K μ k s f) (hg : Path p K ν j t g)
    (hq : P.q hist a = ∑ x, iter K μ k x * iter K ν j x)
    (hs : ∀ u ∈ P.next hist a, ∀ w ∈ P.cyl u, w ∈ P.cyl hist ∧ f w = g w)
    (disj : (↑(P.next hist a) : Set H).PairwiseDisjoint P.cyl) :
    ∑ u ∈ P.next hist a, P.prob (P.cyl u) ≤ P.q hist a * P.prob (P.cyl hist) := by
  obtain ⟨hsf,hlf⟩ := path_law p hp hf
  obtain ⟨hsg,hlg⟩ := path_law p hp hg
  have he := match_mass p hp r s t h hr (P.cyl hist) hread f g hsf hsg
  rw [hlf,hlg,← hq] at he
  simp only [Process.prob,hw]
  rw [←sum_biUnion disj,←he]
  apply sum_le_sum_of_subset_of_nonneg
  · intro w hw'
    obtain ⟨u,hu,hwu⟩ := mem_biUnion.mp hw'
    exact mem_filter.mpr (hs u hu w hwu)
  · exact fun w _ _ => prod_nonneg fun i _ => hp0 i (w i)

end AKSChecks.Paired.Seeds
end
