import Adaptive

/- Section 4. Sum out one leaf variable at a time on a finite rooted
tree. A dummy value at inactive vertices keeps the domain of summation
constant throughout the induction. -/
open Finset
noncomputable section
namespace AKSChecks.Eliminate
variable {V X : Type*} [DecidableEq V] [Fintype V] [Fintype X] [DecidableEq X]

def swapAt (v : V) (a : (V → X) × X) := (Function.update a.1 v a.2, a.1 v)

omit [Fintype V] [Fintype X] [DecidableEq X] in
theorem swap_twice (v : V) : Function.Involutive (swapAt v (X := X)) := by
  rintro ⟨f,x⟩
  simp [swapAt]

omit [DecidableEq X] in
theorem sum_slices (v : V) (F : (V → X) → ℂ) :
    (∑ f, ∑ x, F (Function.update f v x)) = (Fintype.card X:ℂ) * ∑ f, F f := by
  let e := (swap_twice (X := X) v).toPerm
  have h := Equiv.sum_comp e (fun a => F a.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  change (∑ f, ∑ x, F (Function.update f v x)) = _ at h
  rw [h]
  simp [nsmul_eq_mul,mul_sum]

omit [DecidableEq X] in
theorem replace (x₀ : X) (v : V) (F G : (V → X) → ℂ)
    (h : ∀ f, ∑ x, F (Function.update f v x) = ∑ x, G (Function.update f v x)) :
    ∑ f, F f = ∑ f, G f := by
  have hh := sum_congr (s₁ := univ) rfl (fun f _ => h f)
  rw [sum_slices,sum_slices] at hh
  have hc : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x₀⟩
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hc.ne') hh

structure Tree (V : Type*) where
  root : V
  parent : V → V
  depth : V → ℕ
  up : ∀ u, u ≠ root → depth (parent u) < depth u

namespace Tree
variable (t : Tree V)

def kids (v : V) := univ.filter fun u => u ≠ t.root ∧ t.parent u = v
def closed (s : Finset V) : Prop := ∀ u ∈ s, u ≠ t.root → t.parent u ∈ s
def atParent (x₀ : X) (f : V → X) (v : V) := if v = t.root then x₀ else f (t.parent v)

omit [Fintype V] [Fintype X] [DecidableEq X] in
theorem stable (x₀ x : X) (f : V → X) (u v : V) (h : u ≠ t.root → t.parent u ≠ v) :
    t.atParent x₀ (Function.update f v x) u = t.atParent x₀ f u := by
  unfold atParent
  split
  · rfl
  next hn => rw [Function.update_of_ne (h hn)]

def ready (s : Finset V) (u : V) : Prop := u = t.root ∨ t.parent u ∈ s
instance (s : Finset V) (u : V) : Decidable (t.ready s u) := by
  unfold ready
  infer_instance

structure Weights (V X : Type*) where
  z : X
  site : V → X → ℂ
  edge : V → X → X → ℂ
  msg : V → X → ℂ

variable (w : Weights V X)

def recurrence : Prop :=
  ∀ u y, w.msg u y = ∑ x, w.site u x * w.edge u y x * ∏ k ∈ t.kids u, w.msg k x

def factor (s : Finset V) (f : V → X) (u : V) : ℂ :=
  (if u ∈ s then w.site u (f u) else if f u = w.z then 1 else 0) *
    if t.ready s u then
      if u ∈ s then w.edge u (t.atParent w.z f u) (f u) else w.msg u (t.atParent w.z f u)
    else 1

def term (s : Finset V) (f : V → X) := ∏ u, t.factor w s f u

theorem kid_deeper (u v : V) (h : u ∈ t.kids v) : t.depth v < t.depth u := by
  obtain ⟨_,hu,he⟩ := mem_filter.mp h
  rw [← he]
  exact t.up u hu

omit [Fintype V] [Fintype X] in
theorem before (s : Finset V) (v : V) (hv : v ∈ s) (hc : t.closed s)
    (f : V → X) (x : X) :
    t.factor w s (Function.update f v x) v = w.site v x * w.edge v (t.atParent w.z f v) x := by
  have hr : t.ready s v := or_iff_not_imp_left.mpr (hc v hv)
  have he : v ≠ t.root → t.parent v ≠ v := fun h he =>
    (Nat.ne_of_lt (t.up v h)) (congrArg t.depth he)
  rw [factor,if_pos hv,if_pos hr,if_pos hv,Function.update_self,t.stable _ _ _ _ _ he]

omit [Fintype V] [Fintype X] in
theorem after_erase (s : Finset V) (v : V) (hv : v ∈ s) (hc : t.closed s)
    (f : V → X) (x : X) :
    t.factor w (s.erase v) (Function.update f v x) v =
      (if x = w.z then 1 else 0) * w.msg v (t.atParent w.z f v) := by
  have he : v ≠ t.root → t.parent v ≠ v := fun h he =>
    (Nat.ne_of_lt (t.up v h)) (congrArg t.depth he)
  have hr : t.ready (s.erase v) v :=
    or_iff_not_imp_left.mpr (fun h => mem_erase.mpr ⟨he h,hc v hv h⟩)
  simp only [factor,Finset.mem_erase,ne_eq,not_true_eq_false,false_and,if_false,if_pos hr,Function.update_self,t.stable _ _ _ _ _ he]

omit [Fintype X] in
theorem others (s : Finset V) (v : V) (hv : v ∈ s) (deep : ∀ u ∈ s, t.depth u ≤ t.depth v)
    (f : V → X) (x : X) (u : V) (hu : u ≠ v) :
    t.factor w s (Function.update f v x) u =
      (if u ∈ t.kids v then w.msg u x else 1) * t.factor w (s.erase v) f u ∧
    t.factor w (s.erase v) (Function.update f v x) u = t.factor w (s.erase v) f u := by
  by_cases h : u ∈ t.kids v
  · have h0 : u ∉ s := fun h' => not_le_of_gt (t.kid_deeper _ _ h) (deep u h')
    obtain ⟨_,ha,hb⟩ := mem_filter.mp h
    simp [factor,ready,atParent,h0,h,ha,hb,hv,hu,Function.update_of_ne hu,mul_comm]
    rw [hb,Function.update_self]
  · have hp : u ≠ t.root → t.parent u ≠ v :=
      fun hn he => h (mem_filter.mpr ⟨mem_univ _,hn,he⟩)
    have hr : t.ready (s.erase v) u ↔ t.ready s u := by
      by_cases hh : u = t.root
      · simp [ready,hh]
      simp [ready,hh,hp hh]
    simp only [factor,Function.update_of_ne hu,t.stable _ _ _ _ _ hp,hr,
      mem_erase,ne_eq,hu,not_false_eq_true,true_and,if_neg h,one_mul,and_self]

theorem remove_leaf (hr : t.recurrence w) (s : Finset V) (v : V) (hv : v ∈ s)
    (hc : t.closed s) (deep : ∀ u ∈ s, t.depth u ≤ t.depth v) :
    ∑ f, t.term w s f = ∑ f, t.term w (s.erase v) f := by
  apply replace w.z v
  intro f
  let R := ∏ u ∈ univ.erase v, t.factor w (s.erase v) f u
  have h₁ (x : X) : t.term w s (Function.update f v x) =
      (w.site v x * w.edge v (t.atParent w.z f v) x * ∏ k ∈ t.kids v, w.msg k x) * R := by
    rw [term,← mul_prod_erase _ _ (mem_univ v),t.before w s v hv hc]
    have hrest : ∏ u ∈ univ.erase v, t.factor w s (Function.update f v x) u =
        (∏ k ∈ t.kids v, w.msg k x) * R := by
      have hk : ((univ.erase v).filter (fun u => u ∈ t.kids v)) = t.kids v := by
        ext u
        simp only [mem_filter,mem_erase,mem_univ,and_true,and_iff_right_iff_imp]
        exact fun hu he => ne_of_lt (t.kid_deeper _ _ hu) (congrArg t.depth he.symm)
      calc
        _ = ∏ u ∈ univ.erase v, (if u ∈ t.kids v then w.msg u x else 1) *
            t.factor w (s.erase v) f u :=
          prod_congr rfl fun u hu => (t.others w s v hv deep f x u (mem_erase.mp hu).1).1
        _ = _ := by rw [prod_mul_distrib,← prod_filter,hk]
    simp only [hrest,mul_assoc]
  have h₂ (x : X) : t.term w (s.erase v) (Function.update f v x) =
      (if x = w.z then 1 else 0) * w.msg v (t.atParent w.z f v) * R := by
    rw [term,← mul_prod_erase _ _ (mem_univ v),t.after_erase w s v hv hc]
    exact congrArg _ (prod_congr rfl fun u hu =>
      (t.others w s v hv deep f x u (mem_erase.mp hu).1).2)
  simp only [h₁,h₂,← sum_mul,sum_ite_eq',mem_univ,if_true,one_mul]
  rw [← hr v (t.atParent w.z f v)]

theorem eliminate (hr : t.recurrence w) (s : Finset V) (hc : t.closed s) :
    ∑ f, t.term w s f = ∑ f, t.term w ∅ f := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · rw [h]
    obtain ⟨v,hv,hmax⟩ := exists_max_image s t.depth h
    rw [t.remove_leaf w hr s v hv hc hmax]
    apply ih _ (erase_ssubset hv)
    intro u hu hn
    have hm := (mem_erase.mp hu).2
    refine mem_erase.mpr ⟨?_,hc u hm hn⟩
    intro he
    have hg := t.up u hn
    rw [he] at hg
    exact (not_le_of_gt hg) (hmax u hm)

omit [Fintype X] in
theorem empty_term (f : V → X) :
    t.term w ∅ f = if f = (fun _ => w.z) then w.msg t.root w.z else 0 := by
  by_cases h : f = (fun _ => w.z)
  · rw [if_pos h,h,term,prod_eq_single_of_mem t.root (mem_univ _)]
    · simp [factor,ready,atParent]
    · intro u _ hu
      simp [factor,ready,hu]
  · rw [if_neg h,term]
    obtain ⟨u,hu⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ u)
    simp [factor,hu]

theorem tree_sum (hr : t.recurrence w) :
    ∑ f : V → X, ∏ v, w.site v (f v) * w.edge v (t.atParent w.z f v) (f v) =
      w.msg t.root w.z := by
  have he := t.eliminate w hr univ (fun _ _ _ => mem_univ _)
  simp only [empty_term,sum_ite_eq',mem_univ,if_true] at he
  simpa [term,factor,ready] using he

end Tree
end AKSChecks.Eliminate
end
