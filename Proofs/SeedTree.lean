import Ports
import Rooted
import Cancellation

/- A common product space for all choices of local and uniform edges.
For any proposed labeling, the forced lifts reconstruct the unique
history tested by each individual coordinate. -/
open Finset
noncomputable section
namespace AKSChecks.Ports
open Kernels Paired
variable {V : Type*} [DecidableEq V] (q : Eliminate.Tree V)
variable {n d : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable (reg : G.IsRegularOfDegree d) (o : Fin n)

def simulate (U : Finset V) (w : V → Seed n d) (x : V) : Lift n d :=
  if _h : x = q.root then start d o else
    if x ∈ U then start d (w x).1 else jump (simulate U w (q.parent x)) (w x).2
termination_by q.depth x
decreasing_by exact q.up x _h

def forceStep (reg : G.IsRegularOfDegree d) (z : Lift n d) (x : Fin n) :=
  let b := jump z (code reg z x)
  if proj reg b = x then b else start d x

theorem force_proj (z : Lift n d) (x : Fin n) : proj reg (forceStep reg z x) = x := by
  by_cases e : proj reg (jump z (code reg z x)) = x
  · exact (congrArg (proj reg) (if_pos e)).trans e
  · exact congrArg (proj reg) (show forceStep reg z x = start d x from if_neg e)

theorem force_jump (z : Lift n d) (c : Option (Fin d)) :
    forceStep reg z (proj reg (jump z c)) = jump z c := by
  have he := decode reg z c
  have eq := congrArg (jump z) he
  exact (if_pos (congrArg (proj reg) eq)).trans eq

structure Atlas (n d : ℕ) where
  read : Lift n d → Fin n
  step : Lift n d → Fin n → Lift n d
  P : Fin n → Fin n → ℝ
  atStart : ∀ z, read (start d z) = z
  atStep : ∀ z x, read (step z x) = x
  recovers : ∀ z c, step z (read (jump z c)) = jump z c
  transition : ∀ z x, (∑ b : Seed n d, if read (jump z b.2) = x then weight b else 0) =
    P (read z) x

def atlas (reg : G.IsRegularOfDegree d) (hn : 0 < n) : Atlas n d :=
  ⟨proj reg,forceStep reg,prob G d,fun _ => rfl,force_proj reg,force_jump reg,step_mass reg hn⟩

variable (a : Atlas n d)

def forced (a : Atlas n d) (U : Finset V) (f : V → Fin n) (x : V) : Lift n d :=
  if _h : x = q.root then start d (f x) else
    if x ∈ U then start d (f x) else a.step (forced a U f (q.parent x)) (f x)
termination_by q.depth x
decreasing_by exact q.up x _h

theorem forced_proj (U : Finset V) (f : V → Fin n) (x : V) :
    a.read (forced q a U f x) = f x := by
  rw [forced]
  split
  · exact a.atStart _
  split
  · exact a.atStart _
  · exact a.atStep _ _

def labels (a : Atlas n d) (o : Fin n) (U : Finset V) (w : V → Seed n d) :=
  fun x => a.read (simulate q o U w x)

theorem actual_forced (U : Finset V) (w : V → Seed n d) (x : V) :
    forced q a U (labels q a o U w) x = simulate q o U w x := by
  rw [forced]
  by_cases hx : x = q.root
  · simp only [labels,simulate.eq_def q o U w x,dif_pos hx]
    rw [a.atStart]
  rw [dif_neg hx]
  by_cases hu : x ∈ U
  · simp only [labels,simulate.eq_def q o U w x,dif_neg hx,if_pos hu]
    rw [a.atStart]
  rw [if_neg hu,actual_forced U w (q.parent x)]
  simp only [labels,simulate.eq_def q o U w x,dif_neg hx,if_neg hu,a.recovers]
termination_by q.depth x
decreasing_by exact q.up x hx

def check (a : Atlas n d) (o : Fin n) (U : Finset V) (f : V → Fin n)
    (x : V) (b : Seed n d) : Prop :=
  if x = q.root then o = f x else
    if x ∈ U then b.1 = f x else
      a.read (jump (forced q a U f (q.parent x)) b.2) = f x

theorem tests (U : Finset V) (f : V → Fin n) (w : V → Seed n d) :
    labels q a o U w = f ↔ ∀ x, check q a o U f x (w x) := by
  constructor
  · rintro rfl x
    rw [check,actual_forced]
    unfold labels
    rw [simulate.eq_def q o U w x]
    split
    · exact (a.atStart _).symm
    split
    · exact (a.atStart _).symm
    · rfl
  intro h
  have he (x : V) : simulate q o U w x = forced q a U f x := by
    induction x using (measure q.depth).wf.induction with
    | h x ih =>
      have hx := h x
      rw [check] at hx
      rw [simulate,forced]
      split
      next hr => rw [if_pos hr] at hx; rw [hx]
      next hr =>
        rw [if_neg hr] at hx
        split
        next hu => rw [if_pos hu] at hx; rw [hx]
        next hu =>
          rw [if_neg hu] at hx
          rw [ih _ (q.up _ hr)]
          conv_rhs => rhs; rw [← hx]
          exact (a.recovers _ _).symm
  exact funext fun x => by rw [labels,he,forced_proj]

variable [Fintype V]
def edges := (univ : Finset V).erase q.root

def likelihood (a : Atlas n d) (U : Finset V) (f : V → Fin n) (x : V) :=
  if x ∈ U then 1/(n:ℝ) else a.P (f (q.parent x)) (f x)

open scoped Classical
omit [Fintype V] in
theorem single_mass (hn : 0 < n) (hd : 0 < d) (U : Finset V) (f : V → Fin n)
    (x : V) : (∑ b, if check q a o U f x b then weight b else 0) =
      if x = q.root then (if o = f x then 1 else 0) else likelihood q a U f x := by
  classical
  by_cases hx : x = q.root
  · simp only [check,if_pos hx,← ite_sum_zero,mass hn hd]
  by_cases hu : x ∈ U
  · simp only [check,if_neg hx,if_pos hu,reset_mass hd,likelihood]
  simp only [check,if_neg hx,if_neg hu,a.transition,forced_proj,likelihood]

def chance (w : V → Seed n d) : ℝ := ∏ v, weight (w v)

theorem distribution (hn : 0 < n) (hd : 0 < d) (U : Finset V) (f : V → Fin n) :
    ∑ w, (if labels q a o U w = f then chance w else 0) =
      if f q.root = o then ∏ i ∈ edges q, likelihood q a U f i else 0 := by
  have he (w : V → Seed n d) :
      (if labels q a o U w = f then chance w else 0) =
        ∏ i, (if check q a o U f i (w i) then weight (w i) else 0) := by
    by_cases h : labels q a o U w = f
    · rw [if_pos h,chance]
      exact prod_congr rfl fun i _ => (if_pos ((tests q o a U f w).mp h i)).symm
    rw [if_neg h]
    have hbad := mt (tests q o a U f w).mpr h
    obtain ⟨i,hi⟩ := not_forall.mp hbad
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm
  simp_rw [he]
  rw [← Fintype.prod_sum (fun i b => if check q a o U f i b then weight b else 0)]
  simp_rw [single_mass q o a hn hd]
  rw [← mul_prod_erase _ _ (mem_univ q.root),if_pos rfl]
  by_cases h : f q.root = o
  · rw [if_pos h.symm,if_pos h,one_mul]
    exact prod_congr rfl fun i hi => if_neg (mem_erase.mp hi).1
  rw [if_neg (Ne.symm h),if_neg h,zero_mul]

theorem integrate (hn : 0 < n) (hd : 0 < d) (U : Finset V) (F : (V → Fin n) → ℝ) :
    ∑ w, F (labels q a o U w) * chance w =
    ∑ f ∈ univ.filter (fun f : V → Fin n => f q.root = o),
      F f * ∏ i ∈ edges q, likelihood q a U f i := by
  rw [← sum_fiberwise univ (labels q a o U),sum_filter (fun f : V → Fin n => f q.root = o)]
  apply sum_congr rfl
  intro f _
  rw [sum_filter,← mul_ite_zero,← distribution q o a hn hd U f,mul_sum]
  apply sum_congr rfl
  intro w _
  by_cases h : labels q a o U w = f
  · rw [if_pos h,if_pos h,h]
  rw [if_neg h,if_neg h,mul_zero]

end AKSChecks.Ports
end
