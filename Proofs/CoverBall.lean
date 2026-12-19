import CycleReturn

/- The finite ball in the universal cover, constructed from reduced
words. A step either holds, removes the first letter, or prepends a new
one. The outside transitions are killed at the boundary. -/
open Finset
noncomputable section
namespace AKSChecks.Routes
open Paired Paired.Fork Kernels
variable {Y : Type*} [DecidableEq Y] (r : Y)

def advance (w : List Y) (y : Y) :=
  if y = tip r w then w
  else if w ≠ [] ∧ y = tip r w.tail then w.tail else y::w

theorem step_tip (w : List Y) (y : Y) : tip r (advance r w y) = y := by
  unfold advance
  split
  next h => exact h.symm
  split
  next h => exact h.2.symm
  rfl

theorem step_length (w : List Y) (y : Y) : (advance r w y).length ≤ w.length+1 := by
  unfold advance
  split
  · omega
  split <;> simp; omega

theorem undo (G : SimpleGraph Y) (w : List Y) (y : Y)
    (ht : trace G r w) (hs : straight r w) :
    advance r (advance r w y) (tip r w) = w := by
  by_cases h : y = tip r w
  · simp [advance,h]
  by_cases hb : w ≠ [] ∧ y = tip r w.tail
  · rw [advance.eq_def r w y,if_neg h,if_pos hb]
    cases w with
    | nil => exact (hb.1 rfl).elim
    | cons x w =>
      have hx : x ≠ tip r w := ht.1.ne
      have hk : ¬ (w ≠ [] ∧ x = tip r w.tail) :=
        fun p => (hs.1.resolve_left p.1) p.2
      change advance r w x = x::w
      rw [advance,if_neg hx,if_neg hk]
  rw [advance.eq_def r w y,if_neg h,if_neg hb,advance,tip,if_neg (Ne.symm h)]
  simp

theorem step_valid (G : SimpleGraph Y) (w : List Y) (y : Y)
    (ht : trace G r w) (hs : straight r w) (ha : y = tip r w ∨ G.Adj y (tip r w)) :
    trace G r (advance r w y) ∧ straight r (advance r w y) := by
  unfold advance
  split
  · exact ⟨ht,hs⟩
  next h =>
    split
    next hb =>
      cases w with
      | nil => exact (hb.1 rfl).elim
      | cons => exact ⟨ht.2,hs.2⟩
    next hb =>
      exact ⟨⟨ha.resolve_left h,ht⟩,or_iff_not_imp_left.mpr (fun hn he => hb ⟨hn,he⟩),hs⟩

variable [Fintype Y] (G : SimpleGraph Y)

def ball (T : ℕ) : Finset (List Y) := by
  classical
  exact ((range (T+1)).biUnion (paths G r)).filter (straight r)

theorem ball_mem {T : ℕ} {w : List Y} :
    w ∈ ball r G T ↔ (w.length ≤ T ∧ trace G r w) ∧ straight r w := by
  classical
  simp only [ball,mem_filter,mem_biUnion,mem_range,mem_paths]
  constructor
  · rintro ⟨⟨h,ha,hl,ht⟩,hs⟩
    exact ⟨⟨by omega,ht⟩,hs⟩
  · rintro ⟨⟨hl,ht⟩,hs⟩
    exact ⟨⟨_,Nat.lt_succ_of_le hl,rfl,ht⟩,hs⟩

abbrev State (T : ℕ) := ↥(ball r G T)
def centre (T : ℕ) : State r G T := ⟨[],(ball_mem _ _).mpr (by simp [trace,straight])⟩

variable {n d T : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] {o : Fin n}
def π (x : State o H T) : Fin n := tip o x.1
def level (x : State o H T) := x.val.length
def K (d : ℕ) (x y : State o H T) : ℝ :=
  if advance o y.val (π x) = x.val then prob H d (π x) (π y) else 0

theorem symmetry_prob (d : ℕ) (i j : Fin n) : prob H d i j = prob H d j i := by
  simp only [prob,SimpleGraph.adjMatrix_apply,H.adj_comm i j,show (i = j) ↔ j = i from eq_comm]

omit [DecidableRel H.Adj] in
theorem reverse_step {x y : State o H T} (h : advance o y.val (π x) = x.val) :
    advance o x.val (π y) = y.val := by
  obtain ⟨⟨_,ht⟩,hs⟩ := (ball_mem _ _).mp y.property
  have he := undo o H _ (π x) ht hs
  rw [h] at he
  exact he

theorem symmetric (d : ℕ) (x y : State o H T) : K d x y = K d y x := by
  unfold K
  have he : advance o y.val (π x) = x.val ↔ advance o x.val (π y) = y.val :=
    ⟨reverse_step,reverse_step⟩
  rw [if_congr he (symmetry_prob d _ _) rfl]

theorem nonneg (hn : 0 < n) (d : ℕ) (x y : State o H T) : 0 ≤ K d x y := by
  unfold K
  split
  · exact prob_nonneg _ hn _ _ _
  · exact le_rfl

theorem incoming {x y : State o H T} (h : K d x y ≠ 0) :
    advance o y.val (π x) = x.val := by
  by_contra he
  simp [K,he] at h

theorem near {x y : State o H T} (h : K d x y ≠ 0) :
    level x ≤ level y + 1 := by
  have he := step_length o y.val (π x)
  rw [incoming h] at he
  exact he

theorem reachable (d : ℕ) (k : ℕ) (x : State o H T)
    (hx : iter (K d) (point (centre o H T)) k x ≠ 0) : level x ≤ k := by
  induction k generalizing x with
  | zero =>
    have he : x = centre o H T := by by_contra h; simp [iter,point,h] at hx
    subst x
    exact le_rfl
  | succ k ih =>
    by_contra bad
    apply hx
    rw [iter,op]
    apply sum_eq_zero
    intro y _
    by_cases hy : K d x y = 0
    · rw [hy,zero_mul]
    rw [show iter (K d) (point (centre o H T)) k y = 0 from
      by by_contra h; have := ih y h; have := near hy; omega,mul_zero]

theorem column (d : ℕ) (y : State o H T) (z : Fin n) :
    push π (fun x => K d x y) z =
    if advance o y.val z ∈ ball o H T then prob H d z (π y) else 0 := by
  by_cases hm : advance o y.val z ∈ ball o H T
  · let a : State o H T := ⟨_,hm⟩
    have ha : π a = z := step_tip o y.val z
    rw [if_pos hm,push,sum_eq_single_of_mem a (mem_univ a)]
    · rw [if_pos ha,K,ha,if_pos rfl]
    · intro b _ hb
      by_cases h : π b = z
      · rw [if_pos h,K,h,if_neg (show advance o y.val z ≠ b.val from fun he =>
          hb (Subtype.ext he.symm))]
      · exact if_neg h
  rw [if_neg hm,push]
  apply sum_eq_zero
  intro x _
  by_cases h : π x = z
  · rw [if_pos h,K,h,if_neg (show advance o y.val z ≠ x.val from fun he =>
      hm (he.symm ▸ x.property))]
  exact if_neg h

theorem local_law (d : ℕ) (y : State o H T) (hy : level y < T) (z : Fin n) :
    push π (fun x => K d x y) z = prob H d z (π y) := by
  rw [column]
  by_cases h : z = π y ∨ H.Adj z (π y)
  · obtain ⟨⟨_,ht⟩,hs⟩ := (ball_mem _ _).mp y.property
    exact if_pos ((ball_mem _ _).mpr
      ⟨⟨(step_length _ _ _).trans hy,(step_valid o H y.val z ht hs h).1⟩,
        (step_valid o H y.val z ht hs h).2⟩)
  simp [prob,SimpleGraph.adjMatrix_apply,not_or.mp h |>.1,not_or.mp h |>.2]

theorem project_law (d : ℕ) {t : ℕ} (ht : t ≤ T) (k : ℕ) (hk : k < t)
    (x : State o H T) (hw : iter (K d) (point (centre o H T)) k x ≠ 0) (z : Fin n) :
    push π (fun y => K d y x) z = prob H d z (π x) :=
  local_law d x (lt_of_le_of_lt (reachable d k x hw) (lt_of_lt_of_le hk ht)) z

theorem row_sum (hn : 0 < n) (hd : 0 < d) (reg : H.IsRegularOfDegree d)
    (y : State o H T) : ∑ x, K d y x ≤ 1 := by
  have h := push_pair π (fun x => K d x y) (fun _ => 1)
  simp only [mul_one] at h
  calc
    _ = ∑ x, K d x y := sum_congr rfl fun x _ => symmetric d y x
    _ = _ := h.symm
    _ ≤ ∑ i, prob H d (π y) i := by
      apply sum_le_sum
      intro i _
      rw [column,symmetry_prob d i (π y)]
      split
      · exact le_rfl
      · exact prob_nonneg _ hn _ _ _
    _ = 1 := prob_rows _ hd reg _

theorem step_le (hn : 0 < n) (x y : State o H T) :
    K d x y ≤ if x = y then 1/(n:ℝ) else 1/(d:ℝ) := by
  by_cases h : K d x y = 0
  · rw [h]; split <;> positivity
  have he := incoming h
  rw [K,if_pos he,prob,SimpleGraph.adjMatrix_apply]
  by_cases h' : π x = π y
  · have hxy : x = y := by
      apply Subtype.ext
      rw [← he,h']
      exact if_pos rfl
    subst x
    simp
  rw [if_neg h',if_neg (show x ≠ y from fun ha => h' (congrArg π ha)),zero_div,add_zero]
  split
  · exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (constant_bounds hn).1)
  · simp

end AKSChecks.Routes
end
