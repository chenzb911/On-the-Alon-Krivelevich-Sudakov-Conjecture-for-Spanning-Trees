import BallNorm

/- A single fresh-coordinate calculation for local, uniform and
lifted segment starts. The one-step law is needed only before the
finite horizon is reached. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports
open Paired Paired.Fork Paired.Seeds Routes Kernels
variable {V X : Type*} [DecidableEq V] [Fintype V] [DecidableEq X] [Fintype X]
variable {n d T : ℕ}

def lawOf (f : (V → Seed n d) → X) := law (fun _ => weight) f
def itinerary (w : V → Seed n d) (z : Lift n d) (l : List V) := shift (roll w l) z

omit [DecidableEq V] [Fintype V] in
theorem itinerary_step (w : V → Seed n d) (z : Lift n d) (hz : clean z.2) (l : List V) (i : V) :
    itinerary w z (i::l) = jump (itinerary w z l) (w i).2 := by
  simp only [itinerary,roll,shift,jump,move_run _ _ _ hz]

omit [DecidableEq V] [Fintype V] in
theorem reach (w : V → Seed n d) (z : Lift n d) (l : List V) :
    (itinerary w z l).2.length ≤ z.2.length + l.length := by
  have hu (m : List (Fin d)) : (run m z.2).length ≤ z.2.length + m.length := by
    induction m with
    | nil => simp [run]
    | cons i m ih =>
      simp only [run,hop,List.length_cons]
      split <;> simp only [List.length_tail,List.length_cons] <;> omega
  exact (hu _).trans (Nat.add_le_add_left (roll_length w l) _)

structure View (n d T : ℕ) (X : Type*) [DecidableEq X] where
  atLift : Lift n d → X
  step : X → X → ℝ
  law : ∀ z, clean z.2 → z.2.length < T → ∀ x,
    (∑ b : Seed n d, if atLift (jump z b.2) = x then weight b else 0) = step x (atLift z)

variable (s : View n d T X)

omit [Fintype X] in
theorem constant_law (hn : 0 < n) (hd : 0 < d) (x : X) :
    lawOf (fun _ : V → Seed n d => x) = point x := by
  funext y
  unfold lawOf law point
  rw [← sum_mul,total _ (fun _ => mass hn hd),one_mul]
  simp [eq_comm]

theorem update_law (hn : 0 < n) (hd : 0 < d) (i : V) (z : (V → Seed n d) → Lift n d)
    (hz : ∀ w, clean (z w).2 ∧ (z w).2.length < T)
    (ind : ∀ w b, z (Function.update w i b) = z w) :
    lawOf (fun w => s.atLift (jump (z w) (w i).2)) = op s.step (lawOf (fun w => s.atLift (z w))) := by
  funext x
  let p := fun _ : V => @weight n d
  let F := fun w : V → Seed n d => if s.atLift (jump (z w) (w i).2) = x then (1:ℝ) else 0
  have he (w : V → Seed n d) : ∑ b, p i b * F (Function.update w i b) = s.step x (s.atLift (z w)) := by
    simp only [p,F,ind,Function.update_self,mul_ite_zero,mul_one,s.law _ (hz w).1 (hz w).2]
  apply Eq.trans (resample_one p (fun _ => mass hn hd) i F)
  simp only [he,op,lawOf,law,mul_sum]
  rw [sum_comm (s := (univ : Finset X))]
  refine sum_congr rfl fun w _ => ?_
  simp [mul_ite_zero,p,mul_comm]

theorem itinerary_law (hn : 0 < n) (hd : 0 < d) (l : List V) (hl : l.Nodup)
    (z : (V → Seed n d) → Lift n d)
    (hz : ∀ w, clean (z w).2 ∧ (z w).2.length + l.length ≤ T)
    (ind : ∀ i ∈ l, ∀ w b, z (Function.update w i b) = z w) :
    lawOf (fun w => s.atLift (itinerary w (z w) l)) =
    iter s.step (lawOf (fun w => s.atLift (z w))) l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hlen (w : V → Seed n d) : (z w).2.length + l.length < T := by
      simpa only [List.length_cons,← Nat.add_assoc] using (hz w).2
    have hvalid (w : V → Seed n d) : clean (itinerary w (z w) l).2 ∧
        (itinerary w (z w) l).2.length < T :=
      ⟨run_clean _ _ (hz w).1,(reach w (z w) l).trans_lt (hlen w)⟩
    have same (w : V → Seed n d) (b : Seed n d) :
        itinerary (Function.update w i b) (z (Function.update w i b)) l = itinerary w (z w) l := by
      have he : roll (Function.update w i b) l = roll w l :=
        roll_agree _ fun j hj => Function.update_of_ne (fun h : j = i => hi (h ▸ hj)) _ _
      rw [itinerary,itinerary,ind i (by simp),he]
    have step (w : V → Seed n d) := itinerary_step w (z w) (hz w).1 l i
    simp only [step,List.length_cons,iter]
    rw [update_law s hn hd i (fun w => itinerary w (z w) l) hvalid same,
      ih hl (fun w => ⟨(hz w).1,(hlen w).le⟩) (fun j hj => ind j (List.mem_cons_of_mem _ hj))]

end AKSChecks.Ports
end
