import PortRoute
import Resample

/- Distribution of a lifted walk from an arbitrary initial lift, up
to a fixed finite horizon. Lists put the last edge first. -/
open Finset
noncomputable section
namespace AKSChecks.Ports
open Routes Paired Paired.Fork Paired.Seeds
variable {V : Type*} {n d T : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable (reg : Cover G d) (z : Lift n d) (hz : clean z.2)

def roll (w : V → Seed n d) : List V → List (Fin d)
  | [] => []
  | i :: l => move (w i).2 (roll w l)

theorem roll_clean (w : V → Seed n d) (l : List V) : clean (roll w l) := by
  induction l with
  | nil => trivial
  | cons => exact move_clean _ _ (by assumption)

theorem roll_length (w : V → Seed n d) (l : List V) : (roll w l).length ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [roll,List.length_cons]
    cases (w i).2 with
    | none => exact ih.trans (Nat.le_succ _)
    | some c =>
      simp only [move,hop]
      split <;> simp only [List.length_tail,List.length_cons] <;> omega

theorem roll_agree {u v : V → Seed n d} (l : List V) (he : ∀ i ∈ l, u i = v i) :
    roll u l = roll v l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [roll,roll,he i (by simp),ih (fun j hj => he j (List.mem_cons_of_mem _ hj))]

def arm (l : List V) (h : l.length ≤ T) (w : V → Seed n d) : State (reg.read z) G T :=
  ⟨route reg z (roll w l),(ball_mem _ _).mpr (by
    have hv := route_valid reg z hz _ (roll_clean w l)
    exact ⟨⟨by rw [route_length]; exact (roll_length w l).trans h,hv.1⟩,hv.2⟩)⟩

theorem arm_proj (l : List V) (h : l.length ≤ T) (w : V → Seed n d) :
    π (arm reg z hz l h w) = reg.read (shift (roll w l) z) := route_tip _ _ _

theorem arm_eq (l m : List V) (h : l.length ≤ T) (k : m.length ≤ T) (w : V → Seed n d) :
    arm reg z hz l h w = arm reg z hz m k w ↔ shift (roll w l) z = shift (roll w m) z := by
  rw [shift_eq _ _ _ (roll_clean w l) (roll_clean w m)]
  exact ⟨fun he => route_inj reg z (congrArg Subtype.val he),
    fun he => Subtype.ext (congrArg (route reg z) he)⟩

variable [DecidableEq V] [Fintype V]

theorem arm_expect (hn : 0 < n) (hd : 0 < d) (l : List V) (hl : l.Nodup) (h : l.length ≤ T)
    (f : State (reg.read z) G T → ℝ) :
    ∑ w, chance w * f (arm reg z hz l h w) =
    ∑ x, iter (K d) (point (centre (reg.read z) G T)) l.length x * f x := by
  induction l generalizing f with
  | nil =>
    have he (w : V → Seed n d) : arm reg z hz [] h w = centre (reg.read z) G T := rfl
    simp only [he,← sum_mul,show ∑ w : V → Seed n d, chance w = 1 from
      total (fun _ => weight) (fun _ => mass hn hd),one_mul,List.length_nil,iter,point]
    simp [ite_mul]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have h' : l.length ≤ T := (Nat.le_succ _).trans h
    let g := fun y : State (reg.read z) G T => ∑ x, K d x y * f x
    have one (w : V → Seed n d) :
        ∑ b : Seed n d, weight b * f (arm reg z hz (i::l) h (Function.update w i b)) =
          g (arm reg z hz l h' w) := by
      let A := fun b => arm reg z hz (i::l) h (Function.update w i b)
      have hx (x : State (reg.read z) G T) :
          (∑ b, if A b = x then weight b else 0) = K d x (arm reg z hz l h' w) := by
        have hab (b : Seed n d) : A b = x ↔ route reg z (move b.2 (roll w l)) = x.val := by
          rw [Subtype.ext_iff]
          have ha : roll (Function.update w i b) l = roll w l :=
            roll_agree l fun j hj => Function.update_of_ne (fun he : j = i => hi (he ▸ hj)) _ _
          change route reg z (roll (Function.update w i b) (i::l)) = x.val ↔ _
          rw [roll,Function.update_self,ha]
        simp only [hab,jump_route reg z hz]
        rw [K,arm_proj]; rfl
      unfold g
      simp_rw [← hx,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      simp [ite_mul,A]
    change (∑ w, wt (fun _ : V => @weight n d) w * f (arm reg z hz (i::l) h w)) = _
    rw [resample_one (fun _ : V => @weight n d) (fun _ => mass hn hd) i
      (fun w => f (arm reg z hz (i::l) h w))]
    simp only [one]
    change (∑ w, chance w * g (arm reg z hz l h' w)) = _
    rw [ih hl h' g]
    simp only [g,List.length_cons,iter,op,mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end AKSChecks.Ports
end
