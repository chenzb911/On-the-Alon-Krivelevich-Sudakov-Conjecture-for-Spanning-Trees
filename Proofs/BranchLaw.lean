import ArmLaw

/- Given the top lift, the two disjoint arms have precisely the
finite-ball law of the fork estimate. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports
open Routes Paired Paired.Fork Paired.Seeds
variable {V : Type*} [DecidableEq V] [Fintype V] {n d : ℕ}
  {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (reg : Cover G d)
  (z : Lift n d) (hz : clean z.2)

include hz
def different (x y : Lift n d) := reg.read x = reg.read y ∧ x ≠ y

theorem two_arms (hn : 0 < n) (hd : 0 < d) (l m : List V) (hl : l.Nodup) (hm : m.Nodup)
    (h : ∀ i ∈ l, i ∉ m) :
    (∑ w : V → Seed n d, chance w *
      (if different reg (shift (roll w l) z) (shift (roll w m) z) then 1 else 0)) =
    fork π (iter (K d) (point (centre (reg.read z) G (l.length + m.length))) l.length)
      (iter (K d) (point (centre (reg.read z) G (l.length + m.length))) m.length) := by
  let T := l.length + m.length
  have ht : l.length ≤ T := Nat.le_add_right _ _
  have ht' : m.length ≤ T := Nat.le_add_left _ _
  let A := arm reg z hz l ht
  let B := arm reg z hz m ht'
  let f := fun x y : State (reg.read z) G T => if π y = π x ∧ y ≠ x then (1:ℝ) else 0
  have eq (w : V → Seed n d) :
      (if different reg (shift (roll w l) z) (shift (roll w m) z) then (1:ℝ) else 0) =
      f (A w) (B w) := by
    simp only [A,B,f,arm_proj,ne_eq,arm_eq,different]
    simp only [eq_comm]; split_ifs <;> rfl
  simp_rw [eq]
  have hr := resample (fun _ : V => @weight n d) (fun _ => mass hn hd) m.toFinset
    (fun w => f (A w) (B w))
  apply Eq.trans hr
  have same (w u : V → Seed n d) :
      f (A (splice m.toFinset u w)) (B (splice m.toFinset u w)) = f (A w) (B u) := by
    have he : roll (splice m.toFinset u w) l = roll w l :=
      roll_agree _ fun i hi => if_neg (fun he => h i hi (List.mem_toFinset.mp he))
    have he' : roll (splice m.toFinset u w) m = roll u m :=
      roll_agree _ fun _ hi => if_pos (List.mem_toFinset.mpr hi)
    exact congrArg₂ f (Subtype.ext (congrArg (route reg z) he))
      (Subtype.ext (congrArg (route reg z) he'))
  simp only [same]
  change (∑ w, chance w * ∑ u, chance u * f (A w) (B u)) = _
  have he (x : State (reg.read z) G T) := arm_expect reg z hz hn hd m hm ht' (f x)
  simp only [B,he]
  unfold A
  rw [arm_expect reg z hz hn hd l hl ht
    (fun x => ∑ y, iter (K d) (point (centre (reg.read z) G T)) m.length y * f x y)]
  unfold fork
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by simp [f,mul_ite_zero]; split_ifs <;> rfl

variable {δ C D : ℝ}
theorem two_arm_bound (a : Host G d δ C D) (l m : List V) (hl : l.Nodup) (hm : m.Nodup)
    (h : ∀ i ∈ l, i ∉ m) (k : ℕ) (hk : 0 < k)
    {u stem left right : ℝ} (hu : 1/(n:ℝ) ≤ u)
    (hs : 0 < stem) (hs1 : stem ≤ 1)
    (hx : δ^l.length ≤ left) (hy : δ^m.length ≤ right)
    (hx' : Real.sqrt u ≤ stem*left) (hy' : Real.sqrt u ≤ stem*right) :
    (∑ w : V → Seed n d, chance w *
      (if different reg (shift (roll w l) z) (shift (roll w m) z) then 1 else 0)) ≤
      (2*(72*C))^(k+(l.length+m.length)) * (stem*left*right) := by
  rw [two_arms reg z hz a.npos a.deg l m hl hm h]
  exact fork_bound a _ _ _ _ hk le_rfl hu hs hs1 hx hy hx' hy'

end AKSChecks.Ports
end
