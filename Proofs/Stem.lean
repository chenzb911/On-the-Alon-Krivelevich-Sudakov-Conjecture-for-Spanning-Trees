import BranchPaths

/- Condition only on the history and the common stem. Both arms
are resampled jointly. The location of the branching vertex is
arbitrary, and no uniformity of its law is used. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports
open Routes Paired Paired.Seeds Geometry Geometry.Rooting
variable {V : Type*} [DecidableEq V] [Fintype V] (q : Eliminate.Tree V) (U : Finset V)
variable {n d : ℕ} (o : Fin n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (reg : Cover G d)
  {δ C D : ℝ} (host : Host G d δ C D) {t x y : V} {R : Finset V}

def frozen (R : Finset V) (w u : V → Seed n d) := splice (edges q \ R) w u

local notation "Q" => tree q U
theorem freeze_arms (w u v : V → Seed n d) (l m : List V)
    (hl : l.toFinset = (Q).path R x \ (Q).path R t)
    (hm : m.toFinset = (Q).path R y \ (Q).path R t) :
    let a := frozen q R w (splice (l.toFinset ∪ m.toFinset) v u)
    simulate q o U a t = simulate q o U (frozen q R w u) t ∧
      roll a l = roll v l ∧ roll a m = roll v m := by
  let S := l.toFinset ∪ m.toFinset
  have hs (i : V) (hi : i ∈ S) : i ∈ R ∧ i ∉ (Q).path R t := by
    simp only [S,hl,hm,mem_union,mem_sdiff] at hi
    rcases hi with hi | hi <;> exact ⟨(mem_filter.mp hi.1).1,hi.2⟩
  have hv (i : V) (hi : i ∈ S) : frozen q R w (splice S v u) i = v i := by
    have hne : i ∉ edges q \ R := fun h => (mem_sdiff.mp h).2 (hs i hi).1
    simp [frozen,splice,hne,hi]
  refine ⟨?_,roll_agree _ (fun i hi => hv i (mem_union_left _ (List.mem_toFinset.mpr hi))),
    roll_agree _ (fun i hi => hv i (mem_union_right _ (List.mem_toFinset.mpr hi)))⟩
  apply agree_label
  intro i _ hti
  have hout : i ∉ S := fun hi => (hs i hi).2 (mem_filter.mpr ⟨(hs i hi).1,hti⟩)
  change frozen q R w (splice S v u) i = _
  simp [frozen,splice,hout]

include host in
theorem stem_bound (w : V → Seed n d) (l m : List V) (hl : l.Nodup) (hm : m.Nodup)
    (h : ∀ i ∈ l, i ∉ m)
    (hl' : l.toFinset = (Q).path R x \ (Q).path R t)
    (hm' : m.toFinset = (Q).path R y \ (Q).path R t)
    (ex : ∀ w : V → Seed n d, simulate q o U w x = shift (roll w l) (simulate q o U w t))
    (ey : ∀ w : V → Seed n d, simulate q o U w y = shift (roll w m) (simulate q o U w t))
    (k : ℕ) (hk : 0 < k) {s a b : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hx : δ^l.length ≤ a) (hy : δ^m.length ≤ b)
    (hx' : Real.sqrt (1/(n:ℝ)) ≤ s*a) (hy' : Real.sqrt (1/(n:ℝ)) ≤ s*b) :
    (∑ u, chance u * (if different reg (simulate q o U (frozen q R w u) x)
      (simulate q o U (frozen q R w u) y) then 1 else 0)) ≤
      (2*(72*C))^(k+(l.length+m.length)) * (s*a*b) := by
  let f := fun u => if different reg (simulate q o U (frozen q R w u) x)
    (simulate q o U (frozen q R w u) y) then (1:ℝ) else 0
  let p := fun _ : V => @weight n d
  have hp : ∀ i, ∑ b, p i b = 1 := fun _ => mass host.npos host.deg
  let M := (2*(72*C))^(k+(l.length+m.length)) * (s*a*b)
  have hm0 : ∑ u : V → Seed n d, chance u * M = M := by
    rw [← sum_mul,show ∑ u : V → Seed n d, chance u = 1 from total p hp,one_mul]
  apply (resample p hp (l.toFinset ∪ m.toFinset) f).le.trans
  apply le_trans _ hm0.le
  apply sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_left _ (chance_nonneg host.npos u)
  have he (v : V → Seed n d) := freeze_arms q U o w u v l m hl' hm'
  have hrewrite (v : V → Seed n d) :
      f (splice (l.toFinset ∪ m.toFinset) v u) =
      if different reg (shift (roll v l) (simulate q o U (frozen q R w u) t))
        (shift (roll v m) (simulate q o U (frozen q R w u) t)) then (1:ℝ) else 0 := by
    unfold f
    rw [ex,ey,(he v).1,(he v).2.1,(he v).2.2]
  simp_rw [hrewrite]
  exact two_arm_bound reg _ (clean_lift q o _ U t) host l m hl hm h k hk le_rfl hs hs1 hx hy hx' hy'

end AKSChecks.Ports
end
