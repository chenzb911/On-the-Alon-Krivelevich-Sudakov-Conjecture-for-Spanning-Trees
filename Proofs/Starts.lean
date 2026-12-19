import Views

/- A frontier segment contains one incoming edge and a local tail.
The start is distributed according to the transition at the known
parent, or the reset law if the edge was reattached to the root. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports
open Geometry Geometry.Rooting Paired Paired.Seeds Paired.Fork Routes Kernels
variable {V : Type*} [DecidableEq V] [Fintype V] (q : Eliminate.Tree V) (U : Finset V)
variable {R : Finset V} {e x : V} {n d : ℕ} (o : Fin n)
local notation "Q" => tree q U

theorem frontier_path (hR : R ⊆ edges q) (he : e ∈ (Q).front R) :
    (Q).path R e = {e} := by
  ext i
  rw [mem_singleton]
  refine ⟨fun hi => ?_,fun h => h.symm ▸ mem_filter.mpr ⟨in_rest he,contains q U _⟩⟩
  exact separates q U (hR (mem_filter.mp hi).1) (hR (in_rest he)) (Subset.antisymm
    (path_order hR he (contains q U _) hi) ((q.move U).nested ((q.move U).mem_group.mp
      (mem_filter.mp hi).2)))

theorem parent_known (hR : R ⊆ edges q) (he : e ∈ (Q).front R) :
    (q.move U).parent e ∈ (Q).known R := by
  simp only [known,mem_filter,mem_univ,true_and]
  intro i hi hm
  have hv : e ≠ (q.move U).root := (mem_erase.mp (hR (in_rest he))).1
  have h : i ∈ (Q).path R e :=
    mem_filter.mpr ⟨hi,(q.move U).mem_group.mpr (.step hv ((q.move U).mem_group.mp hm))⟩
  rw [frontier_path q U hR he,mem_singleton] at h
  subst i
  exact not_lt_of_ge ((q.move U).lower ((q.move U).mem_group.mp hm)) ((q.move U).up e hv)

theorem parent_fixed (hR : R ⊆ edges q) (he : e ∈ (Q).front R) (w u : V → Seed n d) :
    simulate q o U (frozen q R w u) ((q.move U).parent e) =
      simulate q o U w ((q.move U).parent e) := by
  have hk := parent_known q U hR he
  simp only [known,mem_filter] at hk
  apply agree_label
  intro i hi hm
  exact if_pos (mem_sdiff.mpr ⟨hi,fun h => hk.2 i h hm⟩)

variable {X : Type*} [Fintype X] [DecidableEq X] (s : View n d (horizon q) X)
def sourceLaw (w : V → Seed n d) (e : V) : X → ℝ :=
  if e ∈ U then fun _ => 1/(n:ℝ) else point (s.atLift (simulate q o U w ((q.move U).parent e)))

def UniformOK (e : V) : Prop :=
  e ∈ U → (∀ x, ∑ y, s.step x y * (1/(n:ℝ)) = 1/(n:ℝ)) ∧
    ∀ x, (∑ b : Seed n d, if s.atLift (start d b.1) = x then weight b else 0) = 1/(n:ℝ)

theorem first_step (hR : R ⊆ edges q) (he : e ∈ (Q).front R) (w u : V → Seed n d) :
    simulate q o U (frozen q R w u) e =
    if e ∈ U then start d (u e).1 else jump (simulate q o U w ((q.move U).parent e)) (u e).2 := by
  have hv := (mem_erase.mp (hR (in_rest he))).1
  have hfree : frozen q R w u e = u e := if_neg (fun h => (mem_sdiff.mp h).2 (in_rest he))
  rw [simulate,dif_neg hv,hfree]
  split
  · rfl
  next hu =>
    have hp : (q.move U).parent e = q.parent e := if_neg hu
    rw [← hp,parent_fixed q U o hR he]

theorem first_law (hn : 0 < n) (hd : 0 < d) (hR : R ⊆ edges q)
    (he : e ∈ (Q).front R) (hw : UniformOK q U s e) (w : V → Seed n d) :
    lawOf (fun u => s.atLift (simulate q o U (frozen q R w u) e)) =
    op s.step (sourceLaw q U o s w e) := by
  funext x
  let z := simulate q o U w ((q.move U).parent e)
  let p := fun _ : V => @weight n d
  let f := fun b : Seed n d => if s.atLift (if e ∈ U then start d b.1 else jump z b.2) = x then (1:ℝ) else 0
  simp only [lawOf,law,first_step q U o hR he]
  apply Eq.trans (marginal p (fun _ => mass hn hd) e f)
  by_cases hu : e ∈ U
  · simp only [p,f,if_pos hu,mul_ite_zero,mul_one,(hw hu).2,op,sourceLaw,(hw hu).1]
  have hl : z.2.length < horizon q :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (in_horizon q U o w _)
  have hc : clean z.2 := clean_lift q o w U _
  simp only [p,f,if_neg hu,mul_ite_zero,mul_one,s.law _ hc hl,op,sourceLaw,point]
  simp [mul_ite_zero,z]

theorem endpoint_law (hn : 0 < n) (hd : 0 < d) (hR : R ⊆ edges q)
    (hc : (Q).Closed R) (he : e ∈ (Q).front R) (hx : x ∈ (Q).below e)
    (hw : UniformOK q U s e) (w : V → Seed n d) :
    lawOf (fun u => s.atLift (simulate q o U (frozen q R w u) x)) =
    iter s.step (sourceLaw q U o s w e) ((Q).path R x).card := by
  obtain ⟨l,hl,heq,hend⟩ := tail_list (d := d) q U o hR hc (in_rest he) ((q.move U).mem_group.mp hx)
  rw [frontier_path q U hR he] at heq
  let z := fun u => simulate q o U (frozen q R w u) e
  have hind (i : V) (hi : i ∈ l) (u : V → Seed n d) (b : Seed n d) :
      z (Function.update u i b) = z u := by
    have hn' := List.mem_toFinset.mpr hi
    rw [heq] at hn'
    have hie : e ≠ i := fun h => (mem_sdiff.mp hn').2 (mem_singleton.mpr h.symm)
    simp only [z,first_step q U o hR he,Function.update_of_ne hie]
  have hlen : l.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hl]
    exact card_le_univ _
  have hz (u : V → Seed n d) : clean (z u).2 ∧ (z u).2.length + l.length ≤ horizon q :=
    ⟨clean_lift q o _ U _,(Nat.add_le_add_left hlen _).trans (in_horizon q U o _ _).le⟩
  have same (u : V → Seed n d) : simulate q o U (frozen q R w u) x = itinerary u (z u) l := by
    have hh : roll (frozen q R w u) l = roll u l := by
      apply roll_agree
      intro i hi
      have hm := List.mem_toFinset.mpr hi
      rw [heq] at hm
      exact if_neg (fun h => (mem_sdiff.mp h).2 (mem_filter.mp (mem_sdiff.mp hm).1).1)
    rw [hend,hh]; rfl
  have hcard : ((Q).path R x).card = l.length + 1 := by
    rw [← List.toFinset_card_of_nodup hl,heq,card_sdiff (singleton_subset_iff.mpr
      (show e ∈ (Q).path R x from mem_filter.mpr ⟨in_rest he,hx⟩)),card_singleton]
    have hn' := card_pos.mpr (show ((Q).path R x).Nonempty from ⟨e,mem_filter.mpr ⟨in_rest he,hx⟩⟩)
    omega
  simp only [same,itinerary_law s hn hd l hl z hz hind,hcard]
  unfold z
  rw [first_law q U o s hn hd hR he hw]
  generalize sourceLaw q U o s w e = μ
  generalize l.length = k
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (op s.step) ih

end AKSChecks.Ports
end
