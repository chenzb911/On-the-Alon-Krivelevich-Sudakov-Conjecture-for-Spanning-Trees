import Residual
import Cylinder

/- An exposed target is indexed by its coordinate, not its vertex.
A fork is indexed by its start: the record already stores its two
unordered endpoint marks. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports
open Geometry Geometry.Rooting Paired Paired.Seeds
variable {V : Type*} [DecidableEq V] [Fintype V] (q : Eliminate.Tree V) (U : Finset V)
variable {n d : ℕ} (o : Fin n) (a : Atlas n d) (F : Finset (V × V))
variable (r : Record V V) {R J : Finset V} {e x : V}
local notation "Q" => tree q U

abbrev Coord (n d : ℕ) := Fin n ⊕ Lift n d
inductive Action (V : Type*) (n d : ℕ)
  | single (e : V)
  | fork (e : V)
  | target (e y : V) (label : Coord n d)
  | pair (e y f x : V)

def reveal : Action V n d → Finset V
  | .single e => part q r e
  | .fork e => part q r e
  | .target e _ _ => part q r e
  | .pair e _ f _ => part q r f ∪ part q r e

def coord (e : V) (z : Lift n d) : Coord n d :=
  if (Q).block r.cut e = ∅ then .inl (a.read z) else .inr z

def marks (e : V) := part q r e ∩ r.marks

def checkAction (b : Action V n d) (w : V → Seed n d) : Prop :=
  let z := simulate q o U w
  match b with
  | .single _ => True
  | .fork e => ∃ x ∈ marks q r e, ∃ y ∈ marks q r e, a.read (z x) = a.read (z y) ∧ z x ≠ z y
  | .target e y l => coord q U a r e (z y) = l
  | .pair e y _ x => coord q U a r e (z y) = coord q U a r e (z x)

def near (x y : V) := (x,y) ∈ F ∨ (y,x) ∈ F
def segment (r : Record V V) (e : V) := e ∉ r.singles ∧ e ∉ r.forks

inductive Eligible (γ : V → ℝ) (R : Finset V) (w : V → Seed n d) (e : V) : Action V n d → Prop
  | single (hg : γ e = 1) (h : e ∈ r.singles) (hn : e ∉ r.forks) (hp : part q r e = {e}) : Eligible γ R w e (.single e)
  | fork {x y} (hg : γ e < 1) (h : e ∈ r.forks) (hs : e ∉ r.singles) (hb : (Q).block r.cut e = ∅)
      (hx : x ∈ (Q).below e) (hy : y ∈ (Q).below e) (hn : near F x y)
      (hp : part q r e = (Q).path R x ∪ (Q).path R y) (hm : marks q r e = {x,y}) :
      Eligible γ R w e (.fork e)
  | target {x y} (hg : γ e < 1) (h : segment r e) (hy : y ∈ (Q).below e) (hx : x ∈ (Q).known R)
      (hn : near F x y) (hp : part q r e = (Q).path R y)
      (hb : (Q).signature r.cut x = (Q).block r.cut e ∨
        ∃ i ∈ r.cut, (Q).signature r.cut x = insert i ((Q).block r.cut e)) :
      Eligible γ R w e (.target e y (coord q U a r e (simulate q o U w x)))
  | pair {x y f} (hg : γ e < 1) (hg' : γ f < 1) (h : segment r e) (h' : segment r f) (hy : y ∈ (Q).below e)
      (hf : f ∈ (Q).front R) (hx : x ∈ (Q).below f) (hne : f ≠ e) (hn : near F x y)
      (hb : (Q).block r.cut f = (Q).block r.cut e) (hd : Disjoint (part q r f) (part q r e))
      (hp : part q r e = (Q).path R y) (hp' : part q r f = (Q).path R x) :
      Eligible γ R w e (.pair e y f x)

theorem agree_label (w u : V → Seed n d) (x : V)
    (h : ∀ i ∈ edges q, x ∈ (Q).below i → u i = w i) :
    simulate q o U u x = simulate q o U w x := by
  induction x using (measure q.depth).wf.induction with
  | h x ih =>
    rw [simulate.eq_def q o U u x,simulate.eq_def q o U w x]
    split
    · rfl
    next hx =>
      rw [h x (mem_erase.mpr ⟨hx,mem_univ _⟩) (contains q U x)]
      split
      · rfl
      next hu =>
        rw [ih _ (q.up _ hx) (fun i hi hb => h i hi ((q.move U).mem_group.mpr
          (.step hx (by simpa only [Eliminate.Tree.move,if_neg hu] using
            (show (q.move U).Up (q.parent x) i from (q.move U).mem_group.mp hb)))) )]

theorem agree_path {w u : V → Seed n d} (x : V)
    (h : ∀ i ∈ edges q \ (R \ J), u i = w i) (hp : (Q).path R x ⊆ J) :
    simulate q o U u x = simulate q o U w x := by
  apply agree_label
  intro i hi hx
  exact h i (mem_sdiff.mpr ⟨hi,fun hr => (mem_sdiff.mp hr).2
    (hp (mem_filter.mpr ⟨(mem_sdiff.mp hr).1,hx⟩))⟩)

omit [Fintype V] [DecidableEq V] in
theorem conflict_spec {z : V → Lift n d} {c : Conflict V} {y : V}
    (hw : c ∈ conflicts a F z) (he : EitherEnd c x y) :
    near F x y ∧ a.read (z x) = a.read (z y) ∧ (c.fork = true ↔ z x ≠ z y) := by
  obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hw
  obtain ⟨hf,ha⟩ := mem_filter.mp h
  simp only [EitherEnd,conflict] at he
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨.inl hf,ha,decide_eq_true_iff⟩
  · exact ⟨.inr hf,ha.symm,(decide_eq_true_iff).trans ne_comm⟩

theorem agree_coord {z : V → Lift n d} {c : Conflict V} {y : V}
    (hw : c ∈ conflicts a F z) (he : EitherEnd c x y) (hc : c.fork = true → (Q).block r.cut e = ∅) :
    coord q U a r e (z y) = coord q U a r e (z x) := by
  obtain ⟨_,ha,hf⟩ := conflict_spec a F hw he
  by_cases hb : (Q).block r.cut e = ∅
  · simp only [coord,if_pos hb,ha]
  have hxy : z x = z y := by_contra fun ht => hb (hc (hf.mpr ht))
  rw [hxy]

theorem owns_path (hR : R ⊆ (Q).edges) (he : e ∈ (Q).front R)
    (hx : x ∈ (Q).below e) {i : V} (hi : i ∈ (Q).path R x) :
    (Q).moveOwner R i = e :=
  owner_front (separates q U) (inhabited_groups q U) hR he (mem_filter.mp hi).1 (path_order hR he hx hi)

end AKSChecks.Ports
end
