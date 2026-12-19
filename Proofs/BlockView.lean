import Starts

/- A non-root block and its children have a common non-root ancestor.
Thus equality in the finite chart is exactly equality of lifts, even
when the chart is used to compare endpoints in different children. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports
open Routes Geometry Geometry.Rooting Paired Paired.Seeds Paired.Fork Kernels
variable {V X : Type*} [DecidableEq V] [Fintype V] [DecidableEq X] [Fintype X]
  (q : Eliminate.Tree V) (U S : Finset V) {n d : ℕ} (o : Fin n)
  (a : Atlas n d) (s : View n d (horizon q) X) {x y e i : V}
local notation "Q" => tree q U

structure Suitable (B : Finset V) : Prop where
  base : B = ∅ → ∀ z z', s.atLift z = s.atLift z' ↔ a.read z = a.read z'
  lift : B ≠ ∅ → ∀ z z', clean z.2 → clean z'.2 → z.2.length ≤ horizon q →
    z'.2.length ≤ horizon q → z.1 = z'.1 → (s.atLift z = s.atLift z' ↔ z = z')
  flat : B = ∅ → (∀ x, ∑ y, s.step x y * (1/(n:ℝ)) = 1/(n:ℝ)) ∧
    ∀ x, (∑ b : Seed n d, if s.atLift (start d b.1) = x then weight b else 0) = 1/(n:ℝ)

theorem common_anchor (w : V → Seed n d) (hi : i ∈ edges q) (hx : (q.move U).Up x i) :
    (simulate q o U w x).1 = (simulate q o U w i).1 := by
  induction hx with
  | refl => rfl
  | @step v i hv hu ih =>
    have ha : v ∉ U := by
      intro h
      have he : (q.move U).parent v = (q.move U).root := if_pos h
      rw [he] at hu
      exact (mem_erase.mp hi).1 (root_up (p := q.move U) hu)
    have he : (q.move U).parent v = q.parent v := if_neg ha
    rw [simulate,dif_neg (show v ≠ q.root from hv),if_neg ha,← he]
    exact ih hi

theorem uniform_here (hS : S ⊆ edges q) (he : e ∈ edges q)
    (hs : Suitable q a s ((Q).block S e)) : UniformOK q U s e := by
  intro hu
  apply hs.flat
  rw [parent_signature q U S he,show (q.move U).parent e = q.root from if_pos hu]
  exact signature_root q U S hS

theorem comparing (r : Record V V) (hS : r.cut ⊆ edges q)
    (hs : Suitable q a s ((Q).block r.cut e)) (w : V → Seed n d)
    (hx : (Q).block r.cut e ⊆ (Q).signature r.cut x)
    (hy : (Q).block r.cut e ⊆ (Q).signature r.cut y) :
    coord q U a r e (simulate q o U w x) = coord q U a r e (simulate q o U w y) ↔
    s.atLift (simulate q o U w x) = s.atLift (simulate q o U w y) := by
  by_cases hb : (Q).block r.cut e = ∅
  · simp only [coord,if_pos hb,Sum.inl.injEq,hs.base hb]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hb
  have hx' := (up_iff q U r.cut x i).mp (hx hi)
  have hy' := (up_iff q U r.cut y i).mp (hy hi)
  have ha := (common_anchor q U o w (hS hx'.1) hx'.2).trans (common_anchor q U o w (hS hy'.1) hy'.2).symm
  have hl (z : V) : (simulate q o U w z).2.length ≤ horizon q :=
    (Nat.le_add_right _ _).trans (in_horizon q U o w z).le
  simp only [coord,if_neg hb,Sum.inr.injEq]
  exact (hs.lift hb _ _ (clean_lift q o w U x) (clean_lift q o w U y) (hl x) (hl y) ha).symm

theorem below_block (hx : x ∈ (Q).below e) :
    (Q).block S e ⊆ (Q).signature S x := by
  intro i hi
  obtain ⟨hi,hsub⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,hsub.1 hx⟩

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {δ C D : ℝ}
  (host : Host G d δ C D)

omit [DecidableEq V] in
theorem base_suitable :
    Suitable q (atlas host.reg host.npos) (baseView (cover host.reg host.npos) (horizon q)) ∅ := by
  refine ⟨fun _ _ _ => Iff.rfl,fun h => (h rfl).elim,fun _ => ⟨?_,?_⟩⟩
  · intro x
    change ∑ y, prob G d x y * (1/(n:ℝ)) = _
    rw [← sum_mul,prob_rows G host.deg host.reg,one_mul]
  · exact reset_mass host.deg

omit [DecidableEq V] in
theorem lift_suitable (B : Finset V) (hb : B ≠ ∅) :
    Suitable q (atlas host.reg host.npos)
      (liftView (cover host.reg host.npos) (start d o) (horizon q) trivial) B := by
  exact ⟨fun h => (hb h).elim,fun _ _ _ => encode_eq (cover host.reg host.npos) (start d o) trivial,fun h => (hb h).elim⟩

end AKSChecks.Ports
end
