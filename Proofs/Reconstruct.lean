import Actions

/- Recover an admissible action from a tagged step. The residual
record need not remember which two paths were exposed together. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports
open Geometry Geometry.Rooting Paired Paired.Seeds
variable {V : Type*} [DecidableEq V] [Fintype V] (q : Eliminate.Tree V) (U : Finset V)
variable {n d : ℕ} (o : Fin n) (a : Atlas n d) (F : Finset (V × V))
variable (r : Record V V) {R J s f v : Finset V} {e x : V} {γ : V → ℝ}
local notation "Q" => tree q U

omit [Fintype V] in
theorem filter_two {A B : Finset V} {g : V → V} {i j : V} (hne : i ≠ j)
    (ha : ∀ x ∈ A, g x = i) (hb : ∀ x ∈ B, g x = j) :
    (A ∪ B).filter (fun x => g x = i) = A := by
  ext x
  rw [mem_filter,mem_union]
  exact ⟨fun h => h.1.resolve_right (fun hm => hne (h.2.symm.trans (hb x hm))),
    fun h => ⟨.inl h,ha x h⟩⟩

theorem reconstruct (w : V → Seed n d) (hR : R ⊆ (Q).edges) (hc : (Q).Closed R)
    (he : e ∈ (Q).front R)
    (st : (Q).TaggedStep r.cut γ (conflicts a F (simulate q o U w)) R e J s f v)
    (hp : ∀ i ∈ J, part q r i = J.filter (fun j => (Q).moveOwner R j = i))
    (ht : ∀ i ∈ J, (i ∈ r.singles ↔ i ∈ s) ∧ (i ∈ r.forks ↔ i ∈ f) ∧
      (i ∈ r.marks ↔ i ∈ v)) :
    ∃ b, Eligible q U o a F r γ R w e b ∧ reveal q r b = J ∧
      ∀ u, (∀ i ∈ edges q \ (R \ J), u i = w i) → checkAction q U o a r b u := by
  have her := in_rest he
  have under {i y : V} (hi : i ∈ (Q).front R) (hy : y ∈ (Q).below i) :
      i ∈ (Q).path R y := mem_filter.mpr ⟨in_rest hi,hy⟩
  cases st with
  | single hg =>
    have eq := hp e (mem_singleton_self _)
    rw [filter_eq_self.mpr (by
      intro i hi
      rw [mem_singleton.mp hi]
      exact owner_front (separates q U) (inhabited_groups q U) hR he her Subset.rfl)] at eq
    exact ⟨_,.single hg ((ht e (mem_singleton_self _)).1.mpr (mem_singleton_self _))
      (by simp [(ht e (mem_singleton_self _)).2.1]) eq,
      eq,fun _ _ => trivial⟩
  | @fork c hw hg hf hb hl hu =>
    have hm := mem_union_left ((Q).path R c.right) (under he hl)
    have eq := hp e hm
    rw [filter_eq_self.mpr (by
      intro i hi
      exact (mem_union.mp hi).elim (owns_path q U hR he hl) (owns_path q U hR he hu))] at eq
    have hm' : marks q r e = {c.left,c.right} := by
      rw [marks,eq]
      ext i
      rw [mem_inter]
      refine ⟨fun h => (ht i h.1).2.2.mp h.2,fun h => ?_⟩
      have hi : i ∈ (Q).path R c.left ∪ (Q).path R c.right := by
        simp only [mem_insert,mem_singleton] at h
        rcases h with rfl | rfl
        · exact mem_union_left _ (endpoint q U hR hc her hl)
        · exact mem_union_right _ (endpoint q U hR hc her hu)
      exact ⟨hi,(ht i hi).2.2.mpr h⟩
    obtain ⟨hnear,hpr,hneq⟩ := conflict_spec a F hw
      (show EitherEnd c c.left c.right from .inl ⟨rfl,rfl⟩)
    refine ⟨_,.fork hg ((ht e hm).2.1.mpr (mem_singleton_self _)) (by simp [(ht e hm).1]) hb hl hu hnear eq hm',eq,?_⟩
    intro u h
    simp only [checkAction,hm']
    refine ⟨c.left,by simp,c.right,by simp,?_⟩
    rw [agree_path q U o c.left h subset_union_left,agree_path q U o c.right h subset_union_right]
    exact ⟨hpr,hneq.mp hf⟩
  | @target c x y hw hg hxy hy hx hb hk =>
    have hm := under he hy
    have eq := hp e hm
    rw [filter_eq_self.mpr (fun _ hi => owns_path q U hR he hy hi)] at eq
    have hseg : segment r e := by
      simp [segment,(ht e hm).1,(ht e hm).2.1]
    refine ⟨_,.target hg hseg hy hx (conflict_spec a F hw hxy).1 eq hb,eq,?_⟩
    intro u h
    simp only [checkAction,agree_path q U o y h Subset.rfl]
    exact agree_coord q U a F r hw hxy hk
  | @pair c x y i hw hg hxy hy hi hg' hx hne hb hd hk =>
    have hm := mem_union_right ((Q).path R x) (under he hy)
    have hm' := mem_union_left ((Q).path R y) (under hi hx)
    have eq := hp e hm
    have eq' := hp i hm'
    have hy' := fun j hj => owns_path q U hR he hy (i := j) hj
    have hx' := fun j hj => owns_path q U hR hi hx (i := j) hj
    rw [union_comm,filter_two hne.symm hy' hx'] at eq
    rw [filter_two hne hx' hy'] at eq'
    have hseg : segment r e := by simp [segment,(ht e hm).1,(ht e hm).2.1]
    have hseg' : segment r i := by simp [segment,(ht i hm').1,(ht i hm').2.1]
    refine ⟨_,.pair hg hg' hseg hseg' hy hi hx hne (conflict_spec a F hw hxy).1 hb
      (by rw [eq,eq']; exact hd) eq eq',by simp only [reveal,eq,eq'],?_⟩
    intro u h
    simp only [checkAction,agree_path q U o x h subset_union_left,
      agree_path q U o y h subset_union_right]
    exact agree_coord q U a F r hw hxy hk

end AKSChecks.Ports
end
