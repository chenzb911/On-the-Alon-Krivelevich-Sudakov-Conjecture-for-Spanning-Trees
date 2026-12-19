import BlockIntegral

/- Global injectivity is exactly injectivity within blocks plus
independence in the conflict graph of their images. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest.Blocks
variable {n : ℕ} {D S U : Finset (Edges n)} {A R : Edges n} {f g : Fin n → Fin n}

def maps (f : Fin n → Fin n) (A : Edges n) := (vertices A).image f
def each (D : Finset (Edges n)) (f : Fin n → Fin n) := ∀ A ∈ D, Set.InjOn f ↑(vertices A)
def gate (D : Finset (Edges n)) (f : Fin n → Fin n) : ℂ := if each D f then 1 else 0
def linked (R : Edges n) (U : Finset (Edges n)) (f : Fin n → Fin n) : ℂ :=
  gate (insert R U) f * Layers.weight (Layers.clash (maps f)) {R} U

theorem gate_union (D S : Finset (Edges n)) (f : Fin n → Fin n) :
    gate (D ∪ S) f = gate D f * gate S f := by
  have he : each (D ∪ S) f ↔ each D f ∧ each S f := by
    simp only [each,forall_mem_union]
  by_cases h : each D f <;> by_cases g : each S f <;> simp [gate,he,h,g]

theorem no_clash (h : Good D) (f : Fin n → Fin n) :
    Set.InjOn f ↑(vertices (flat D)) ↔ each D f ∧ Layers.independent (Layers.clash (maps f)) D := by
  rw [Layers.disjoint_iff]
  constructor
  · intro hi
    refine ⟨fun _ ha => hi.mono (fun _ hx => vertex_sub (in_flat ha) hx),?_⟩
    intro A ha B hb hn
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,he⟩ := mem_image.mp hz'
    have hyx := hi (vertex_sub (in_flat hb) hy) (vertex_sub (in_flat ha) hx) he
    exact disjoint_left.mp (h.sep A ha B hb hn) hx (hyx ▸ hy)
  · rintro ⟨hi,hd⟩ x hx y hy he
    rw [supp] at hx hy
    obtain ⟨A,ha,hx⟩ := mem_biUnion.mp hx
    obtain ⟨B,hb,hy⟩ := mem_biUnion.mp hy
    by_cases hn : A = B
    · subst B
      exact hi _ ha hx hy he
    · exact (disjoint_left.mp (hd ha hb hn) (mem_image_of_mem _ hx)
        (mem_image.mpr ⟨y,hy,he.symm⟩)).elim

theorem inj_eq (h : Good D) (f : Fin n → Fin n) :
    injTest (flat D) f = gate D f * Layers.moment (Layers.clash (maps f)) D := by
  unfold injTest gate Layers.moment
  simp only [no_clash h]
  split_ifs <;> norm_num
  all_goals tauto

theorem gate_local (D : Finset (Edges n)) : Local (flat D) (gate D) := by
  intro f g h
  have he : each D f ↔ each D g := forall_congr' fun _ => forall_congr' fun ha =>
    Set.EqOn.injOn_iff (fun _ hx => h (vertex_sub (in_flat ha) hx))
  simp only [gate,he]

theorem moment_local (D : Finset (Edges n)) :
    Local (flat D) (fun f => Layers.moment (Layers.clash (maps f)) D) := by
  intro f g h
  have he (A : Edges n) (ha : A ∈ D) : maps f A = maps g A :=
    image_congr (fun _ hx => h (vertex_sub (in_flat ha) hx))
  have hi : Layers.independent (Layers.clash (maps f)) D ↔
      Layers.independent (Layers.clash (maps g)) D := by
    unfold Layers.independent Layers.clash
    exact forall_congr' fun A => forall_congr' fun ha => forall_congr' fun B =>
      forall_congr' fun hb => by rw [he A ha,he B hb]
  simp only [Layers.moment,hi]

theorem inj_local (F : Edges n) : Local F (injTest F) := by
  intro f g h
  simp only [injTest,h.injOn_iff]

theorem linked_local (R : Edges n) (S : Finset (Edges n)) :
    Local (flat (insert R S)) (linked R S) := by
  intro f g he
  have hm (U : Finset (Edges n)) (hu : U ⊆ insert R S) :
      Layers.moment (Layers.clash (maps f)) U = Layers.moment (Layers.clash (maps g)) U :=
    moment_local U f g (fun _ hx => he (vertex_sub (flat_sub hu) hx))
  have hcon : Layers.Contributes (Layers.clash (maps g)) R S (Layers.weight (Layers.clash (maps f)) {R}) := by
    intro U hu
    rw [← hm _ (insert_subset_insert R hu),← Layers.rooted (Layers.clash_symm _) (Layers.clash_irrefl _)]
    apply sum_congr rfl
    intro X _
    rw [hm _ (sdiff_subset.trans (hu.trans (subset_insert _ _)))]
  exact congrArg₂ (· * ·) (gate_local _ _ _ he)
    (Layers.unique (Layers.clash_symm _) (Layers.clash_irrefl _) hcon S Subset.rfl)

theorem test_convolution (h : Good (insert R S)) (f : Fin n → Fin n) :
    ∑ U ∈ S.powerset, linked R U f * injTest (flat (S \ U)) f =
      injTest (flat (insert R S)) f := by
  rw [inj_eq h,← Layers.rooted (Layers.clash_symm _) (Layers.clash_irrefl _),mul_sum]
  apply sum_congr rfl
  intro U hu
  have hs : S \ U ⊆ insert R S := sdiff_subset.trans (subset_insert _ _)
  have he : insert R U ∪ (S \ U) = insert R S := by
    rw [insert_union,union_sdiff_of_subset (mem_powerset.mp hu)]
  have heq := gate_union (insert R U) (S \ U) f
  rw [he] at heq
  rw [linked,inj_eq (h.sub hs),heq]
  exact mul_mul_mul_comm _ _ _ _

end AKSChecks.Sampling.Forest.Blocks
end
