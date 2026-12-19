import Splices
import LayerCoefficient

/- A disjoint collection of connected edge sets and its union. The
subsets separated from their complements are precisely the unions
of subcollections. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest.Blocks
variable {n : ℕ} {D U V : Finset (Edges n)} {A B R F : Edges n}

def flat (D : Finset (Edges n)) : Edges n := D.biUnion id

structure Good (D : Finset (Edges n)) : Prop where
  conn : ∀ A ∈ D, full A
  sep : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint (vertices A) (vertices B)

theorem parts_good (F : Edges n) : Good (pieces F) := by
  refine ⟨?_,fun _ h _ k => vertex_disjoint h k⟩
  intro A h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact part_full hx

theorem Good.sub (h : Good D) (hu : U ⊆ D) : Good U :=
  ⟨fun A ha => h.conn A (hu ha),fun A ha B hb => h.sep A (hu ha) B (hu hb)⟩

theorem mem_flat {e : Fin n × Fin n} : e ∈ flat D ↔ ∃ A ∈ D, e ∈ A := mem_biUnion

theorem in_flat (ha : A ∈ D) : A ⊆ flat D := fun _ h => mem_flat.mpr ⟨_,ha,h⟩

theorem flat_sub (hu : U ⊆ D) : flat U ⊆ flat D :=
  biUnion_subset.mpr fun _ ha => in_flat (hu ha)

theorem vertex_sub (ha : A ⊆ B) : vertices A ⊆ vertices B :=
  union_subset_union (image_subset_image ha) (image_subset_image ha)

theorem supp (D : Finset (Edges n)) : vertices (flat D) = D.biUnion vertices := by
  ext x
  simp only [vertices,mem_image,mem_union,mem_biUnion,mem_flat]
  constructor
  · rintro (⟨e,⟨a,ha,he⟩,hx⟩|⟨e,⟨a,ha,he⟩,hx⟩)
    · exact ⟨a,ha,.inl ⟨e,he,hx⟩⟩
    · exact ⟨a,ha,.inr ⟨e,he,hx⟩⟩
  · rintro ⟨a,ha,(⟨e,he,hx⟩|⟨e,he,hx⟩)⟩
    · exact .inl ⟨e,⟨a,ha,he⟩,hx⟩
    · exact .inr ⟨e,⟨a,ha,he⟩,hx⟩

theorem flat_union (U V : Finset (Edges n)) : flat (U ∪ V) = flat U ∪ flat V := by
  ext e
  simp only [mem_flat,mem_union]
  exact ⟨fun ⟨A,h,g⟩ => h.elim (fun a => .inl ⟨A,a,g⟩) (fun b => .inr ⟨A,b,g⟩),
    fun h => h.elim (fun ⟨A,h,g⟩ => ⟨A,.inl h,g⟩) (fun ⟨B,h,g⟩ => ⟨B,.inr h,g⟩)⟩

theorem disjoint_vertices (h : Good D) (hu : U ⊆ D) (hv : V ⊆ D) (hd : Disjoint U V) :
    Disjoint (vertices (flat U)) (vertices (flat V)) := by
  rw [supp,supp]
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨A,ha,hA⟩ := mem_biUnion.mp hx
  obtain ⟨B,hb,hB⟩ := mem_biUnion.mp hy
  have hne : A ≠ B := fun eq => disjoint_left.mp hd (eq ▸ ha) hb
  exact disjoint_left.mp (h.sep A (hu ha) B (hv hb) hne) hA hB

theorem edge_sep (h : Disjoint (vertices A) (vertices B)) : Disjoint A B := by
  apply disjoint_left.mpr
  intro e he hf
  exact disjoint_left.mp h (edge_support _ _ he).1 (edge_support _ _ hf).1

theorem flat_diff (h : Good D) (hu : U ⊆ D) : flat (D \ U) = flat D \ flat U := by
  have he : flat (D \ U) ∪ flat U = flat D := by rw [← flat_union,sdiff_union_of_subset hu]
  have hd := edge_sep (disjoint_vertices h sdiff_subset hu sdiff_disjoint)
  apply Subset.antisymm
  · intro e h₁
    exact mem_sdiff.mpr ⟨flat_sub sdiff_subset h₁,disjoint_left.mp hd h₁⟩
  · intro e h₁
    obtain ⟨hh,h₂⟩ := mem_sdiff.mp h₁
    rw [← he] at hh
    exact (mem_union.mp hh).resolve_right h₂

theorem flat_inj (h : Good D) (hu : U ⊆ D) (hv : V ⊆ D) (he : flat U = flat V) : U = V := by
  have sub (X Y : Finset (Edges n)) (hx : X ⊆ D) (hy : Y ⊆ D) (eq : flat X = flat Y) : X ⊆ Y := by
    intro A ha
    obtain ⟨e,he⟩ := (h.conn A (hx ha)).1
    have hy' := in_flat ha he
    rw [eq] at hy'
    obtain ⟨B,hb,hB⟩ := mem_flat.mp hy'
    by_cases hne : A = B
    · exact hne.symm ▸ hb
    exact (disjoint_left.mp (edge_sep (h.sep A (hx ha) B (hy hb) hne)) he hB).elim
  exact Subset.antisymm (sub U V hu hv he) (sub V U hv hu he.symm)

theorem uniform_side (hsep : Disjoint (vertices A) (vertices (F \ A)))
    {x y : Fin n} (hc : connected F x y) : x ∈ vertices A ↔ y ∈ vertices A := by
  induction hc with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij
  | rel x y he =>
    by_cases h : (x,y) ∈ A
    · have hu := edge_support A (x,y) h
      exact iff_of_true hu.1 hu.2
    · have hu := edge_support (F \ A) (x,y) (mem_sdiff.mpr ⟨he,h⟩)
      exact iff_of_false (fun hx => disjoint_left.mp hsep hx hu.1)
        (fun hy => disjoint_left.mp hsep hy hu.2)

theorem push_connected (hb : B ⊆ F) {x y : Fin n} (hc : connected B x y) : connected F x y := by
  induction hc with
  | refl => exact .refl _
  | symm _ _ _ ih => exact rev ih
  | trans _ _ _ _ _ ih ij => exact via ih ij
  | rel _ _ he => exact .rel _ _ (hb he)

theorem contains_block (hsep : Disjoint (vertices A) (vertices (F \ A)))
    (hb : B ⊆ F) (hf : full B) {x : Fin n} (hx : x ∈ vertices B) (ha : x ∈ vertices A) :
    B ⊆ A := by
  intro e he
  have h₁ := push_connected hb (hf.2 x hx e.1 (edge_support _ _ he).1)
  have h₂ := (uniform_side (A := A) (F := F) hsep h₁).mp ha
  by_contra hn
  exact disjoint_left.mp hsep h₂ (edge_support (F \ A) e (mem_sdiff.mpr ⟨hb he,hn⟩)).1

theorem reassemble (h : Good D) (ha : A ⊆ flat D)
    (hsep : Disjoint (vertices A) (vertices (flat D \ A))) :
    flat (D.filter fun B => B ⊆ A) = A := by
  ext e
  constructor
  · intro he
    obtain ⟨B,hb,hB⟩ := mem_flat.mp he
    exact (mem_filter.mp hb).2 hB
  · intro he
    obtain ⟨B,hb,hB⟩ := mem_flat.mp (ha he)
    have hs := contains_block hsep (in_flat hb) (h.conn B hb)
      (edge_support _ _ hB).1 (edge_support _ _ he).1
    exact mem_flat.mpr ⟨B,mem_filter.mpr ⟨hb,hs⟩,hB⟩

end AKSChecks.Sampling.Forest.Blocks
end
