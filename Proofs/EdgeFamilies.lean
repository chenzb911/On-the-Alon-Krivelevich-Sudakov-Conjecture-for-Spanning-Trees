import Cumulants

/- Reindex the moment expansion by families of nonempty edge sets
with disjoint vertex supports. This representation has no dependent
coordinates when the part containing the root is deleted. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest
open Polymer
variable {n : ℕ} {E F A B : Edges n} {D : Finset (Finset (Fin n))} {f : ↥D → Edges n}

def edgeFamilies (F : Edges n) : Finset (Finset (Edges n)) :=
  F.powerset.powerset.filter fun U =>
    U.biUnion id = F ∧ (∀ A ∈ U, A.Nonempty) ∧
      ∀ A ∈ U, ∀ B ∈ U, A ≠ B → Disjoint (vertices A) (vertices B)

theorem family_subset {U : Finset (Edges n)} (h : U.biUnion id = F) (ha : A ∈ U) : A ⊆ F := by
  rw [← h]
  exact fun _ he => mem_biUnion.mpr ⟨A,ha,he⟩

theorem mem_edgeFamilies {U : Finset (Edges n)} :
    U ∈ edgeFamilies F ↔ U.biUnion id = F ∧ (∀ A ∈ U, A.Nonempty) ∧
      ∀ A ∈ U, ∀ B ∈ U, A ≠ B → Disjoint (vertices A) (vertices B) := by
  rw [edgeFamilies,mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨mem_powerset.mpr (fun _ ha =>
    mem_powerset.mpr (family_subset h.1 ha)),h⟩⟩

def forget (f : ↥D → Edges n) := univ.image f

theorem forget_join (f : ↥D → Edges n) : (forget f).biUnion id = joined f := by
  ext e
  simp only [forget,joined,mem_biUnion,mem_image,mem_univ,id_eq,true_and]
  constructor
  · rintro ⟨A,⟨i,rfl⟩,he⟩
    exact ⟨i,he⟩
  · rintro ⟨i,he⟩
    exact ⟨f i,⟨i,rfl⟩,he⟩

theorem forget_inj (hf : f ∈ assignments E D) : Function.Injective f := by
  intro i j he
  exact Subtype.ext ((parts hf i).2.symm.trans ((congrArg vertices he).trans (parts hf j).2))

theorem recover_supports (hf : f ∈ assignments E D) : (forget f).image vertices = D := by
  ext S
  simp only [forget,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    rw [(parts hf i).2]
    exact i.property
  · intro hs
    exact ⟨_,⟨⟨_,hs⟩,rfl⟩,(parts hf ⟨_,hs⟩).2⟩

theorem forget_mem (hd : D ∈ families univ) (hf : f ∈ assignments E D) (hj : joined f = F) :
    forget f ∈ edgeFamilies F := by
  refine mem_edgeFamilies.mpr ⟨(forget_join f).trans hj,?_,?_⟩
  · intro _ h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact nonempty_piece hd hf i
  · intro A ha B hb hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    rw [(parts hf i).2,(parts hf j).2]
    exact (mem_fam.mp hd).2.2 _ i.property _ j.property (fun h => hn (congrArg f (Subtype.ext h)))

theorem forget_surj (hF : F ⊆ E) {U : Finset (Edges n)} (hu : U ∈ edgeFamilies F) :
    ∃ D ∈ families univ, ∃ f ∈ assignments E D, joined f = F ∧ forget f = U := by
  obtain ⟨hj,hne,hdis⟩ := mem_edgeFamilies.mp hu
  let D := U.image vertices
  have hi (A : Edges n) (ha : A ∈ U) (B : Edges n) (hb : B ∈ U) (he : vertices A = vertices B) :
      A = B := by
    by_contra h
    obtain ⟨v,hv⟩ := support_nonempty (hne A ha)
    exact disjoint_left.mp (hdis A ha B hb h) hv (he ▸ hv)
  have hd : D ∈ families univ := by
    refine mem_fam.mpr ⟨fun _ _ => subset_univ _,?_,?_⟩
    · intro S hs
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hs
      exact support_nonempty (hne A ha)
    · intro S hs T ht hn
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hs
      obtain ⟨B,hb,rfl⟩ := mem_image.mp ht
      exact hdis _ ha _ hb (fun e => hn (congrArg vertices e))
  choose f hf he using fun i : ↥D => mem_image.mp i.property
  have hm : f ∈ assignments E D := Fintype.mem_piFinset.mpr fun i =>
    mem_filter.mpr ⟨mem_powerset.mpr ((family_subset hj (hf i)).trans hF),he i⟩
  have eq : forget f = U := by
    ext A
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact hf i
    · intro ha
      let i : ↥D := ⟨vertices A,mem_image_of_mem _ ha⟩
      exact mem_image.mpr ⟨i,mem_univ _,hi _ (hf i) _ ha (he i)⟩
  refine ⟨D,hd,f,hm,?_,eq⟩
  rw [← forget_join,eq,hj]

theorem edge_partition (K : Edges n → ℂ) (hF : F ⊆ E) :
    partitionSum E K F = ∑ U ∈ edgeFamilies F, ∏ A ∈ U, K A := by
  unfold partitionSum
  simp_rw [← sum_filter]
  rw [sum_sigma']
  apply sum_bij (fun u _ => forget u.2)
  · rintro ⟨D,f⟩ h
    obtain ⟨hd,hf⟩ := mem_sigma.mp h
    exact forget_mem hd (mem_filter.mp hf).1 (mem_filter.mp hf).2
  · rintro ⟨D,f⟩ h ⟨D',g⟩ h' eq
    have hf : f ∈ assignments E D := (mem_filter.mp (mem_sigma.mp h).2).1
    have hg : g ∈ assignments E D' := (mem_filter.mp (mem_sigma.mp h').2).1
    have he : D = D' := (recover_supports hf).symm.trans
      ((congrArg (fun U => U.image vertices) eq).trans (recover_supports hg))
    subst D'
    change forget f = forget g at eq
    suffices f = g by rw [this]
    funext i
    have hx : f i ∈ forget g := eq ▸ mem_image_of_mem f (mem_univ i)
    obtain ⟨j,_,hji⟩ := mem_image.mp hx
    have hj : j = i := Subtype.ext ((parts hg j).2.symm.trans
      ((congrArg vertices hji).trans (parts hf i).2))
    exact hji.symm.trans (congrArg g hj)
  · intro U hu
    obtain ⟨D,hd,f,hf,hj,eq⟩ := forget_surj hF hu
    exact ⟨⟨D,f⟩,mem_sigma.mpr ⟨hd,mem_filter.mpr ⟨hf,hj⟩⟩,eq⟩
  · rintro ⟨D,f⟩ h
    have hf : f ∈ assignments E D := (mem_filter.mp (mem_sigma.mp h).2).1
    exact (prod_image (f := K) (forget_inj hf).injOn).symm

end AKSChecks.Sampling.Forest
end
