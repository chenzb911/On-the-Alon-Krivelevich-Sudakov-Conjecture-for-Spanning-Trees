import WholeBlock
import SampleReduction

/- The one-component member of the expansion, including the change
of summation from injective functions to legal labelings. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest
open Trees Messages
variable {n k : ℕ} {E F : Edges n} {T G : SimpleGraph (Fin n)}
  [DecidableRel T.Adj] [DecidableRel G.Adj]

theorem symmetric_W (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) (i j : Fin n) :
    W G k i j = W G k j i := by
  have h : G.Adj i j ↔ G.Adj j i := ⟨fun a => a.symm,fun a => a.symm⟩
  simp only [W,SimpleGraph.adjMatrix_apply,h,eq_comm (a := i) (b := j)]

theorem one_term (tree : T.IsTree) (hF : F ⊆ edges T) (hf : full F)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    geometricTerm G k F (∑ ι, injWeight G k F ι) := by
  obtain ⟨r,hr⟩ := support_nonempty hf.1
  obtain ⟨q,v,hn,hi,ho,he⟩ := parents tree hF hf hr
  let a : IntervalTree ↥(vertices F) ↥F := {
    q := q
    lo := fun _ => 0
    width := fun _ => 0
    mark := fun _ => false
    inc := fun _ => 0
    vertex := v
    nonroot := hn
    inj := hi
    onto := ho
    incoming := by simp
    above := by simp }
  let p := fun t : ↥(vertices F) × ℤ => t.1.val
  have hocc (x : ↥(vertices F)) (j : ℤ) : (x,j) ∈ occurrences a ↔ j = 0 := by
    rw [occurs]
    simp [a,le_antisymm_iff,and_comm]
  have hp : QuotientMap a p := by
    refine ⟨⟨fun t _ => t.1.property,?_,?_⟩,he⟩
    · rintro ⟨x,i⟩ hx ⟨y,j⟩ hy h
      exact Prod.ext (Subtype.ext h) (((hocc _ _).mp hx).trans ((hocc _ _).mp hy).symm)
    · exact fun i h => ⟨(⟨i,h⟩,0),(hocc _ _).mpr rfl,rfl⟩
  refine ⟨_,inferInstance,inferInstance,a,p,hp,?_⟩
  have legal (f : ↥(vertices F) → Fin n) : a.layout.Legal f ↔ Function.Injective f := by
    constructor
    · intro h x y
      exact h x y (.inl (by simp [IntervalTree.layout,a]))
    · exact fun h _ _ _ eq => h eq
  rw [Layout.legalSum,← sum_filter]
  apply sum_bij (fun (ι : ↥(vertices F) ↪ Fin n) _ => (ι : ↥(vertices F) → Fin n))
  · exact fun ι _ => mem_filter.mpr ⟨mem_univ _,(legal _).mpr ι.injective⟩
  · exact fun _ _ _ _ h => Function.Embedding.ext (congrFun h)
  · exact fun f h => ⟨⟨f,(legal _).mp (mem_filter.mp h).2⟩,mem_univ _,rfl⟩
  · intro ι _
    rw [injWeight,attach_eq_univ]
    apply prod_congr rfl
    intro e _
    change W G k (ι (fstV e)) (ι (sndV e)) = W G k (ι (q.parent (v e))) (ι (v e))
    rcases Sym2.eq_iff.mp (he e) with hh|hh
    · rw [show q.parent (v e) = fstV e from Subtype.ext hh.1,
        show v e = sndV e from Subtype.ext hh.2]
    · rw [show q.parent (v e) = sndV e from Subtype.ext hh.1,
        show v e = fstV e from Subtype.ext hh.2]
      exact symmetric_W _ _ _ _

def GeometricExpansion (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) (F : Edges n)
    (K : ℂ) : Prop :=
  ∃ R ∈ pieces F, ∃ (s : Finset (Choices F R)) (z : Choices F R → ℂ),
    (∀ i ∈ s, geometricTerm G k F (z i)) ∧
    K = (-1:ℂ)^((pieces F).card-1) / (n:ℂ)^(pieces F).card * ∑ i ∈ s, z i

theorem specialize {K : ℂ} (h : GeometricExpansion G k F K) (ρ : ℝ) : Represents G k ρ F K := by
  obtain ⟨R,hr,s,z,hz,he⟩ := h
  exact ⟨R,hr,s,z,fun i hi => geometric_term (hz i hi) ρ,he⟩

theorem one_witness (tree : T.IsTree) (hF : F ⊆ edges T) (hf : full F)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) (E : Edges n) :
    GeometricExpansion G k F (cumulant E (moment G k) F) := by
  let i : Choices F F := fun a => by
    have h := a.property
    have hh := (mem_erase.mp h)
    exact (hh.1 (mem_singleton.mp (show a.val ∈ ({F} : Finset _) from (single hf) ▸ hh.2))).elim
  refine ⟨F,by rw [single hf]; simp,{i},fun _ => ∑ ι, injWeight G k F ι,
    fun _ _ => one_term tree hF hf G k,?_⟩
  have hn : 0 < n := by obtain ⟨x⟩ := tree.isConnected.nonempty; exact Nat.zero_lt_of_lt x.isLt
  rw [full_cumulant _ _ hf,moment,full_size tree hF hf,single hf,card_singleton,sum_singleton,
    pow_succ,Nat.sub_self,pow_zero,pow_one]
  field_simp
  exact mul_div_mul_left _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne'))

end AKSChecks.Sampling.Forest
end
