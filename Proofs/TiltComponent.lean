import TiltTree
import CountCuts

/- Count rooted tree witnesses by isolating one component in an
auxiliary independent sample. Distinct witnesses at one root give
disjoint events. This yields one factor of q per tree edge. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Tilt
open Draw Paired.Seeds
variable {n : ℕ}

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def incident (S : Finset (Fin n)) := S.biUnion (star G)
def exactTree (t : Tree n) (w : Ω n) :=
  ∀ e ∈ incident G t.1, (w e = 1 ↔ e ∈ t.2)

def trees (m : ℕ) := univ.filter fun t : Tree n => t.1.card = m ∧ Spans G t.1 t.2

variable {G} {t u : Tree n} {w : Ω n} {q : ℝ}

theorem incident_mem {i j : Fin n} {S : Finset (Fin n)} (hi : i ∈ S) (h : G.Adj i j) :
    s(i,j) ∈ incident G S :=
  mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨j,(G.mem_neighborFinset i j).mpr h,rfl⟩⟩

theorem Spans.sub {S : Finset (Fin n)} {T : Finset (Edge n)} (h : Spans G S T) :
    T ⊆ incident G S := by
  intro e he
  obtain ⟨i,hi,j,_,ha,rfl⟩ := h.inside e he
  exact incident_mem hi ha

theorem contained (ht : Spans G t.1 t.2) (hu : Spans G u.1 u.2)
    (et : exactTree G t w) (eu : exactTree G u w) (hn : (t.1 ∩ u.1).Nonempty) :
    t.1 ⊆ u.1 := by
  by_contra h
  obtain ⟨i,hi,j,hj,he⟩ := ht.joined _ inter_subset_left hn
    (fun hh => h (by rw [← hh]; exact inter_subset_right))
  have hw := (et _ (ht.sub he)).mpr he
  obtain ⟨x,_,y,_,ha,heq⟩ := ht.inside _ he
  have ha' : G.Adj i j := by
    rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ha
    · exact ha.symm
  have he' := (eu _ (incident_mem (mem_inter.mp hi).2 ha')).mp hw
  obtain ⟨a,ha,b,hb,_,hh⟩ := hu.inside _ he'
  obtain ⟨hj₁,hj₂⟩ := mem_sdiff.mp hj
  apply hj₂
  refine mem_inter.mpr ⟨hj₁,?_⟩
  rcases Sym2.eq_iff.mp hh with h'|h'
  · exact h'.2.symm ▸ hb
  · exact h'.2.symm ▸ ha

theorem unique_tree (ht : Spans G t.1 t.2) (hu : Spans G u.1 u.2)
    (et : exactTree G t w) (eu : exactTree G u w) {v : Fin n}
    (hv : v ∈ t.1) (hv' : v ∈ u.1) : t = u := by
  have he := Subset.antisymm (contained ht hu et eu ⟨v,mem_inter.mpr ⟨hv,hv'⟩⟩)
    (contained hu ht eu et ⟨v,mem_inter.mpr ⟨hv',hv⟩⟩)
  apply Prod.ext he
  apply Subset.antisymm
  · intro i hi
    exact (eu i (by rw [← he]; exact ht.sub hi)).mp ((et i (ht.sub hi)).mpr hi)
  · intro i hi
    exact (et i (by rw [he]; exact hu.sub hi)).mp ((eu i (hu.sub hi)).mpr hi)

theorem exact_mass (ht : Spans G t.1 t.2) (p : ℝ) :
    avg p (fun w => if exactTree G t w then 1 else 0) =
      p^t.2.card * (1-p)^(incident G t.1 \ t.2).card := by
  let f := fun (i : Edge n) (b : Fin 5) => if (b = 1 ↔ i ∈ t.2) then (1:ℝ) else 0
  have hf (i : Edge n) : ∑ b, Draw.dist p i b * f i b = if i ∈ t.2 then p else 1-p := by
    by_cases h : i ∈ t.2 <;> norm_num [Draw.dist,f,h,Fin.sum_univ_succ,show (2:Fin 5) ≠ 1 by decide,
      show (2:Fin 4).succ ≠ 1 by decide,show (2:Fin 3).succ.succ ≠ 1 by decide]
    ring
  have he (w : Ω n) : (if exactTree G t w then (1:ℝ) else 0) =
      ∏ i ∈ incident G t.1, f i (w i) := by
    unfold f
    rw [prod_ite_zero,prod_const,one_pow]
    by_cases h : exactTree G t w <;> simp only [exactTree] at h ⊢ <;> simp [h]
  unfold avg
  simp_rw [he]
  rw [mixed]
  simp_rw [hf]
  rw [← prod_sdiff ht.sub,mul_comm]
  congr 1
  · rw [← prod_const]; exact prod_congr rfl fun _ hi => if_pos hi
  · rw [← prod_const]; exact prod_congr rfl fun _ hi => if_neg (mem_sdiff.mp hi).2

end AKSChecks.Arcs.Tilt
end
