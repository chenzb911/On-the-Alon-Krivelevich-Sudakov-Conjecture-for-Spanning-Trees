import TiltMass
import SupportDefs

/- A spanning tree is recorded by its vertex set and its edge set.
For counting purposes we need only connectivity and the edge count. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Tilt
open Draw Paired.Seeds
variable {n : ℕ}

abbrev Tree (n : ℕ) := Finset (Fin n) × Finset (Edge n)

structure Spans (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (T : Finset (Edge n)) : Prop where
  size : T.card + 1 = S.card
  inside : ∀ e ∈ T, ∃ i ∈ S, ∃ j ∈ S, G.Adj i j ∧ e = s(i,j)
  joined : ∀ R ⊆ S, R.Nonempty → R ≠ S → ∃ i ∈ R, ∃ j ∈ S \ R, s(i,j) ∈ T

variable {G : SimpleGraph (Fin n)} {S V : Finset (Fin n)} {T : Finset (Edge n)}

theorem Spans.extend (h : Spans G S T) {x y : Fin n} (hx : x ∈ S) (hy : y ∉ S)
    (ha : G.Adj x y) : Spans G (insert y S) (insert s(x,y) T) := by
  have he : s(x,y) ∉ T := by
    intro he
    obtain ⟨i,hi,j,hj,_,hk⟩ := h.inside _ he
    rcases Sym2.eq_iff.mp hk with hk|hk
    · exact hy (hk.2.symm ▸ hj)
    · exact hy (hk.2.symm ▸ hi)
  constructor
  · rw [card_insert_of_not_mem he,card_insert_of_not_mem hy,h.size]
  · intro e hm
    rcases mem_insert.mp hm with rfl|ht
    · exact ⟨x,mem_insert_of_mem hx,y,mem_insert_self _ _,ha,rfl⟩
    obtain ⟨i,hi,j,hj,ha',hk⟩ := h.inside _ ht
    exact ⟨i,mem_insert_of_mem hi,j,mem_insert_of_mem hj,ha',hk⟩
  intro R hr hn hn'
  by_cases h₁ : (R ∩ S).Nonempty
  · by_cases h₂ : R ∩ S = S
    · have hs : S ⊆ R := fun i hi => (mem_inter.mp (show i ∈ R ∩ S by rw [h₂]; exact hi)).1
      have h₃ : y ∉ R := fun h' => hn' (Subset.antisymm hr (insert_subset h' hs))
      exact ⟨x,hs hx,y,mem_sdiff.mpr ⟨mem_insert_self _ _,h₃⟩,mem_insert_self _ _⟩
    obtain ⟨i,hi,j,hj,hij⟩ := h.joined _ inter_subset_right h₁ h₂
    obtain ⟨hs,hnot⟩ := mem_sdiff.mp hj
    exact ⟨i,(mem_inter.mp hi).1,j,mem_sdiff.mpr ⟨mem_insert_of_mem hs,
      fun hj' => hnot (mem_inter.mpr ⟨hj',hs⟩)⟩,mem_insert_of_mem hij⟩
  obtain ⟨i,hi⟩ := hn
  have hh : ∀ u ∈ R, u ∉ S := fun u hu hu' => h₁ ⟨u,mem_inter.mpr ⟨hu,hu'⟩⟩
  have he' := (mem_insert.mp (hr hi)).resolve_right (hh i hi)
  exact ⟨y,he' ▸ hi,x,mem_sdiff.mpr ⟨mem_insert_of_mem hx,fun hx' => hh x hx' hx⟩,
    by rw [Sym2.eq_swap]; exact mem_insert_self _ _⟩

theorem tree_exists (hj : Support.Joined G S) (hn : S.Nonempty) :
    ∃ T, Spans G S T := by
  have grow (m : ℕ) (V : Finset (Fin n)) (hv : V ⊆ S) (hvn : V.Nonempty)
      (hm : S.card ≤ V.card + m) (T : Finset (Edge n)) (ht : Spans G V T) :
      ∃ J, Spans G S J := by
    induction m generalizing V T with
    | zero =>
      have he := eq_of_subset_of_card_le hv (by omega)
      exact ⟨T,he ▸ ht⟩
    | succ m ih =>
      by_cases he : V = S
      · exact ⟨T,he ▸ ht⟩
      obtain ⟨x,hx,y,hy,ha⟩ := hj V hv hvn he
      obtain ⟨hy',hy''⟩ := mem_sdiff.mp hy
      exact ih _ (insert_subset hy' hv) (insert_nonempty _ _)
        (by rw [card_insert_of_not_mem hy'']; omega) _ (ht.extend hx hy'' ha)
  obtain ⟨v,hv⟩ := hn
  apply grow S.card {v} (singleton_subset_iff.mpr hv) (singleton_nonempty _) (by omega) ∅
  refine ⟨by simp,by simp,?_⟩
  intro R hr hne hne'
  exact False.elim (hne' (eq_of_subset_of_card_le hr (by simpa using card_pos.mpr hne)))

theorem sampled_tree (G : SimpleGraph (Fin n)) (w : Ω n)
    (hj : Support.Joined (unionGraph G (trim w)) S) (hn : S.Nonempty) :
    ∃ T, Spans G S T ∧ kept T w := by
  obtain ⟨T,ht⟩ := tree_exists hj hn
  refine ⟨T,⟨ht.size,?_,ht.joined⟩,?_⟩
  · intro e he
    obtain ⟨i,hi,j,hj,ha,rfl⟩ := ht.inside e he
    exact ⟨i,hi,j,hj,ha.1,rfl⟩
  intro e he
  obtain ⟨i,_,j,_,ha,rfl⟩ := ht.inside e he
  exact ha.2

end AKSChecks.Arcs.Tilt
end
