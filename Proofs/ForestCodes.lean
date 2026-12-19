import ForestParts
import Witness

/- A possible witness specifies a vertex of each nonroot component
and a partner anywhere in the forest. No compatibility is needed
for the upper bound. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest
variable {n : ℕ} {F R : Edges n}

abbrev Choices (F R : Edges n) :=
  ∀ a : ↥((pieces F).erase R), ↥(vertices a.val) × ↥(vertices F)

theorem total_size (F : Edges n) :
    ∑ A ∈ pieces F, (vertices A).card = (vertices F).card := by
  rw [← card_biUnion, support_union]
  exact fun _ ha _ hb h => vertex_disjoint ha hb h

theorem vertex_bound (F : Edges n) : (vertices F).card ≤ 2 * F.card := by
  unfold vertices
  apply (card_union_le _ _).trans
  have h1 := card_image_le (s := F) (f := Prod.fst)
  have h2 := card_image_le (s := F) (f := Prod.snd)
  omega

def growth := (2 * Real.exp 1)^2

theorem choices_bound (hf : F.Nonempty) (hr : R ∈ pieces F) (s : Finset (Choices F R)) :
    (s.card:ℝ) ≤ ((pieces F).card.factorial : ℝ) * growth^F.card := by
  let b := (pieces F).erase R
  let e := (Fintype.equivFin ↥b).symm
  let z := fun i => (vertices (e i).val).card
  have hz : ∑ i, z i ≤ (vertices F).card := by
    rw [show ∑ i, z i = ∑ A : ↥b, (vertices A.val).card from
      e.sum_comp fun A => (vertices A.val).card, ← attach_eq_univ, sum_attach b (fun A => (vertices A).card)]
    exact (sum_le_sum_of_subset (erase_subset R (pieces F))).trans_eq (total_size F)
  have hc : Fintype.card ↥b + 1 = (pieces F).card := by
    rw [Fintype.card_coe]
    exact card_erase_add_one hr
  have hd := Witness.cost _ _ _ (card_pos.mpr (support_nonempty hf)) (vertex_bound F) z hz
  rw [hc] at hd
  apply le_trans _ hd
  apply (Nat.cast_le.mpr (card_le_univ s)).trans
  unfold Choices
  rw [Fintype.card_pi,Nat.cast_prod]
  simp only [Fintype.card_prod,Fintype.card_coe,Nat.cast_mul]
  exact le_of_eq (e.prod_comp (fun A => ((vertices A.val).card:ℝ) * (vertices F).card)).symm

theorem incident_local {A : Edges n} (ha : A ∈ pieces F) {x : Fin n} (hx : x ∈ vertices A) :
    incident A x = incident F x := by
  obtain ⟨y,_,rfl⟩ := mem_image.mp ha
  have hy := ((support _ _ _).mp hx).2
  ext e
  simp only [incident,part,mem_filter]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨he,hx⟩
    refine ⟨⟨he,?_⟩,hx⟩
    rcases hx with h|h
    · exact h.symm ▸ hy
    · exact via hy (h ▸ rev (edge he))

theorem weight_product (F : Edges n) : ∏ A ∈ pieces F, weight A = weight F := by
  unfold weight
  conv => rhs; rw [← support_union F,prod_biUnion (fun _ ha _ hb h => vertex_disjoint ha hb h)]
  exact prod_congr rfl fun _ ha => prod_congr rfl fun _ hx => by rw [incident_local ha hx]

end AKSChecks.Sampling.Forest
end
