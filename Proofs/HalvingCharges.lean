import HalvingEvents
import DrawCycles

/- The connected-support counting bound is needed only at one
prescribed vertex. It controls all neighbours of a test simultaneously. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Halving
open Paired.Seeds ProductLaw Draw
variable {n : ℕ} {q : ℝ}

variable {U : Finset (Pair n)}

def Counts (U : Finset (Pair n)) (q : ℝ) :=
  ∀ v m, 0 < m →
    (((U.filter fun z => v ∈ support z ∧ (support z).card = m).card:ℝ) ≤ (100*q)^(5*m))

def charge (q : ℝ) (x : Event n) := cost q (vertices x).card

theorem charge_nonneg (hq : 1 ≤ q) (x : Event n) : 0 ≤ charge q x := (cost_bounds hq _).1

theorem anchor_sum (hq : 1 ≤ q) (hu : Counts U q) (v : Fin n) :
    (∑ z ∈ U.filter (fun z => v ∈ support z), cost q (support z).card) ≤ 2/(100*q) := by
  let S := U.filter fun z => v ∈ support z
  have ha : ∀ z ∈ S, (support z).card ∈ Ico 1 (n+1) := by
    intro z h
    exact mem_Ico.mpr ⟨card_pos.mpr ⟨v,(mem_filter.mp h).2⟩,
      Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using card_le_univ (support z))⟩
  rw [← sum_fiberwise_of_maps_to (g := fun z => (support z).card) ha]
  have hp : 0 < 100*q := by positivity
  have hi : (100*q)⁻¹ ≤ 1/2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    linarith
  apply le_trans (b := ∑ m ∈ Ico 1 (n+1), ((100*q)⁻¹)^m)
  · apply sum_le_sum
    intro m hm
    apply le_trans _ (cost_count hq m)
    let T := S.filter fun z => (support z).card = m
    have hT : (T.card:ℝ) ≤ (100*q)^(5*m) := by
      simpa only [T,S,filter_filter] using hu v m (mem_Ico.mp hm).1
    apply le_trans _ (mul_le_mul_of_nonneg_right hT (cost_bounds hq m).1)
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum (fun z hz => le_of_eq (congrArg (cost q) (mem_filter.mp hz).2))
  · apply (geom_sum_Ico_le_of_lt_one (by positivity) (by linarith)).trans
    rw [pow_one,div_le_iff₀ (by linarith : 0 < 1-(100*q)⁻¹),div_eq_mul_inv]
    nlinarith only [hi,inv_nonneg.mpr hp.le]

def anchored (U : Finset (Pair n)) (v : Fin n) : Finset (Event n) :=
  {Sum.inl v} ∪ ((U.filter fun z => v ∈ support z).image Sum.inr)

theorem anchor_mem {x : Event n} {v : Fin n} (hx : x ∈ tests U) (hv : v ∈ vertices x) :
    x ∈ anchored U v := by
  rcases x with i|z
  · have h : v = i := mem_singleton.mp hv
    simp [anchored,h]
  · have h : z ∈ U := by simpa [tests] using hx
    exact mem_union_right _ (mem_image.mpr ⟨z,mem_filter.mpr ⟨h,hv⟩,rfl⟩)

theorem anchored_bound (hq : 1 ≤ q) (hu : Counts U q) (v : Fin n) :
    (∑ x ∈ anchored U v, charge q x) ≤ 3/(100*q) := by
  apply (Draw.charge_union _ _ _ (charge_nonneg hq)).trans
  rw [sum_singleton,charge,vertices,card_singleton]
  have hp := cost_count hq 1
  rw [pow_one] at hp
  have hc : cost q 1 ≤ (100*q)⁻¹ :=
    le_trans (le_mul_of_one_le_left (cost_bounds hq _).1
      (one_le_pow₀ (by linarith : 1 ≤ 100*q))) hp
  have hb : (∑ x ∈ ((U.filter fun z => v ∈ support z).image Sum.inr), charge q x) ≤ 2/(100*q) :=
    (sum_image_le_of_nonneg fun _ _ => charge_nonneg hq _).trans (anchor_sum hq hu v)
  rw [div_eq_mul_inv] at hb ⊢
  linarith

variable (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]

def around (U : Finset (Pair n)) (v : Fin n) :=
  (insert v (F.neighborFinset v)).biUnion (anchored U)

theorem around_bound (hq : 1 ≤ q) (hd : ∀ v, (F.degree v:ℝ) ≤ 2*q)
    (hu : Counts U q) (v : Fin n) : (∑ x ∈ around F U v, charge q x) ≤ 1 := by
  apply (Draw.charge_cover _ _ _ (charge_nonneg hq)).trans
  apply (sum_le_card_nsmul _ _ _ (fun w _ => anchored_bound hq hu w)).trans
  rw [nsmul_eq_mul,card_insert_of_not_mem (by simp),F.card_neighborFinset_eq_degree,
    Nat.cast_add,Nat.cast_one,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [hd v]

theorem near_cover (U : Finset (Pair n)) (x : Event n) :
    near (scope F) (tests U) (scope F x) ⊆ (vertices x).biUnion (around F U) := by
  intro y hy
  obtain ⟨hu,h⟩ := mem_filter.mp hy
  obtain ⟨e,he,he'⟩ := not_disjoint_iff.mp h
  obtain ⟨v,hv,h₁⟩ := mem_biUnion.mp he
  obtain ⟨w,hw,h₂⟩ := mem_biUnion.mp he'
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h₁
  obtain ⟨u,_,heq⟩ := mem_image.mp h₂
  refine mem_biUnion.mpr ⟨v,hv,mem_biUnion.mpr ⟨w,?_,anchor_mem hu hw⟩⟩
  rcases Sym2.eq_iff.mp heq with he|he
  · exact mem_insert.mpr (.inl he.1)
  · exact mem_insert.mpr (.inr (he.1.symm ▸ hz))

theorem near_bound (hq : 1 ≤ q) (hd : ∀ v, (F.degree v:ℝ) ≤ 2*q)
    (hu : Counts U q) (x : Event n) :
    (∑ y ∈ near (scope F) (tests U) (scope F x), charge q y) ≤ (vertices x).card := by
  apply (sum_le_sum_of_subset_of_nonneg (near_cover F U x) (fun _ _ _ => charge_nonneg hq _)).trans
  apply (Draw.charge_cover _ _ _ (charge_nonneg hq)).trans
  simpa only [nsmul_eq_mul,mul_one] using
    sum_le_card_nsmul (vertices x) _ _ (fun v _ => around_bound F hq hd hu v)


end AKSChecks.Arcs.Halving
end

