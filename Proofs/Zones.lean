import ForkAction

/- A vertex is counted once in its own block and at most once more
as a target of the parent block. The counting argument does not
assume injectivity of the labels across different child blocks. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports
open Geometry Geometry.Rooting Profile
variable {V : Type*} [DecidableEq V] [Fintype V] (q : Eliminate.Tree V) (U S : Finset V)
local notation "Q" => tree q U
local notation "σ" => Rooting.signature (tree q U) S

theorem parent_signature {e : V} (he : e ∈ edges q) :
    (Q).block S e = (σ) ((q.move U).parent e) := by
  have hn : e ≠ (q.move U).root := (mem_erase.mp he).1
  ext i
  simp only [block,signature,mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro h
    have hu := (q.move U).mem_group.mp (h.1 (contains q U e))
    cases hu with
    | refl => exact (h.2 Subset.rfl).elim
    | step _ h' => exact (q.move U).mem_group.mpr h'
  · intro h
    have hp := (q.move U).mem_group.mp h
    refine ⟨(q.move U).nested (.step hn hp),fun h' => ?_⟩
    exact not_lt_of_ge ((q.move U).lower ((q.move U).mem_group.mp (h' h))) ((q.move U).up e hn)

def zones (x : V) : Finset (Finset V) :=
  univ.filter fun B => (∃ z, (σ) z = B) ∧ B ⊆ (σ) x ∧ ((σ) x).card ≤ B.card+1

theorem in_zone {x e : V} (he : e ∈ edges q)
    (h : (σ) x = (Q).block S e ∨ ∃ i ∈ S, (σ) x = insert i ((Q).block S e)) :
    (Q).block S e ∈ zones q U S x := by
  refine mem_filter.mpr ⟨mem_univ _,⟨_,(parent_signature q U S he).symm⟩,?_⟩
  rcases h with h | ⟨i,_,h⟩
  · rw [h]; exact ⟨Subset.rfl,Nat.le_succ _⟩
  · rw [h]; exact ⟨subset_insert _ _,card_insert_le _ _⟩

theorem ordered {x y z : V} (hy : (σ) y ⊆ (σ) x) (hz : (σ) z ⊆ (σ) x) :
    (σ) y ⊆ (σ) z ∨ (σ) z ⊆ (σ) y := by
  by_contra h
  obtain ⟨i,hi,hi'⟩ := not_subset.mp (not_or.mp h).1
  obtain ⟨j,hj,hj'⟩ := not_subset.mp (not_or.mp h).2
  have hu := (up_iff q U S _ _).mp (hy hi)
  have hv := (up_iff q U S _ _).mp (hz hj)
  rcases (q.move U).chain hu.2 hv.2 with h' | h'
  · exact hj' ((up_iff q U S _ _).mpr ⟨hv.1,(q.move U).trans ((up_iff q U S _ _).mp hi).2 h'⟩)
  · exact hi' ((up_iff q U S _ _).mpr ⟨hu.1,(q.move U).trans ((up_iff q U S _ _).mp hj).2 h'⟩)

theorem zone_card (x : V) : (zones q U S x).card ≤ 2 := by
  let key := fun B : Finset V => decide (B.card = ((σ) x).card)
  have inj : Set.InjOn key ↑(zones q U S x) := by
    intro A ha B hb h
    obtain ⟨_,⟨y,rfl⟩,hy,hyl⟩ := mem_filter.mp ha
    obtain ⟨_,⟨z,rfl⟩,hz,hzl⟩ := mem_filter.mp hb
    have h₁ := card_le_card hy
    have h₂ := card_le_card hz
    have eq : ((σ) y).card = ((σ) z).card := by
      simp only [key,decide_eq_decide] at h
      omega
    rcases ordered q U S hy hz with h' | h'
    · exact eq_of_subset_of_card_le h' eq.ge
    · exact (eq_of_subset_of_card_le h' eq.le).symm
  simpa using card_le_card_of_injOn key (t := univ) (fun _ _ => mem_univ _) inj

variable (levels : V → Finset ℤ)
def tiers := univ.biUnion levels
def layerAt (j : ℤ) := univ.filter fun x => j ∈ levels x
def countAt (j : ℤ) : ℝ := (layerAt levels j).card

variable {X : Finset V → Type*} [∀ B, DecidableEq (X B)] [∀ B, Fintype (X B)]
  (label : (B : Finset V) → V → X B)

def supply : Targets (Finset V) X where
  root := ∅
  layers := tiers levels
  count := countAt levels
  Z := fun B j => ((layerAt levels j).filter fun x => B ∈ zones q U S x).image (label B)

omit [DecidableEq V] in
theorem layer_sum : ∑ i ∈ tiers levels, countAt levels i = ∑ v, ((levels v).card:ℝ) := by
  simp only [countAt,layerAt,← sum_boole]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => by
    have hs : levels v ⊆ tiers levels := fun _ hi => mem_biUnion.mpr ⟨v,mem_univ _,hi⟩
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hs]

theorem occupancy {m : ℝ} (hn : 0 < Fintype.card (X ∅))
    (hs : ∑ v, ((levels v).card:ℝ) ≤ Fintype.card (X ∅))
    (hv : ∑ v, ((levels v).card:ℝ) ≤ 2*m) :
    (supply q U S levels label).Occupancy m := by
  refine ⟨by change (0:ℝ) < Fintype.card (X ∅); exact_mod_cast hn,fun _ _ => Nat.cast_nonneg _,(layer_sum levels).le.trans hs,
    (layer_sum levels).le.trans hv,?_,?_⟩
  · intro B j _
    exact Nat.cast_le.mpr (card_image_le.trans (card_filter_le _ _))
  · intro j _
    let W := layerAt levels j
    calc
      _ ≤ ∑ B : Finset V, ∑ v ∈ W, if B ∈ zones q U S v then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro B _
        rw [sum_boole]
        exact Nat.cast_le.mpr card_image_le
      _ ≤ ∑ _v ∈ W, (2:ℝ) := by
        rw [sum_comm]
        apply sum_le_sum
        intro v _
        rw [sum_boole,filter_mem_eq_inter,univ_inter]
        exact_mod_cast zone_card q U S v
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]; rfl

end AKSChecks.Ports
end
