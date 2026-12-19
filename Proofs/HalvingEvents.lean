import HalvingTail

/- A vertex test is a rectangular cut with one row and all columns.
Its dependency set, however, is just the star of its centre. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Halving
open Paired.Seeds ProductLaw Draw
variable {n : ℕ} {q : ℝ}


abbrev Event (n : ℕ) := Fin n ⊕ Pair n

def vertices : Event n → Finset (Fin n)
  | .inl v => {v}
  | .inr z => support z

def sides : Event n → Pair n
  | .inl v => ({v},univ)
  | .inr z => z

theorem left_sub (x : Event n) : (sides x).1 ⊆ vertices x := by
  cases x
  · exact Subset.rfl
  · exact subset_union_left

def tests (U : Finset (Pair n)) : Finset (Event n) :=
  (univ.image Sum.inl) ∪ (U.image Sum.inr)

theorem size_pos {U : Finset (Pair n)} (hne : ∀ z ∈ U, (support z).Nonempty)
    {x : Event n} (hx : x ∈ tests U) : 0 < (vertices x).card := by
  rcases x with v|z
  · simp [vertices]
  · exact card_pos.mpr (hne z (by simpa [tests] using hx))

variable (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]

def slice (x : Event n) (dir : Bool) :=
  ((sides x).1 ×ˢ (sides x).2).filter
    fun e => F.Adj e.1 e.2 ∧ decide (e.1 < e.2) = dir

theorem slice_inj (x : Event n) (dir : Bool) :
    Set.InjOn (Light.key (n := n)) ↑(slice F x dir) :=
  by
    apply (Light.key_inj F dir).mono
    intro e h
    exact mem_filter.mpr ⟨mem_univ e,(mem_filter.mp h).2⟩

theorem row_sum_eq (v : Fin n) :
    (∑ j, F.adjMatrix ℝ v j) = (F.degree v:ℝ) := by
  simpa [dotProduct] using F.adjMatrix_dotProduct v (fun _ => (1:ℝ))

theorem slice_card (hd : ∀ v, (F.degree v:ℝ) ≤ 2*q) (x : Event n) (dir : Bool) :
    ((slice F x dir).card:ℝ) ≤ 2*q*(vertices x).card := by
  have hh : slice F x dir ⊆ ((vertices x) ×ˢ univ).filter (fun e => F.Adj e.1 e.2) := by
    intro e h
    obtain ⟨he,hF,_⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨left_sub x (mem_product.mp he).1,mem_univ _⟩,hF⟩
  apply (Nat.cast_le.mpr (card_le_card hh)).trans
  rw [← sum_boole,sum_product,mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro v _
  simpa only [SimpleGraph.adjMatrix_apply] using (row_sum_eq F v).trans_le (hd v)

def scope (x : Event n) := (vertices x).biUnion (star F)

def total (x : Event n) (w : Ω n) :=
  deviation (slice F x true) w + deviation (slice F x false) w

def bad (q : ℝ) (x : Event n) (w : Ω n) :=
  radius q * (vertices x).card ≤ |total F x w|

theorem reads (q : ℝ) (x : Event n) : Reads (scope F x) (bad F q x) := by
  intro u w h
  have he (dir : Bool) : deviation (slice F x dir) u = deviation (slice F x dir) w := by
    apply sum_congr rfl
    intro e he
    obtain ⟨ha,hF,_⟩ := mem_filter.mp he
    have hm : Light.key e ∈ scope F x :=
      mem_biUnion.mpr ⟨_,left_sub x (mem_product.mp ha).1,
        mem_image.mpr ⟨_,(F.mem_neighborFinset _ _).mpr hF,rfl⟩⟩
    rw [h _ hm]
  simp only [bad,total,he]

theorem event_tail (hq : 1 ≤ q) (hd : ∀ v, (F.degree v:ℝ) ≤ 2*q) (x : Event n)
    (hx : 0 < (vertices x).card) :
    prob (1/8) (bad F q x) ≤ 4*Real.exp (-rate q*(vertices x).card) := by
  obtain ⟨v,_⟩ := card_pos.mp hx
  letI : Nonempty (Fin n) := ⟨v⟩
  have ht (d : Bool) := half_tail (slice_inj F x d) hq (slice_card F hd x d)
  rw [show (4:ℝ) = 2+2 by norm_num,add_mul]
  apply le_trans _ (add_le_add (ht true) (ht false))
  apply Light.union_bound (by norm_num) (by norm_num)
  intro w hw
  unfold bad total at hw
  by_contra! h
  linarith only [h.1,h.2,hw.trans (abs_add_le _ _)]

theorem total_eq (x : Event n) (w : Ω n) [DecidableRel (unionGraph F w).Adj] :
    total F x w = ∑ i ∈ (sides x).1, ∑ j ∈ (sides x).2,
      ((unionGraph F w).adjMatrix ℝ i j - F.adjMatrix ℝ i j / 2) := by
  simp only [total,deviation,slice,sum_filter,sum_product,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases ha : F.Adj i j <;> by_cases hl : i < j <;> by_cases hw : w s(i,j) = 0 <;>
    norm_num [Light.key,half,SimpleGraph.adjMatrix_apply,unionGraph,ha,hl,hw]


end AKSChecks.Arcs.Halving
end

