import Marked

/- End of Section 5. The hypotheses left at this interface are the
moment identity, the cumulant bound, and the weighted rooted-tree bound
for the given collection of connected components. -/
open Finset
noncomputable section
namespace AKSChecks.Sampling
variable {n : ℕ} {E : Edges n}

/-- All needed data on components of edge subsets of a fixed tree.
The weight used in the manuscript is the product of degree factorials. -/
structure Components (E : Edges n) where
  pieces : Edges n → Finset (Edges n)
  all : Finset (Edges n)
  weight : Edges n → ℝ
  weight0 : ∀ a, 0 ≤ weight a
  cover : ∀ F ∈ E.powerset, (pieces F).biUnion id = F
  within : ∀ F ∈ E.powerset, pieces F ⊆ all
  nonempty : ∀ a ∈ all, a.Nonempty
  disjoint : ∀ F ∈ E.powerset, (↑(pieces F) : Set (Edges n)).PairwiseDisjoint id

namespace Components
variable (c : Components E)
def rooted (x : Fin n) := c.all.filter fun A => x ∈ vertices A
def weightAt (β : ℝ) (A : Edges n) := β^A.card * c.weight A

theorem sizes (F : Edges n) (hF : F ∈ E.powerset) :
    F.card = ∑ a ∈ c.pieces F, a.card := by
  exact (congrArg Finset.card (c.cover F hF)).symm.trans (card_biUnion (c.disjoint F hF))

theorem recover {F G : Edges n} (hf : F ∈ E.powerset) (hg : G ∈ E.powerset)
    (he : c.pieces F = c.pieces G) : F = G :=
  (c.cover _ hf).symm.trans ((congrArg (fun s : Finset (Edges n) => s.biUnion id) he).trans
    (c.cover _ hg))

theorem find_root (x : Fin n) (F : Edges n) (hf : F ∈ supported E x) :
    ∃ a ∈ c.pieces F, a ∈ c.rooted x := by
  obtain ⟨hF,hx⟩ := mem_filter.mp hf
  have he : ∃ e ∈ F, e.1 = x ∨ e.2 = x := by
    rcases mem_union.mp hx with h | h
    · obtain ⟨e,he,he'⟩ := mem_image.mp h
      exact ⟨e,he,Or.inl he'⟩
    · obtain ⟨e,he,he'⟩ := mem_image.mp h
      exact ⟨e,he,Or.inr he'⟩
  obtain ⟨e,he,hx'⟩ := he
  rw [← c.cover F hF] at he
  obtain ⟨a,ha,hea⟩ := mem_biUnion.mp he
  refine ⟨a,ha,mem_filter.mpr ⟨c.within _ hF ha,?_⟩⟩
  obtain ⟨h1,h2⟩ := edge_support a e hea
  rcases hx' with h | h
  · exact h ▸ h1
  · exact h ▸ h2

theorem each_has_root (a : Edges n) (ha : a ∈ c.all) : ∃ x, a ∈ c.rooted x := by
  obtain ⟨e,he⟩ := c.nonempty a ha
  exact ⟨e.1,mem_filter.mpr ⟨ha,(edge_support a e he).1⟩⟩

def Ordered (R : ℝ) : Prop :=
  ∀ x k, ∑ A ∈ (c.rooted x).filter (fun A => A.card = k+1), c.weight A ≤ R^(k+1)

theorem root_small {R β : ℝ} (hr : 0 ≤ R) (hb : 0 ≤ β) (hs : β * R ≤ 1/5)
    (ordered : c.Ordered R) (x : Fin n) :
    ∑ A ∈ c.rooted x, c.weightAt β A ≤ 1/4 := by
  let size (a : Edges n) := a.card-1
  let L := (c.rooted x).sup size + 1
  have hm : ∀ a ∈ c.rooted x, size a ∈ range L :=
    fun a ha => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := size) ha))
  rw [← sum_fiberwise_of_maps_to hm]
  apply le_trans _ (Marked.component_series L (mul_nonneg hb hr) hs)
  apply sum_le_sum
  intro k _
  have he : (c.rooted x).filter (fun a => size a = k) =
      (c.rooted x).filter (fun a => a.card = k+1) := by
    ext a
    rw [mem_filter,mem_filter]
    by_cases ha : a ∈ c.rooted x
    · have hn := card_pos.mpr (c.nonempty a (mem_filter.mp ha).1)
      simp only [ha, true_and]
      unfold size
      omega
    · simp [ha]
  rw [he, mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (ordered x k) (pow_nonneg hb _))
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  rw [weightAt,(mem_filter.mp ha).2]

def CumulantBound (K : Edges n → ℂ) (b : ℝ) : Prop :=
  ∀ F ∈ E.powerset, F.Nonempty → ‖K F‖ ≤
    ((c.pieces F).card.factorial : ℝ) / (n:ℝ)^((c.pieces F).card-1) *
      (b^F.card * ∏ A ∈ c.pieces F, c.weight A)

def scale (b : ℝ) := 2 * (Real.exp 1 * 5)^2 * b

theorem forest_cost {z t : ℂ} (hz : ‖z‖ ≤ 2) (ht : ‖t‖ ≤ 5)
    {b : ℝ} {K : Edges n → ℂ} (hk : c.CumulantBound K b)
    (F : Edges n) (hF : F ∈ E.powerset) (hne : F.Nonempty) :
    cost K z t F ≤ ((c.pieces F).card.factorial : ℝ) / (n:ℝ)^((c.pieces F).card-1) *
      ∏ A ∈ c.pieces F, c.weightAt (scale b) A := by
  have hv : (vertices F).card ≤ 2 * F.card := by
    unfold vertices
    apply (card_union_le _ _).trans
    have h1 := card_image_le (s := F) (f := Prod.fst)
    have h2 := card_image_le (s := F) (f := Prod.snd)
    omega
  have h15 : 1 ≤ Real.exp 1 * 5 := by linarith [Real.add_one_le_exp 1]
  have hv' := (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ht
    (Real.exp_pos 1).le) (vertices F).card).trans (pow_le_pow_right₀ h15 hv)
  have hz' := pow_le_pow_left₀ (norm_nonneg z) hz F.card
  apply (mul_le_mul (mul_le_mul hz' hv' (by positivity) (by positivity))
    (hk F hF hne) (norm_nonneg _) (by positivity)).trans
  simp only [weightAt,prod_mul_distrib,prod_pow_eq_pow_sum,← c.sizes F hF,
    scale,mul_pow,pow_mul]
  exact le_of_eq (by ring)

theorem F2 (hn : 0 < n) {b R : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ R)
    (small : scale b * R ≤ 1/5) (ordered : c.Ordered R)
    {K : Edges n → ℂ} (hk : c.CumulantBound K b)
    {z t : ℂ} (hz : ‖z‖ ≤ 2) (ht : ‖t‖ ≤ 5) (x : Fin n) :
    ∑ S ∈ Polymer.through univ x,
      ‖activity E K z t S‖ * Real.exp (S.card:ℝ) ≤ 1/2 := by
  apply (F2_first E K z t x).trans
  have hs : 0 ≤ scale b := by unfold scale; positivity
  have hp (a : Edges n) : 0 ≤ c.weightAt (scale b) a :=
    mul_nonneg (pow_nonneg hs _) (c.weight0 a)
  have hroot := c.root_small hr hs small ordered
  have hall := Marked.forget_root c.all c.rooted _ hp c.each_has_root hroot
  rw [Fintype.card_fin] at hall
  let pick (F : Edges n) :=
    if h : F ∈ supported E x then (c.find_root x F h).choose else ∅
  let rest (F : Edges n) := (c.pieces F).erase (pick F)
  have hw (F : Edges n) (hf : F ∈ supported E x) :
      pick F ∈ c.pieces F ∧ pick F ∈ c.rooted x := by
    unfold pick
    rw [dif_pos hf]
    exact (c.find_root x F hf).choose_spec
  have hrec (F : Edges n) (hf : F ∈ supported E x) :
      insert (pick F) (rest F) = c.pieces F := insert_erase (hw F hf).1
  apply Marked.marked_bound (supported E x) pick rest (c.rooted x) c.all _
    hp _ _ _ (by exact_mod_cast hn : 0 < (n:ℝ)) (hroot x) hall (cost K z t)
  · intro F hf
    obtain ⟨hF,hv⟩ := mem_filter.mp hf
    have hne : F.Nonempty := by
      by_contra he
      simp [vertices,not_nonempty_iff_eq_empty.mp he] at hv
    apply (c.forest_cost hz ht hk F hF hne).trans
    have hP := (hw _ hf).1
    unfold rest
    rw [mul_prod_erase _ _ hP, card_erase_add_one hP, card_erase_of_mem hP]
  · intro F hf G hg he hr'
    apply c.recover (mem_filter.mp hf).1 (mem_filter.mp hg).1
    rw [← hrec F hf,← hrec G hg,he,hr']
  · exact fun F hf => (hw _ hf).2
  · exact fun F hf => (erase_subset _ _).trans (c.within _ (mem_filter.mp hf).1)

theorem zero_free (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (d : ℕ)
    (hn : 0 < n) {b R : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ R)
    (small : scale b * R ≤ 1/5) (ordered : c.Ordered R)
    {K : Edges n → ℂ} (hk : c.CumulantBound K b)
    (partition : ∀ F ∈ E.powerset, moment H d F = partitionSum E K F)
    (z : ℂ) (hz : ‖z‖ ≤ 2) : Z H d E z ≠ 0 :=
  nonvanishing H d E z hn (activity E K z)
    (fun t _ => expansion H d E K partition z t) (fun _ ht => c.F2 hn hb hr small ordered hk hz ht)

end Components

theorem embedding_from_cumulants (T G H : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    [DecidableRel H.Adj] (ht : T.IsTree) {d : ℕ} (hd : 0 < d) (hsub : H ≤ G)
    (c : Components (Trees.edges T)) {b R : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ R)
    (small : Components.scale b * R ≤ 1/5) (ordered : c.Ordered R)
    {K : Edges n → ℂ} (hk : c.CumulantBound K b)
    (partition : ∀ F ∈ (Trees.edges T).powerset, moment H d F = partitionSum (Trees.edges T) K F) :
    Trees.Embeds T G := by
  obtain ⟨x⟩ := ht.isConnected.nonempty
  exact Trees.tree_embedding T H G ht hd hsub (c.zero_free H d (Nat.zero_lt_of_lt x.isLt)
    hb hr small ordered hk partition 1 (by norm_num))

end AKSChecks.Sampling
end
