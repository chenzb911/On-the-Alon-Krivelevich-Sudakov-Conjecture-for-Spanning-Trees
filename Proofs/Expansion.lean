import Sampling

/- Section 5, disjoint supports. A partition of nontrivial components
can be encoded by a family of pairwise disjoint, nonempty supports,
with one edge set on each support and prescribed union. -/
open Finset
noncomputable section
namespace AKSChecks.Sampling
open Polymer
variable {n : ℕ}

def onSupport (E : Edges n) (S : Finset (Fin n)) :=
  E.powerset.filter (fun F => vertices F = S)

def assignments (E : Edges n) (D : Finset (Finset (Fin n))) :=
  Fintype.piFinset fun S : D => onSupport E S

def joined {D : Finset (Finset (Fin n))} (f : D → Edges n) := univ.biUnion f

def activity (E : Edges n) (K : Edges n → ℂ) (z t : ℂ) (S : Finset (Fin n)) :=
  t^S.card * ∑ F ∈ onSupport E S, z^F.card * K F

def partitionSum (E : Edges n) (K : Edges n → ℂ) (F : Edges n) :=
  ∑ D ∈ families univ, ∑ f ∈ assignments E D,
    if joined f = F then ∏ S : D, K (f S) else 0

variable {D : Finset (Finset (Fin n))} {E : Edges n} {f : D → Edges n}

theorem parts (hf : f ∈ assignments E D) (i : D) : f i ⊆ E ∧ vertices (f i) = i := by
  obtain ⟨hm,he⟩ := mem_filter.mp (Fintype.mem_piFinset.mp hf i)
  exact ⟨mem_powerset.mp hm,he⟩

theorem joined_sub (hf : f ∈ assignments E D) : joined f ⊆ E :=
  biUnion_subset.mpr fun i _ => (parts hf i).1

theorem edge_support (F : Edges n) (e : Fin n × Fin n) (he : e ∈ F) :
    e.1 ∈ vertices F ∧ e.2 ∈ vertices F :=
  ⟨mem_union_left _ (mem_image_of_mem _ he), mem_union_right _ (mem_image_of_mem _ he)⟩

theorem joined_vertices (hf : f ∈ assignments E D) :
    vertices (joined f) = (univ : Finset D).biUnion (fun i => i.val) := by
  ext x
  have h : x ∈ vertices (joined f) ↔ ∃ i : D, x ∈ vertices (f i) := by
    simp only [vertices, joined, mem_union, mem_image, mem_biUnion, mem_univ, true_and]
    aesop
  rw [h]
  simp only [(fun i => (parts hf i).2),mem_biUnion,mem_univ,true_and]

theorem joined_sizes (hD : D ∈ families univ) (hf : f ∈ assignments E D) :
    (joined f).card = ∑ i : D, (f i).card ∧
    (vertices (joined f)).card = ∑ i : D, i.val.card := by
  have hd (a b : D) (hne : a ≠ b) : Disjoint a.val b.val :=
    (mem_fam.mp hD).2.2 _ a.property _ b.property (fun h => hne (Subtype.ext h))
  constructor
  · apply card_biUnion
    intro a _ b _ hab
    apply disjoint_left.mpr
    intro e he h'
    have h1 := (edge_support _ _ he).1
    have h2 := (edge_support _ _ h').1
    rw [(parts hf a).2] at h1
    rw [(parts hf b).2] at h2
    exact disjoint_left.mp (hd a b hab) h1 h2
  · rw [joined_vertices hf]
    exact card_biUnion (fun a _ b _ => hd a b)

theorem expand_family (hD : D ∈ families univ) (E : Edges n)
    (K : Edges n → ℂ) (z t : ℂ) :
    (∏ S ∈ D, activity E K z t S) =
      ∑ f ∈ assignments E D, z^(joined f).card * t^(vertices (joined f)).card *
        ∏ i : D, K (f i) := by
  rw [← prod_attach,attach_eq_univ]
  simp only [activity,mul_sum]
  rw [prod_univ_sum (fun S : D => onSupport E S)]
  apply sum_congr rfl
  intro f hf
  obtain ⟨he,hv⟩ := joined_sizes hD (f := f) (E := E) hf
  simp only [prod_mul_distrib,prod_pow_eq_pow_sum,he,hv]
  ring

theorem expansion (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (d : ℕ)
    (E : Edges n) (K : Edges n → ℂ)
    (partition : ∀ F ∈ E.powerset, moment H d F = partitionSum E K F)
    (z t : ℂ) : (forest H d E z).eval t = Xi (activity E K z t) univ := by
  rw [forest_eval]
  calc
    _ = ∑ F ∈ E.powerset, z^F.card * t^(vertices F).card * partitionSum E K F :=
      sum_congr rfl fun F hF => by rw [partition F hF]
    _ = _ := by
      simp only [partitionSum,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro D hD
      rw [sum_comm, expand_family hD]
      apply sum_congr rfl
      intro f hf
      have hm := mem_powerset.mpr (joined_sub hf)
      simp only [mul_ite,mul_zero,sum_ite_eq,if_pos hm]

def supported (E : Edges n) (x : Fin n) := E.powerset.filter fun F => x ∈ vertices F

def cost (K : Edges n → ℂ) (z t : ℂ) (F : Edges n) :=
  ‖z‖^F.card * (Real.exp 1 * ‖t‖)^(vertices F).card * ‖K F‖

theorem single_support (E : Edges n) (K : Edges n → ℂ) (z t : ℂ) (S : Finset (Fin n)) :
    ‖activity E K z t S‖ * Real.exp S.card ≤ ∑ F ∈ onSupport E S, cost K z t F := by
  rw [activity,norm_mul,norm_pow]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) (Real.exp_pos _).le).trans
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro F hF
  have hs := (mem_filter.mp hF).2
  have he : Real.exp S.card = Real.exp 1 ^ S.card := by
    rw [← Real.exp_nat_mul,mul_one]
  rw [cost,hs,he,norm_mul,norm_pow,mul_pow]
  exact le_of_eq (by ring)

theorem F2_first (E : Edges n) (K : Edges n → ℂ) (z t : ℂ) (x : Fin n) :
    ∑ S ∈ through univ x, ‖activity E K z t S‖ * Real.exp S.card ≤
      ∑ F ∈ supported E x, cost K z t F := by
  apply (sum_le_sum (s := through univ x) (fun S _ => single_support E K z t S)).trans
  have hm : ∀ F ∈ supported E x, vertices F ∈ through univ x :=
    fun _ h => mem_through.mpr ⟨subset_univ _, (mem_filter.mp h).2⟩
  rw [← sum_fiberwise_of_maps_to hm]
  apply le_of_eq
  apply sum_congr rfl
  intro S hs
  have he : onSupport E S = (supported E x).filter fun F => vertices F = S := by
    ext F
    simp only [onSupport,supported,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,h.2.symm ▸ (mem_through.mp hs).2⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  rw [he]

end AKSChecks.Sampling
end
