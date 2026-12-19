import BlockTests
import RootPartition

/- Splitting the original moment at one vertex and splitting the signed
layer sum at its root give the same triangular system on subforests. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest.Blocks
variable {n : ℕ} {S : Finset (Edges n)} {E R : Edges n}
  (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)

theorem layer_system (h : Good (insert R S)) (hr : R ∉ S) :
    moment G k (flat (insert R S)) =
    ∑ U ∈ S.powerset, integral G k (flat (insert R U)) (linked R U) *
      moment G k (flat (S \ U)) := by
  let p : Finset (Edges n) → Test n := fun U f => linked R U f * injTest (flat (S \ U)) f
  rw [moment_integral,← integral_congr G k _ (p := fun f => ∑ U ∈ S.powerset, p U f)
    (test_convolution h),← integral_sum]
  apply sum_congr rfl
  intro U hu
  obtain ⟨he,hd,_⟩ := split_data h hr (mem_powerset.mp hu)
  rw [moment_integral,integral_factor G k hd (linked_local R U) (inj_local _),he]

theorem cumulant_system (h : Good (insert R S)) (hr : R ∉ S)
    (hE : flat (insert R S) ⊆ E) :
    moment G k (flat (insert R S)) = ∑ U ∈ S.powerset,
      cumulant E (moment G k) (flat (insert R U)) * moment G k (flat (S \ U)) := by
  obtain ⟨x,hx⟩ := support_nonempty (h.conn R (mem_insert_self _ _)).1
  have he := root_cumulant_sum _ _ hE x (vertex_sub (in_flat (mem_insert_self R S)) hx)
    (moment G k) (moment_empty G k)
  exact he.trans (reindex_sides h hr hx (fun A B => cumulant E (moment G k) A * moment G k B))

theorem cumulant_integral (h : Good (insert R S)) (hr : R ∉ S)
    (hE : flat (insert R S) ⊆ E) :
    cumulant E (moment G k) (flat (insert R S)) =
      integral G k (flat (insert R S)) (linked R S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hsum := (cumulant_system G k h hr hE).symm.trans (layer_system G k h hr)
    have hm : S ∈ S.powerset := mem_powerset.mpr Subset.rfl
    rw [← add_sum_erase _ _ hm,← add_sum_erase S.powerset
      (fun U => integral G k (flat (insert R U)) (linked R U) * moment G k (flat (S \ U))) hm] at hsum
    have hrest :
        ∑ U ∈ S.powerset.erase S, cumulant E (moment G k) (flat (insert R U)) * moment G k (flat (S \ U)) =
        ∑ U ∈ S.powerset.erase S, integral G k (flat (insert R U)) (linked R U) * moment G k (flat (S \ U)) := by
      apply sum_congr rfl
      intro U hu
      obtain ⟨hne,hU⟩ := mem_erase.mp hu
      have hs := mem_powerset.mp hU
      have hsub := insert_subset_insert R hs
      rw [ih U (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hne⟩) (h.sub hsub)
        (fun hR => hr (hs hR)) ((flat_sub hsub).trans hE)]
    rw [hrest] at hsum
    have hs : flat (S \ S) = ∅ := by simp [flat]
    simpa only [hs,moment_empty,mul_one] using add_right_cancel hsum

theorem layer_integral {F : Edges n} (hF : F ⊆ E) (hr : R ∈ pieces F) :
    cumulant E (moment G k) F =
      integral G k F (linked R ((pieces F).erase R)) := by
  have he := insert_erase hr
  have h : Good (insert R ((pieces F).erase R)) := he.symm ▸ parts_good F
  have hj : flat (insert R ((pieces F).erase R)) = F := by rw [he]; exact join _
  have hh := cumulant_integral G k h (not_mem_erase _ _) (hj.symm ▸ hF : flat _ ⊆ E)
  rwa [hj] at hh

end AKSChecks.Sampling.Forest.Blocks
end
