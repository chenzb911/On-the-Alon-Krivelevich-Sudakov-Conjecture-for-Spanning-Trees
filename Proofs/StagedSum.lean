import RealizedSplices

/- Collect all blockwise labelings by their canonical pairs. The
retained choice set and the splice data do not depend on the current
labeling. The choice set is allowed to be empty. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest.Staging
variable {n : ℕ} {F R : Edges n}

def retained (F R : Edges n) :=
  (univ : Finset (Choices F R)).filter fun c => ∃ l f, Realized c l f

def actual (F R : Edges n) (f : Fin n → Fin n) :=
  (retained F R).filter fun c => ∃ l, Realized c l f

theorem mem_actual {f : Fin n → Fin n} {c : Choices F R} :
    c ∈ actual F R f ↔ ∃ l, Realized c l f := by
  refine ⟨fun h => (mem_filter.mp h).2,?_⟩
  rintro ⟨l,h⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,l,f,h⟩,l,h⟩

theorem card_actual (hr : R ∈ pieces F) (f : Fin n → Fin n) :
    (maps F R f).card = (actual F R f).card := by
  have chooseC (l : Edges n → ℕ) (hl : l ∈ maps F R f) : ∃ c : Choices F R, Realized c l f := by
    have hs := (staged_iff hr).mp hl
    obtain ⟨c,hc,_⟩ := hs.unique_pick
    exact ⟨c,hs,hc⟩
  choose b hb using chooseC
  apply card_bij b
  · exact fun l hl => mem_actual.mpr ⟨l,hb l hl⟩
  · intro l hl m hm he
    have h := hb l hl
    rw [he] at h
    exact h.fixed_layers (hb m hm)
  · intro c hc
    obtain ⟨l,hs⟩ := mem_actual.mp hc
    have hl := (staged_iff hr).mpr hs.staged
    exact ⟨l,hl,hs.staged.unique_pick.unique (hb l hl).pick hs.pick⟩

theorem assign_cost (hr : R ∈ pieces F) (f : Fin n → Fin n) (z : ℂ) :
    (if onBlocks F f then
      (Layers.count (Layers.clash (images f)) {R} ((pieces F).erase R) : ℂ) * z else 0) =
    ∑ c ∈ retained F R, if ∃ l, Realized c l f then z else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,← actual.eq_def,← card_actual hr f]
  by_cases h : onBlocks F f
  · rw [maps,if_pos h,if_pos h,Layers.card_assignments]
  · simp [maps,h]

theorem staged_sum (hr : R ∈ pieces F) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    ∃ (s : Finset (Choices F R)) (z : Choices F R → ℂ),
      (∀ c ∈ s, ∃ a : Splices F, z c = a.labelSum G k) ∧
      (∑ f : ↥(vertices F) → Fin n,
        if ∀ A ∈ pieces F, Set.InjOn (extendLabel f) ↑(vertices A) then
          (Layers.count (Layers.clash (fun A => (vertices A).image (extendLabel f))) {R}
            ((pieces F).erase R) : ℂ) *
          ∏ e : ↥F, W G k (f (fstV e)) (f (sndV e)) else 0) = ∑ c ∈ s, z c := by
  let edgeWeight := fun f : ↥(vertices F) → Fin n =>
    ∏ e : ↥F, W G k (f (fstV e)) (f (sndV e))
  let z := fun c : Choices F R => ∑ f : ↥(vertices F) → Fin n,
    if ∃ l, Realized c l (extendLabel f) then edgeWeight f else 0
  refine ⟨retained F R,z,?_,?_⟩
  · intro c hc
    obtain ⟨l,f,h⟩ := (mem_filter.mp hc).2
    obtain ⟨a,ha⟩ := h.realization hr
    refine ⟨a,?_⟩
    unfold z Splices.labelSum
    exact sum_congr rfl fun f _ => by simp only [ha,edgeWeight]
  · unfold z
    rw [sum_comm (s := retained F R)]
    apply sum_congr rfl
    intro f _
    rw [← assign_cost hr (extendLabel f) (edgeWeight f)]
    by_cases h : onBlocks F (extendLabel f)
    · rw [if_pos h]; unfold onBlocks at h; rw [if_pos h]; rfl
    · rw [if_neg h]; unfold onBlocks at h; rw [if_neg h]

end AKSChecks.Sampling.Forest.Staging
end
