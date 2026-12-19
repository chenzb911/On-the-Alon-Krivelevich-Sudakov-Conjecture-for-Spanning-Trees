import SpliceTree

/- Each quotient vertex has one original occurrence per integer in
its interval. The incoming layer is the layer of its original edge. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest.Splices
open Trees Messages
variable {n : ℕ} {F : Edges n} (a : Splices F)

def inside (v : ↥a.bases) (i : ℤ) :=
  (a.level v.val : ℤ) ≤ i ∧ i ≤ (a.high v : ℤ)

def original (p : ↥a.bases × ℤ) : Fin n :=
  if h : a.inside p.1 p.2 then ((a.occurs_iff p.1 p.2).mpr h).choose else p.1.val

theorem original_prop {v : ↥a.bases} {i : ℤ} (h : a.inside v i) :
    a.original (v,i) ∈ vertices F ∧ a.rep (a.original (v,i)) = v.val ∧
      (a.level (a.original (v,i)) : ℤ) = i := by
  simp only [original,dif_pos h]
  exact ((a.occurs_iff v i).mpr h).choose_spec

theorem is_inside (x : ↥(vertices F)) : a.inside (a.point x) (a.level x.val) :=
  (a.occurs_iff _ _).mp ⟨x.val,x.property,rfl,rfl⟩

theorem original_at (x : ↥(vertices F)) : a.original (a.point x,a.level x.val) = x.val := by
  have hh := a.original_prop (a.is_inside x)
  exact a.layer_inj _ _ hh.2.1 (Int.ofNat_inj.mp hh.2.2)

theorem inside_iff (v : ↥a.bases) (i : ℤ) :
    a.inside v i ↔ (a.level v.val:ℤ) ≤ i ∧
      i ≤ (a.level v.val:ℤ) + (↑(a.high v - a.level v.val) : ℤ) := by
  unfold inside
  have := a.range_nonempty v
  omega

namespace Frame
variable {a} (z : a.Frame)

def inc (v : ↥a.bases) : ℤ :=
  if h : v ≠ z.q.root then a.level ((z.onto v h).choose.val.1) else a.level v.val

theorem inc_edge (e : ↥F) : z.inc (z.vertex e) = (a.level e.val.1 : ℤ) := by
  rw [inc,dif_pos (z.nonroot e)]
  rw [z.inj ((z.onto _ (z.nonroot e)).choose_spec)]

theorem endpoints (e : ↥F) :
    a.inside (z.q.parent (z.vertex e)) (z.inc (z.vertex e)) ∧
    a.inside (z.vertex e) (z.inc (z.vertex e)) := by
  have h₁ : a.inside (a.start e) (a.level e.val.1) := a.is_inside (fstV e)
  have h₂ : a.inside (a.finish e) (a.level e.val.2) := a.is_inside (sndV e)
  rw [← a.same_level e] at h₂
  rw [z.inc_edge]
  rcases Sym2.eq_iff.mp (z.ends e) with hh|hh
  · exact ⟨hh.1.symm ▸ h₁,hh.2.symm ▸ h₂⟩
  · exact ⟨hh.1.symm ▸ h₂,hh.2.symm ▸ h₁⟩

def intervals : IntervalTree ↥a.bases ↥F where
  q := z.q
  lo := fun v => a.level v.val
  width := fun v => a.high v - a.level v.val
  mark := fun v => a.mark v.val
  inc := z.inc
  vertex := z.vertex
  nonroot := z.nonroot
  inj := z.inj
  onto := z.onto
  incoming := by
    intro u
    apply (a.inside_iff _ _).mp
    by_cases hu : u = z.q.root
    · rw [inc,dif_neg (not_not.mpr hu)]
      exact ⟨le_rfl,Int.ofNat_le.mpr (a.range_nonempty _)⟩
    obtain ⟨e,rfl⟩ := z.onto u hu
    exact (z.endpoints e).2
  above := by
    intro u hu
    obtain ⟨e,rfl⟩ := z.onto u hu
    exact (a.inside_iff _ _).mp (z.endpoints e).1

theorem member (v : ↥a.bases) (i : ℤ) :
    (v,i) ∈ occurrences z.intervals ↔ a.inside v i := by
  rw [occurs,a.inside_iff]
  rfl

theorem identification : QuotientMap z.intervals a.original := by
  constructor
  · refine ⟨?_,?_,?_⟩
    · rintro ⟨v,i⟩ h
      exact (a.original_prop ((z.member _ _).mp h)).1
    · rintro ⟨v,i⟩ h ⟨w,j⟩ h' eq
      obtain ⟨_,hv,hi⟩ := a.original_prop ((z.member _ _).mp h)
      obtain ⟨_,hw,hj⟩ := a.original_prop ((z.member _ _).mp h')
      rw [eq] at hv hi
      exact Prod.ext (Subtype.ext (hv.symm.trans hw)) (hi.symm.trans hj)
    · intro x hx
      let y : ↥(vertices F) := ⟨x,hx⟩
      exact ⟨(a.point y,a.level x),(z.member _ _).mpr (a.is_inside y),a.original_at y⟩
  · intro e
    change s(a.original (z.q.parent (z.vertex e),z.inc (z.vertex e)),
        a.original (z.vertex e,z.inc (z.vertex e))) = _
    have h₁ : a.original (a.start e,z.inc (z.vertex e)) = e.val.1 := by
      rw [z.inc_edge]
      exact a.original_at (fstV e)
    have h₂ : a.original (a.finish e,z.inc (z.vertex e)) = e.val.2 := by
      rw [z.inc_edge,a.same_level]
      exact a.original_at (sndV e)
    rcases Sym2.eq_iff.mp (z.ends e) with hh|hh
    · exact Sym2.eq_iff.mpr (.inl ⟨by rw [hh.1,h₁],(congrArg (fun v => a.original (v,z.inc (z.vertex e))) hh.2).trans h₂⟩)
    · exact Sym2.eq_iff.mpr (.inr ⟨by rw [hh.1,h₂],(congrArg (fun v => a.original (v,z.inc (z.vertex e))) hh.2).trans h₁⟩)

end Frame
end AKSChecks.Sampling.Forest.Splices
end
