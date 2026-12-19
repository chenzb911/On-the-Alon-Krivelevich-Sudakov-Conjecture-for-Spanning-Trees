import Signatures

/- Use only the subtree descriptions that occur in the given finite
tree. Equal descriptions in the same height and incoming layer
are collected once. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Messages.OrderedTree
open Data Eliminate
variable {V E : Type} [Fintype V] [DecidableEq V] {q : Eliminate.Tree V} {l : Layout V E}
  (a : OrderedTree q l) {n : ℕ} (W : Fin n → Fin n → ℂ) (ρ : ℝ)

def intervals (l : Layout V E) (v : V) := Icc (l.lo v) (l.lo v + l.width v)
def population (l : Layout V E) (j : ℤ) : ℝ := ∑ u, if j ∈ intervals l u then 1 else 0
def domain (l : Layout V E) := univ.biUnion (intervals l)

def data : Data (Fin n) Signature where
  δ := ρ
  u := fun j => Profile.smooth (domain l) (population l) j / n
  q := 512 / 1024^2
  K := univ.sup l.width + 1
  W := W
  types := fun j r => (univ.filter fun v => a.inc v = j ∧ a.ht v = r).image a.code
  g := fun _ _ _ _ => 0

theorem belongs (u : V) : a.code u ∈ (a.data W ρ).types (a.inc u) (a.ht u) :=
  mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩,rfl⟩

theorem lookup {t : Signature} {j : ℤ} {r : ℕ} (h : t ∈ (a.data W ρ).types j r) :
    ∃ u, a.inc u = j ∧ a.ht u = r ∧ a.code u = t := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  exact ⟨u,(mem_filter.mp hu).2.1,(mem_filter.mp hu).2.2,rfl⟩

def types : (a.data W ρ).TreeTypes where
  width := Signature.width
  lo := Signature.lo
  mark := Signature.mark
  children := Signature.kids
  P := Fintype.card V
  short := by
    intro j r t ht
    obtain ⟨u,_,_,rfl⟩ := a.lookup W ρ ht
    rw [(a.spec u).2.1]
    exact Nat.lt_succ_of_le (le_sup (f := l.width) (mem_univ u))
  incoming := by
    intro j r t ht
    obtain ⟨u,rfl,_,rfl⟩ := a.lookup W ρ ht
    rw [(a.spec u).1,(a.spec u).2.1]
    exact a.incoming u
  unique := by
    intro j r t ht s hs hw hl hm hc
    obtain ⟨u,_,_,rfl⟩ := a.lookup W ρ ht
    obtain ⟨v,_,_,rfl⟩ := a.lookup W ρ hs
    apply Signature.ext hl hw hm
    intro i
    by_cases hi : i ≤ (a.code u).width
    · exact hc i hi
    · rw [a.out u i hi,a.out v i (hw ▸ hi)]
  below := by
    intro j r t ht i hi
    obtain ⟨u,rfl,rfl,rfl⟩ := a.lookup W ρ ht
    rw [(a.spec u).2.1] at hi
    rw [a.list_eq u i hi,List.length_ofFn,(a.spec u).1]
    refine ⟨a.count_bound u i hi,?_⟩
    intro z hz
    obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hz
    refine ⟨a.shorter u i hi b,?_⟩
    have hl : a.inc (a.child u i hi b) = l.lo u + i :=
      (a.indexed u ⟨⟨i,Nat.lt_succ_of_le hi⟩,b⟩).1
    rw [← hl]
    exact a.belongs W ρ _
  height := by
    intro j r t ht
    obtain ⟨u,_,hr,rfl⟩ := a.lookup W ρ ht
    obtain ⟨⟨i,b⟩,hb⟩ := a.longest u r hr
    have hi := Nat.le_of_lt_succ i.isLt
    refine ⟨i,by rw [(a.spec u).2.1]; exact hi,?_⟩
    rw [a.list_eq u i hi]
    exact ⟨_,List.mem_ofFn.mpr ⟨b,rfl⟩,hb⟩

theorem covers : (a.types W ρ).Covers (univ.biUnion l.sites) (univ.image a.inc) (univ.sup a.ht + 1) := by
  constructor
  · intro j r t ht
    obtain ⟨u,_,_,rfl⟩ := a.lookup W ρ ht
    change doubled (a.code u).lo (a.code u).width (a.code u).mark ⊆ _
    rw [(a.spec u).1,(a.spec u).2.1,(a.spec u).2.2]
    exact subset_biUnion_of_mem l.sites (mem_univ u)
  · rintro j r ⟨t,ht⟩
    obtain ⟨u,rfl,rfl,_⟩ := a.lookup W ρ ht
    exact ⟨mem_image_of_mem _ (mem_univ u),Nat.lt_succ_of_le (le_sup (f := a.ht) (mem_univ u))⟩

end AKSChecks.Messages.OrderedTree
end
