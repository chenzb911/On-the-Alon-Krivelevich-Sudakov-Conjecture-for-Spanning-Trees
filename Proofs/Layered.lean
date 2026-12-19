import Positions
import Kernels

/- Section 4 specialized to the matrix of a regular graph. The layer
counts are derived from the intervals, and the factorial product from
the actual incidence lists. -/
open Finset
noncomputable section
namespace AKSChecks.Messages.Realizes
open Data Data.TreeTypes Eliminate
variable {V E X T : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable {d : Data X T} {t : d.TreeTypes} {l : Layout V E} {q : Eliminate.Tree V}
variable (a : Realizes q l t)

def layers (u : V) := Icc (t.lo (a.kind u)) (t.lo (a.kind u) + t.width (a.kind u))
def support := univ.biUnion a.layers
def count (i : ℤ) : ℝ := ∑ u : V, if i ∈ a.layers u then 1 else 0

def index (l : Layout V E) (e : E) := (l.parent e,l.layer e)

omit [Fintype E] in
theorem count_mass : ∑ i ∈ a.support, a.count i = (a.mass:ℝ) := by
  rw [mass,Nat.cast_sum]
  unfold count
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  have hs : a.layers u ⊆ a.support := fun i hi => mem_biUnion.mpr ⟨u,mem_univ _,hi⟩
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul,mul_one]
  congr 1
  rw [layers,Int.card_Icc]
  omega

include a in
theorem full_list (e : E) :
    l.pos e < (Positions.block (index l) (index l e)).card := by
  classical
  let u := l.parent e
  have hc : a.vertex e ∈ q.kids u := mem_filter.mpr ⟨mem_univ _,a.nonroot e,a.par e⟩
  obtain ⟨s,hs⟩ := (a.slot u).surjective ⟨a.vertex e,hc⟩
  have hb := a.indexed u s
  simp only [hs,a.position,a.layer] at hb
  let K := (t.children (a.kind u) s.1).length
  let v (k : Fin K) := (a.slot u ⟨s.1,k⟩).val
  have hv (k : Fin K) : ∃ b, a.vertex b = v k :=
    a.onto _ (mem_filter.mp (a.slot u ⟨s.1,k⟩).property).2.1
  choose pick he using hv
  have hm (k : Fin K) : pick k ∈ Positions.block (index l) (index l e) := by
    have hk := (mem_filter.mp (a.slot u ⟨s.1,k⟩).property).2.2
    have hj := (a.indexed u ⟨s.1,k⟩).1
    apply mem_filter.mpr
    refine ⟨mem_univ _,Prod.ext ?_ ?_⟩
    · change l.parent (pick k) = u
      rw [← a.par,he]
      exact hk
    · change l.layer (pick k) = l.layer e
      rw [← a.layer (pick k),he,hb.1]
      exact hj
  have hinj : Function.Injective pick := by
    intro i j h
    have hx : v i = v j := (he i).symm.trans ((congrArg a.vertex h).trans (he j))
    have hy : (⟨s.1,i⟩ : Slots t (a.kind u)) = ⟨s.1,j⟩ :=
      (a.slot u).injective (Subtype.ext hx)
    exact eq_of_heq (Sigma.mk.inj hy).2
  have hcard := card_le_card_of_injOn pick (s := univ) (fun k _ => hm k) hinj.injOn
  rw [card_univ,Fintype.card_fin] at hcard
  rw [hb.2.1]
  exact lt_of_lt_of_le s.2.isLt hcard

def majorant (l : Layout V E) (deg : V × ℤ → ℕ) :=
  ∏ i ∈ univ.image (index l), ((deg i).factorial:ℝ)

include a in
theorem position_control (deg : V × ℤ → ℕ)
    (hu : ∀ i, (Positions.block (index l) i).card ≤ deg i) :
    (∏ e, ((Positions.block (index l) (index l e)).card:ℝ)) ≤
      Real.exp (Fintype.card E) * positions l ∧ positions l ≤ majorant l deg :=
  Positions.bounds (index l) l.pos a.full_list
    (fun b c h => l.slot b c (congrArg Prod.fst h) (congrArg Prod.snd h)) deg hu

theorem regular_graph {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d' : Data (Fin n) T} {t' : d'.TreeTypes} (b : Realizes q l t')
    {Z J : Finset ℤ} {H : ℕ} (cover : t'.Covers Z J H)
    (hn : 0 < n) (hk : 0 < k) (reg : G.IsRegularOfDegree k)
    (hw : d'.W = W G k) {lam : ℝ} (spec : Trees.spectral G lam)
    (hd : 0 < d'.δ) (h1 : d'.δ ≤ 1)
    (hs : 2*((lam / k)^2 + (1/(n:ℝ))^2) ≤ d'.δ^2)
    (hu : ∀ j, d'.u j = Profile.smooth b.support b.count j / n)
    (deg : V × ℤ → ℕ) (hg : ∀ i, (Positions.block (index l) i).card ≤ deg i)
    (size : b.mass ≤ 2*Fintype.card E) :
    ‖l.legalSum univ b.raw‖ ≤
      n * ((1024:ℝ)^2 * Real.exp 48)^(Fintype.card E) * majorant l deg * gains d' l := by
  have he : d'.n = n := by simp [Data.n]
  rw [← he]
  apply b.tau_estimate cover b.support b.count _ _ _ _ _ hd h1 _ _ _ (b.position_control deg hg).2 size
  · rw [he]; exact_mod_cast hn
  · intro i _
    unfold count
    exact sum_nonneg (fun _ _ => by split <;> norm_num)
  · rw [b.count_mass]
    exact_mod_cast size
  · simpa only [he] using hu
  · rw [hw]
    exact Kernels.row G hn hk reg
  · rw [hw]
    exact Kernels.message_bound G hn hk reg spec hs

end AKSChecks.Messages.Realizes
end
