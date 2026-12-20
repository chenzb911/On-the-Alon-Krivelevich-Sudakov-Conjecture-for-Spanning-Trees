import TiltCut
import TiltTree
import AllCuts

/- Connectedness is taken in the sampled graph. Only vertices incident
to a retained edge can interact across a cut. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Tilt
open Draw Paired.Seeds
variable {n : ℕ}

open Routes Support Halving
variable {q D : ℝ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]

def Girth (F : SimpleGraph (Fin n)) (D : ℝ) (w : Ω n) :=
  ∀ y s, (cycles (unionGraph F w) y s).Nonempty → (n:ℝ) < (240*D)^s

theorem girth {w : Ω n} (hw : live (law F (D/q) D) w) :
    Girth F D (trim w) := by
  have hc : clear (cyclesAt F D) w := by
    by_contra hn
    simp [live,law,weight,hn] at hw
  exact good_girth F _ (fun v S hs => hc S (mem_biUnion.mpr ⟨v,mem_univ _,hs⟩))

theorem sparse (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] {D : ℝ}
    (hd : 1 ≤ D) (w : Ω n) (hw : Girth F D w) (red : Bool) (X Y : Finset (Fin n))
    (hs : (240*D)^(X ∪ Y).card ≤ (n:ℝ)) :
    ((block (arcs F red w) X Y).card:ℝ) ≤ 2*((X.card:ℝ)+Y.card) := by
  have hg (v : Fin n) (s : ℕ) (ht : (cycles (unionGraph F w) v s).Nonempty) :
      (X ∪ Y).card < s := by
    by_contra! h
    exact (not_le_of_gt (hw v s ht))
      ((pow_le_pow_right₀ (by linarith : 1 ≤ 240*D) h).trans hs)
  have ha (e) (he : e ∈ arcs F red w) : (unionGraph F w).Adj e.1 e.2 := by
    obtain ⟨hxy,he⟩ := (mem_filter.mp he).2
    exact ⟨hxy,fun h => code_ne_zero _ _ (he.symm.trans h)⟩
  have hsub : block (arcs F red w) X Y ⊆ block (arcs F red w) (X ∪ Y) (X ∪ Y) := by
    intro e he
    obtain ⟨ha,hx,hy⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨ha,mem_union_left _ hx,mem_union_right _ hy⟩
  have hh := (card_le_card hsub).trans ((sparse_arcs ha _ hg).trans
    (Nat.mul_le_mul_left _ (card_union_le X Y)))
  exact_mod_cast hh
theorem size_lower (hd : 1 ≤ D) (w : Ω n) (hg : Girth F D w) (X Y : Finset (Fin n))
    (hf : fails F D X Y w) : (n:ℝ) < (240*D)^(X ∪ Y).card := by
  by_contra! hs
  obtain ⟨r,hr,_,red,he⟩ := hf
  have ht := sparse F hd w hg red X Y hs
  rw [union_comm] at hs
  have ht' := sparse F hd w hg red Y X hs
  rw [add_comm (Y.card:ℝ)] at ht'
  have h := he.trans_le (max_le ht ht')
  unfold cutConstant at h
  linarith only [h, Nat.cast_nonneg (α := ℝ) X.card, Nat.cast_nonneg (α := ℝ) Y.card,
    show 0 ≤ D*X.card*Y.card/n by positivity,show 0 ≤ D/r^2*X.card by positivity,
    show 0 ≤ r*Y.card by positivity]

theorem connected (hD : 0 < D) (w : Ω n) (hw : ¬ BothCuts F D cutConstant w) :
    ∃ z ∈ Support.pairs (unionGraph F w), fails F D z.1 z.2 w := by
  by_contra! h
  apply hw
  intro red
  have hz (i j : Fin n) (ha : ¬ (unionGraph F w).Adj i j) : mat (arcs F red w) i j = 0 := by
    have hh : (i,j) ∉ arcs F red w := by
      intro he
      obtain ⟨hk,he'⟩ := (mem_filter.mp he).2
      exact ha ⟨hk,fun h => code_ne_zero _ _ (he'.symm.trans h)⟩
    exact if_neg hh
  constructor
  · apply cut_of_connected (unionGraph F w) hD _ hz
    intro z hmem r hr hu
    rw [entry_block]
    by_contra! hbad
    exact h z hmem ⟨r,hr,hu,red,lt_max_of_lt_left hbad⟩
  · apply cut_of_connected (unionGraph F w) hD _ (fun i j ha => hz j i (fun h => ha h.symm))
    intro z hmem r hr hu
    rw [sum_comm,entry_block]
    by_contra! hbad
    exact h z hmem ⟨r,hr,hu,red,lt_max_of_lt_right hbad⟩

def breachAt (D : ℝ) (m : ℕ) (w : Ω n) :=
  ∃ z ∈ eligible F D m, Joined (unionGraph F (trim w)) (support z) ∧ fails F D z.1 z.2 (trim w)

theorem cover (hd : 1 ≤ D) (w : Ω n)
    (hw : live (law F (D/q) D) w ∧ ¬ BothCuts F D cutConstant (trim w)) :
    ∃ m ∈ Ico 1 (n+1), live (law F (D/q) D) w ∧ breachAt F D m w := by
  obtain ⟨z,hz,hf⟩ := connected F (by linarith : 0 < D) _ hw.2
  obtain ⟨hn,hj⟩ := (mem_filter.mp hz).2
  have hm := card_pos.mpr hn
  have hmn : (support z).card ≤ n := by simpa using card_le_univ (support z)
  have hj' : Joined F (support z) := by
    intro R hr h₁ h₂
    obtain ⟨x,hx,y,hy,ha⟩ := hj R hr h₁ h₂
    exact ⟨x,hx,y,hy,ha.1⟩
  have he : z ∈ pairs F := mem_filter.mpr ⟨mem_univ _,hn,hj'⟩
  exact ⟨_,mem_Ico.mpr ⟨hm,Nat.lt_succ_of_le hmn⟩,hw.1,z,
    mem_filter.mpr ⟨he,rfl,size_lower F hd _ (girth F hw.1) _ _ hf⟩,hj,hf⟩

end AKSChecks.Arcs.Tilt
end