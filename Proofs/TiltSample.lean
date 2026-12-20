import TiltSelect
import PreRegular
import SampleReduction

/- One oriented matrix suffices. Its row and column errors are already
of order sqrt D, so the regular factor is obtained by deletion alone. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Tilt
open Draw Paired.Seeds
variable {n : ℕ}

open Grid Rings
variable {F : SimpleGraph (Fin n)} [DecidableRel F.Adj] {q D : ℝ}

theorem arcs_trim (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (w : Ω n) :
    arcs F true (trim w) = arcs F true w := by
  have h (i : Edge n) (b : Bool) : trim w i = code true b ↔ w i = code true b := by
    unfold trim
    split
    · rfl
    · rename_i hn
      exact iff_of_false (Ne.symm (code_ne_zero _ _))
        (by intro he; apply hn; rw [he]; cases b <;> decide)
  ext e
  simp only [arcs,mem_filter,h]

def constant : ℝ := max cycleConstant (normConstant cutConstant)

theorem constant_large : 100 ≤ constant := by
  apply le_trans _ (le_max_right _ _)
  norm_num [normConstant,cutConstant]

theorem chosen (a : Setup F q D) (hd : 10000 ≤ D) {w : Ω n}
    (hw : live (law F (D/q) D) w) (hc : CycleCounts F D cycleConstant (trim w))
    (hk : BothCuts F D cutConstant (trim w)) (hl : LightTests F (D/q) D w) :
    Sample F (arcs F true (trim w)) D constant := by
  have hd' : 1 ≤ D := by linarith
  have hs : 100 ≤ Real.sqrt D := (Real.le_sqrt (by norm_num) a.prep.dpos.le).mpr (by linarith)
  have hm : 100 * Real.sqrt D ≤ D := (mul_le_mul_of_nonneg_right hs
    (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt a.prep.dpos.le)
  have he : 100 * Real.sqrt D ≤ constant * Real.sqrt D :=
    mul_le_mul_of_nonneg_right constant_large (Real.sqrt_nonneg _)
  have hdg (v : Fin n) (out : Bool) :
      |deg F (trim w) v true out - D| ≤ 100*Real.sqrt D := by
    simpa only [deg_sum,arcs_trim] using deg_close a hw v out
  have hu (v : Fin n) (out : Bool) : deg F (trim w) v true out ≤ 2*D := by
    linarith [(abs_le.mp (hdg v out)).2]
  have ho := orient_sub (arcs_oriented F (trim w)) subset_union_left
  have hsub : graph _ ho ≤ unionGraph F (trim w) :=
    graph_sub ho subset_union_left (fun _ he' => arcs_sub F (trim w) (.inl he'))
  refine ⟨fun _ h => (mem_filter.mp h).2.1,ho,⟨?_,?_,⟨?_,?_⟩,?_⟩,?_,?_⟩
  · intro v; rw [← deg_row]; linarith [(abs_le.mp (hdg v true)).1]
  · intro v; rw [← deg_col]; linarith [(abs_le.mp (hdg v false)).1]
  · intro v; rw [← deg_row]; linarith [(abs_le.mp (hdg v true)).2]
  · intro v; rw [← deg_col]; linarith [(abs_le.mp (hdg v false)).2]
  · have hl' : ∀ f ∈ ball n, ∀ g ∈ ball n,
        |fluctuation F (D/q) true (light D f g) (trim w)| ≤ 10000*Real.sqrt D*n := by
      simpa only [fluctuation,arcs_trim] using hl true
    have hn : Close (arcs F true (trim w)) D (normConstant cutConstant * Real.sqrt D) :=
      norm_bound _ (grid_close a.prep hd' (by norm_num [cutConstant]) true hu hk hl')
    intro f
    exact (hn f).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by unfold normConstant cutConstant; positivity)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) _)
      (sum_nonneg fun _ _ => sq_nonneg _))
  · exact fun y s hy => girth F hw y s (hy.mono (cycles_mono hsub y s))
  intro y s hy hn
  have hlog := Real.log_nonneg hd'
  exact (Nat.cast_le.mpr (card_le_card (cycles_mono hsub y s))).trans
    ((hc y s hy hn).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by unfold cycleConstant; positivity) (le_max_left _ _) _) (by positivity)))

theorem sampling : SamplingLemma := by
  refine ⟨constant,10000,by linarith [constant_large],?_⟩
  intro n D d hn hD _ hdeg G _ hr hs
  have hd : 10000 ≤ (D:ℝ) := by exact_mod_cast hD
  have hq : 100*(D:ℝ) ≤ d := by exact_mod_cast hdeg
  have hd' : 0 < (D:ℝ) := by linarith
  have hq' : 0 < (d:ℝ) := by linarith
  have ha : Thin.Balanced G d D 0 := by
    constructor
    · intro v; rw [hr.degree_eq,div_self hq'.ne',sub_self,abs_zero]
    · intro f
      rw [add_zero]
      exact Thin.normalized_spec G hn (by omega) hr hs f
  have a : Setup G d D := by
    refine ⟨ha.prepared hn hd' hq' le_rfl (by positivity) (by norm_num),
      ⟨by positivity,?_⟩,?_⟩
    · rw [← mul_div_assoc,div_le_iff₀ hq']; linarith
    · intro v; rw [hr.degree_eq,mul_div_cancel₀ _ hq'.ne']
  have h3 : 3 ≤ n := by
    have hlt := G.degree_lt_card_verts ⟨0,hn⟩
    rw [hr _,Fintype.card_fin] at hlt
    omega
  obtain ⟨w,hw,hc,hk,hl⟩ := select a h3 (by linarith) (by linarith)
  exact ⟨_,chosen a hd hw hc hk hl⟩

end AKSChecks.Arcs.Tilt
end
