import CountCuts
import ConditionalCut
import ConnectedCut
import SparseSmall
import CycleMarkov

/- All cuts in one union bound. The girth condition absorbs the choice
of a root on small supports. Large supports use the binomial estimate. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw
open Rings Support Halving
variable {n : ℕ} {q D : ℝ}

theorem budget {z : ℝ} (hz : 1 ≤ z) (m : ℕ) :
    ((100*z)^25)^m * (1/(100*z)^100)^m ≤ (1/100:ℝ)^m := by
  have hp : 1 ≤ 100*z := by linarith
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  have h := mul_le_mul_of_nonneg_left (show 100 ≤ 100*z by linarith)
    (show 0 ≤ (100*z)^25 by positivity)
  rw [← pow_succ] at h
  exact h.trans (pow_le_pow_right₀ hp (by decide))

variable (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]

theorem must_be_large (hd : 1 ≤ D) (w : Ω n) (hg : good F D w) (X Y : Finset (Fin n))
    (hf : fails F D X Y w) : (n:ℝ) < (240*D)^(X ∪ Y).card := by
  by_contra! hs
  obtain ⟨r,hr,_,red,he⟩ := hf
  have ht := sparse_small F hd w hg red X Y hs
  rw [union_comm] at hs
  have ht' := sparse_small F hd w hg red Y X hs
  rw [add_comm (Y.card:ℝ)] at ht'
  have h := he.trans_le (max_le ht ht')
  unfold cutConstant at h
  linarith only [h, Nat.cast_nonneg (α := ℝ) X.card, Nat.cast_nonneg (α := ℝ) Y.card,
    show 0 ≤ D*X.card*Y.card/n by positivity,show 0 ≤ D/r^2*X.card by positivity,
    show 0 ≤ r*Y.card by positivity]

def breach (D : ℝ) (m : ℕ) (w : Ω n) :=
  ∃ z ∈ eligible F D m, good F D w ∧ fails F D z.1 z.2 w

theorem breach_bound (a : Prepared F q D) (hD : 10^60 ≤ D) (hq : 100*D ≤ q)
    (hu : q ≤ 2*D^12) (hi : Included (D/q) (good F D)) {m : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    prob (D/q) (breach F D m) ≤ (1/100:ℝ)^m * prob (D/q) (good F D) := by
  have hp := a.qpos
  have hd : 1 ≤ D := by linarith
  have h₀ : 0 ≤ D/q := by positivity
  have h₁ : 4*(D/q) ≤ 1 := by rw [← mul_div_assoc,div_le_iff₀ hp]; linarith
  have hg : 0 ≤ prob (D/q) (good F D) := ProductLaw.nonneg _ (pos_dist h₀ h₁) _
  let z := min D ((n:ℝ)/m)
  have hz : 1 ≤ z := le_min hd ((one_le_div (by positivity : 0 < (m:ℝ))).mpr (by exact_mod_cast hmn))
  apply (union_mass h₀ h₁ (eligible F D m) (breach F D m)
    (fun b w => good F D w ∧ fails F D b.1 b.2 w) (fun _ h => h)).trans
  apply le_trans (b := ∑ _ ∈ eligible F D m, (1/(100*z)^100)^m * prob (D/q) (good F D))
  · apply sum_le_sum
    intro b hb
    have he : (b.1 ∪ b.2).card = m := (mem_filter.mp hb).2.1
    have h := cut_tail F a hD hq (good F D) hi b.1 b.2 (by rw [he]; exact hm)
    rw [he] at h
    exact h
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hg
  exact (mul_le_mul_of_nonneg_right (number F a hd (by linarith) hu hm hmn)
    (by positivity : 0 ≤ (1/(100*z)^100)^m)).trans (budget hz m)

theorem breach_cover (hd : 1 ≤ D) (w : Ω n)
    (hw : good F D w ∧ ¬ BothCuts F D cutConstant w) :
    ∃ m ∈ Ico 1 (n+1), breach F D m w := by
  obtain ⟨b,hb,hf⟩ := fail_connected F (by linarith : 0 < D) w hw.2
  have hm := card_pos.mpr (mem_filter.mp hb).2.1
  have hmn : (support b).card ≤ n := by simpa using card_le_univ (support b)
  exact ⟨_,mem_Ico.mpr ⟨hm,Nat.lt_succ_of_le hmn⟩,b,
    mem_filter.mpr ⟨hb,rfl,must_be_large F hd w hw.1 _ _ hf⟩,hw.1,hf⟩

theorem all_cuts : CutLaw := by
  refine ⟨cutConstant,by norm_num [cutConstant],?_⟩
  intro n G inst q D a hq hu hd hi
  have hp := a.qpos
  have hD : 1 ≤ D := by linarith
  have h₀ : 0 ≤ D/q := by positivity
  have h₁ : 4*(D/q) ≤ 1 := by rw [← mul_div_assoc,div_le_iff₀ hp]; linarith
  have hg : 0 ≤ prob (D/q) (good G D) := ProductLaw.nonneg _ (pos_dist h₀ h₁) _
  apply (union_mass h₀ h₁ (Ico 1 (n+1)) _ (breach G D) (breach_cover G hD)).trans
  apply le_trans (b := ∑ i ∈ Ico 1 (n+1), (1/100:ℝ)^i * prob (D/q) (good G D))
  · apply sum_le_sum
    intro i ht
    exact breach_bound G a hd hq hu hi (mem_Ico.mp ht).1 (Nat.le_of_lt_succ (mem_Ico.mp ht).2)
  rw [← sum_mul,div_eq_inv_mul (prob (D/q) (good G D))]
  apply mul_le_mul_of_nonneg_right _ hg
  exact (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans (by norm_num)

end AKSChecks.Arcs.Draw
end
