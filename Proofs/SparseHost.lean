import ArcSpectrum
import MainReduction

/- Reduce the host construction to the oriented matrix after degree
correction. This step includes the floor, unit capacities and passage
of the cycle bounds to the selected subgraph. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs
open Sampling Routes Paired Kernels Reduction
variable {n a : ℕ} {A : Edges n} {D E c : ℝ} {G : SimpleGraph (Fin n)}

structure Corrected (A : Edges n) (D E : ℝ) : Prop where
  rows : ∀ i, D-E ≤ (row A i).card
  cols : ∀ j, D-E ≤ (col A j).card
  upper : Small A (D+E)
  close : Close A D E

theorem factor_round (he : 1 ≤ E) (hl : 12*E ≤ D) :
    ∃ a : ℕ, D ≤ (2*a:ℕ) ∧ (a:ℝ) ≤ (1-3*(E/D))*D ∧ D+E ≤ a+5*E := by
  have hd0 : 0 < D := by linarith
  let a := ⌊D-3*E⌋₊
  have hh : (a:ℝ) ≤ D-3*E := Nat.floor_le (by linarith)
  have h' : D-3*E < (a:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨a,?_,?_,by linarith⟩
  · push_cast
    linarith
  · rw [sub_mul,one_mul,mul_assoc,div_mul_cancel₀ _ hd0.ne']
    exact hh

theorem corrected_factor (hd : 4 ≤ D) (he : 1 ≤ E) (hl : 12*E ≤ D)
    (ho : Oriented A) (h : Corrected A D E) :
    ∃ (H : SimpleGraph (Fin n)) (k : ℕ) (_ : DecidableRel H.Adj),
      H ≤ graph A ho ∧ D ≤ k ∧ H.IsRegularOfDegree k ∧ Trees.spectral H (16*E) := by
  have hd0 : 0 < D := by linarith
  have he0 : 0 ≤ E := by linarith
  obtain ⟨a,hk,ha,hb⟩ := factor_round he hl
  have hx : 0 ≤ E/D := by positivity
  have hξ : E/D ≤ 1/4 := (div_le_iff₀ hd0).mpr (by linarith)
  have heq : (1-E/D)*D = D-E := by rw [sub_mul,one_mul,div_mul_cancel₀ _ hd0.ne']
  have hm := mixing (show Close A D (E/D*D) by rw [div_mul_cancel₀ _ hd0.ne']; exact h.close) hd0.le hx
  obtain ⟨S,hs,hr,hc⟩ := regular_factor hd0 hx hξ
    (fun i => heq.trans_le (h.rows i)) (fun j => heq.trans_le (h.cols j)) hm ha
  have hu : Small A (a+5*E) := ⟨fun i => (h.upper.1 i).trans hb,fun j => (h.upper.2 j).trans hb⟩
  have ho' := orient_sub ho hs
  refine ⟨graph S ho',2*a,inferInstance,?_,hk,graph_regular ho' hr hc,
    factor_spectrum ho' hs he0 h.close (loss_bound hs hu hr hc)⟩
  exact graph_sub ho' hs (fun _ he => .inl he)

structure Sample (G : SimpleGraph (Fin n)) (A : Edges n) (D c : ℝ) : Prop where
  sub : ∀ e ∈ A, G.Adj e.1 e.2
  orient : Oriented A
  ready : Corrected A D (c*Real.sqrt D)
  girth : ∀ y s, (cycles (graph A orient) y s).Nonempty → (n:ℝ) < (240*D)^s
  counts : ∀ y s, (n:ℝ) < (240*D)^s → s ≤ n →
    ((cycles (graph A orient) y s).card:ℝ) ≤ c^s * (D^s / n + (Real.log D)^s)

theorem Sample.finish (h : Sample G A D c) (hc : 1 ≤ c) (hd : 4 ≤ D) (hl : (12*c)^2 ≤ D) :
    ∃ (H : SimpleGraph (Fin n)) (k : ℕ) (_ : DecidableRel H.Adj),
      H ≤ G ∧ Controlled H k (16*c) D := by
  have hd0 : 0 < D := by linarith
  have hc0 : 0 < c := by linarith
  have hd1 : 1 ≤ Real.sqrt D := (Real.le_sqrt (by norm_num) hd0.le).mpr (by linarith)
  have he : 12*(c*Real.sqrt D) ≤ D := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ((Real.le_sqrt (by positivity) hd0.le).mpr hl)
      (Real.sqrt_nonneg D)).trans_eq (Real.mul_self_sqrt hd0.le)
  obtain ⟨H,k,dec,hs,hk,hr,hp⟩ := corrected_factor hd (one_le_mul_of_one_le_of_one_le hc hd1)
    he h.orient h.ready
  have hsub : graph A h.orient ≤ G := graph_sub _ (Subset.rfl) h.sub
  refine ⟨H,k,dec,hs.trans hsub,hk,hr,?_,?_,?_⟩
  · apply spectral_mono H (by positivity : 0 ≤ 16*(c*Real.sqrt D)) _ hp
    apply le_trans _ (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 16*c/Real.sqrt D))
    apply le_of_eq
    field_simp
    rw [mul_assoc,mul_assoc,Real.mul_self_sqrt hd0.le,mul_assoc]
  · exact fun y s hy => h.girth y s (hy.mono (cycles_mono hs y s))
  · intro y s hy hn
    have hlog := Real.log_nonneg (by linarith : 1 ≤ D)
    exact (Nat.cast_le.mpr (card_le_card (cycles_mono hs y s))).trans
      ((h.counts y s hy hn).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hc0.le (by linarith : c ≤ 16*c) _) (by positivity)))

end AKSChecks.Arcs
end
