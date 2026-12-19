import SampleReduction

/- Keep the size of the regular factor in the conclusion. This also
records the normalized adjacency bound on the full Euclidean space. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs
open Sampling Routes Paired Kernels Reduction Trees
variable {n k : ℕ} {A : Edges n} {D E c : ℝ} {G H : SimpleGraph (Fin n)}

theorem precise_factor (hd : 4 ≤ D) (he : 1 ≤ E) (hl : 12*E ≤ D)
    (ho : Oriented A) (h : Corrected A D E) :
    ∃ (H : SimpleGraph (Fin n)) (k : ℕ) (_ : DecidableRel H.Adj),
      H ≤ graph A ho ∧ D ≤ k ∧ |(k:ℝ) - 2*D| ≤ 8*E ∧ H.IsRegularOfDegree k ∧
      spectral H (16*E) := by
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
  refine ⟨graph S ho',2*a,inferInstance,?_,hk,?_,graph_regular ho' hr hc,
    factor_spectrum ho' hs he0 h.close (loss_bound hs hu hr hc)⟩
  · exact graph_sub ho' hs (fun _ he => .inl he)
  · rw [sub_mul,one_mul,mul_assoc,div_mul_cancel₀ _ hd0.ne'] at ha
    push_cast
    exact abs_le.mpr ⟨by linarith,by linarith⟩

def Normalized (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (k : ℕ) (δ : ℝ) :=
  ∀ f, sqMass (op (fun i j => walk H k i j - 1/(n:ℝ)) f) ≤ δ^2 * sqMass f

theorem normalized_iff [DecidableRel H.Adj] {δ : ℝ} (hn : 0 < n) (hk : 0 < k)
    (hr : H.IsRegularOfDegree k) : Normalized H k δ ↔ spectral H (δ*k) := by
  have hm (f : Fin n → ℝ) : sqMass (op (fun i j => walk H k i j - 1/(n:ℝ)) f) =
      sqMass (op (H.adjMatrix ℝ) (deviation f)) / (k:ℝ)^2 := by
    rw [centered_walk H hk hr,scale_mass,div_pow,one_pow,one_div,inv_mul_eq_div]
  constructor
  · intro h f hf
    have hz : deviation f = f := by ext; simp [deviation,hf]
    have he := h f
    rw [hm,hz,div_le_iff₀ (by positivity),mul_right_comm] at he
    rw [mul_pow]
    exact he
  · intro h f
    rw [hm,div_le_iff₀ (by positivity),mul_right_comm,← mul_pow]
    have he : sqMass (op (H.adjMatrix ℝ) (deviation f)) ≤ (δ*k)^2 * sqMass (deviation f) :=
      h _ (dev_sum hn _)
    exact he.trans (mul_le_mul_of_nonneg_left (dev_bound hn _) (sq_nonneg _))

theorem Sample.precise (h : Sample G A D c) (hn : 0 < n) (hc : 1 ≤ c) (hd : 4 ≤ D)
    (hl : (12*c)^2 ≤ D) :
    ∃ (H : SimpleGraph (Fin n)) (k : ℕ) (_ : DecidableRel H.Adj),
      H ≤ G ∧ |(k:ℝ) - 2*D| ≤ 8*(c*Real.sqrt D) ∧ Controlled H k (16*c) D ∧
      Normalized H k (16*c/Real.sqrt D) := by
  have hd0 : 0 < D := by linarith
  have hc0 : 0 < c := by linarith
  have hd1 : 1 ≤ Real.sqrt D := (Real.le_sqrt (by norm_num) hd0.le).mpr (by linarith)
  have he : 12*(c*Real.sqrt D) ≤ D := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ((Real.le_sqrt (by positivity) hd0.le).mpr hl)
      (Real.sqrt_nonneg D)).trans_eq (Real.mul_self_sqrt hd0.le)
  obtain ⟨H,k,dec,hs,hk,hsz,hr,hp⟩ := precise_factor hd (one_le_mul_of_one_le_of_one_le hc hd1)
    he h.orient h.ready
  have hsub : graph A h.orient ≤ G := graph_sub _ (Subset.rfl) h.sub
  have hspec : spectral H ((16*c/Real.sqrt D)*k) := by
    apply spectral_mono H (by positivity : 0 ≤ 16*(c*Real.sqrt D)) _ hp
    apply le_trans _ (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 16*c/Real.sqrt D))
    apply le_of_eq
    field_simp
    rw [mul_assoc,mul_assoc,Real.mul_self_sqrt hd0.le,mul_assoc]
  have hk0 : 0 < k := by exact_mod_cast hd0.trans_le hk
  refine ⟨H,k,dec,hs.trans hsub,hsz,⟨hk,hr,hspec,?_,?_⟩,(normalized_iff hn hk0 hr).mpr hspec⟩
  · exact fun y s hy => h.girth y s (hy.mono (cycles_mono hs y s))
  · intro y s hy hs'
    have hlog := Real.log_nonneg (by linarith : 1 ≤ D)
    exact (Nat.cast_le.mpr (card_le_card (cycles_mono hs y s))).trans
      ((h.counts y s hy hs').trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hc0.le (by linarith : c ≤ 16*c) _) (by positivity)))

def PreciseHostLemma : Prop :=
  ∃ (C : ℝ) (D₀ : ℕ), 1 ≤ C ∧ ∀ n D d : ℕ, 0 < n → D₀ ≤ D → 0 < d →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsRegularOfDegree d → Normalized G d (1/(100*D)) →
      ∃ (H : SimpleGraph (Fin n)) (k : ℕ) (_ : DecidableRel H.Adj),
        H ≤ G ∧ |(k:ℝ) - 2*D| ≤ C*Real.sqrt D ∧ Controlled H k C D ∧
        Normalized H k (C/Real.sqrt D)

theorem precise_host_from_sample (h : SamplingLemma) : PreciseHostLemma := by
  obtain ⟨c,D₀,hc,h⟩ := h
  refine ⟨16*c,max (max D₀ 4) ⌈(12*c)^2⌉₊,by linarith,?_⟩
  intro n D d hn hD hd G idec reg spec
  have h4 : 4 ≤ D := by omega
  have hh : (12*c)^2 ≤ D := Nat.le_ceil _ |>.trans
    (Nat.cast_le.mpr (show ⌈(12*c)^2⌉₊ ≤ D by omega))
  have hs : spectral G ((d:ℝ)/(100*D)) := by
    rw [div_eq_mul_one_div,mul_comm]
    exact (normalized_iff hn hd reg).mp spec
  obtain ⟨A,ha⟩ := h n D d hn (by omega) h4 (degree_lower hn hd reg (by omega) hs) G reg hs
  obtain ⟨H,k,inst,hsub,hsize,hrest⟩ := ha.precise hn hc (by exact_mod_cast h4) hh
  refine ⟨H,k,inst,hsub,hsize.trans ?_,hrest⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

theorem PreciseHostLemma.host (h : PreciseHostLemma) : HostLemma := by
  obtain ⟨C,D₀,hc,h⟩ := h
  refine ⟨C,D₀,by linarith,?_⟩
  intro n D d hn hD hd G dec hr hs
  have hv := (normalized_iff (δ := 1/(100*D)) hn hd hr).mpr
    (by rw [mul_comm,← div_eq_mul_one_div]; exact hs)
  obtain ⟨H,k,inst,hsub,_,hcontrol,_⟩ := h n D d hn hD hd G hr hv
  exact ⟨H,k,inst,hsub,hcontrol⟩

end AKSChecks.Arcs
end
