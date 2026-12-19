import HalvingNorm

/- Iterate down to the first degree scale at most 2 D^12. A natural
upper bound on the current real scale decreases at every step. -/
noncomputable section
namespace AKSChecks.Arcs.Thin
open Paired Rings
variable {n : ℕ} {C D q q₀ : ℝ}
  {G F H : SimpleGraph (Fin n)} [DecidableRel F.Adj] [DecidableRel H.Adj]

theorem degree_step (hc : 1 ≤ C) (hq : 1 ≤ q) (h : Balanced F q D (loss C q))
    (he : ∀ v, |(H.degree v:ℝ) - (F.degree v:ℝ)/2| ≤ q^(2/3:ℝ)) (v : Fin n) :
    |(H.degree v:ℝ)/(q/2) - 1| ≤ loss C q + increment C q := by
  have hp : 0 < q := by linarith
  rw [show (H.degree v:ℝ)/(q/2) - 1 =
    (F.degree v:ℝ)/q - 1 + 2/q * ((H.degree v:ℝ) - (F.degree v:ℝ)/2) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2/q)]
  exact add_le_add (h.deg v)
    ((mul_le_mul_of_nonneg_left (he v) (by positivity)).trans (degree_error hc hq))

theorem halvable (hc : 1 ≤ C) (hD : 3200*C ≤ D) (hq : D^12 ≤ q)
    (hq₀ : q₀ ≤ D) (hh : Halving C q₀) (h : Balanced F q D (loss C q)) :
    ∃ H : SimpleGraph (Fin n), ∃ _ : DecidableRel H.Adj, H ≤ F ∧
      Balanced H (q/2) D (loss C (q/2)) := by
  have ht := threshold hc hD
  have hd : 0 < D := by linarith
  have hp : 0 < q := by linarith
  have hm (v : Fin n) : (F.degree v:ℝ) ≤ 2*q := by
    linarith [(h.degrees hp (error_small hc hD hq) v).2]
  obtain ⟨H,hH,hs,he,hsp⟩ := hh q (by linarith) n F hm
  have ht' : Balanced H (q/2) D (loss C q + increment C q) :=
    ⟨degree_step hc (by linarith) h he,spec_step hc hd hp h hsp⟩
  have hc' : 0 < C := by linarith
  exact ⟨H,hH,hs,ht'.mono hd (by unfold loss increment; positivity) (loss_step hc hp)⟩

def Obtained (G : SimpleGraph (Fin n)) (D : ℝ) : Prop :=
  ∃ (F : SimpleGraph (Fin n)) (q : ℝ), ∃ _ : DecidableRel F.Adj, F ≤ G ∧
    Prepared F q D ∧ 100*D ≤ q ∧ q ≤ 2*D^12 ∧
    ∀ v, 31*q/32 ≤ (F.degree v:ℝ) ∧ (F.degree v:ℝ) ≤ 33*q/32

theorem iterate (hn : 0 < n) (hc : 1 ≤ C) (hD : 3200*C ≤ D)
    (hq₀ : q₀ ≤ D) (hh : Halving C q₀) (m : ℕ) (hm : q ≤ m) (hq : D^12 ≤ q)
    (h : Balanced F q D (loss C q)) (hF : F ≤ G) : Obtained G D := by
  have ht := threshold hc hD
  have hc' : 0 < C := by linarith
  have hd : 0 < D := by linarith
  induction m generalizing q F with
  | zero => simp only [Nat.cast_zero] at hm; linarith
  | succ m ih =>
    by_cases hstop : q ≤ 2*D^12
    · have hp : 0 < q := by linarith
      have he := error_small hc hD hq
      exact ⟨F,q,_,hF,h.prepared hn hd hp (by unfold loss; positivity)
        (loss_small hc hD hq) he,ht.trans hq,hstop,h.degrees hp he⟩
    obtain ⟨H,hH,hs,hb⟩ := halvable hc hD hq hq₀ hh h
    rw [Nat.cast_succ] at hm
    exact ih (by linarith) (by linarith) hb (hs.trans hF)

end AKSChecks.Arcs.Thin
end
