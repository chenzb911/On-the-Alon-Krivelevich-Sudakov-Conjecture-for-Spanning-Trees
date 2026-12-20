import Fees

/- The two quantitative obligations for the actual seed process are
isolated below. Neither a switch law nor a successful strategy is an
input to this reduction. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports
open Geometry Geometry.Rooting Paired Multicut
variable {V : Type*} [DecidableEq V] [Fintype V] (q : Eliminate.Tree V) (U : Finset V)
variable {n d : ℕ} (o : Fin n) (a : Atlas n d) (F : Finset (V × V))
variable (γ : V → ℝ) (b : V → ℕ) (size : V → ℝ)
variable (B : Type*) (X : B → Type*) [DecidableEq B] [Fintype B]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
local notation "Q" => tree q U

def nonzeroEvent := univ.filter fun w : V → Seed n d => signedValue q a F U (simulate q o U w) ≠ 0
def used (r : Record V V) := relevant (Q) γ (fun w => conflicts a F (simulate q o U w))
    (nonzeroEvent q U o a F) r
def paid (r : Record V V) := play q U o a F γ r (fee q γ r b size)

structure Estimates (rate : ℝ) : Prop where
  forks : ∀ r, used q U o a F γ r → ForkCap q U o a F γ r b size rate
  segments : ∀ r, used q U o a F γ r → ∀ S,
    (paid q U o a F γ b size r).Completion (initial q o) S →
    Nonempty (Process.Accounting (paid q U o a F γ b size r) S B X
      (edges q).card (isSegment q U γ r))

theorem edge_count : (edges q).card = Fintype.card V - 1 := by
  simp [edges]

omit [DecidableEq V] in
theorem chance_nonneg (hn : 0 < n) (w : V → Seed n d) : 0 ≤ chance w :=
  prod_nonneg fun _ _ => positive hn _

variable {rate D : ℝ}
theorem paired_estimate (hn : 1 < n) (hd : 0 < d) (hv : 2 ≤ Fintype.card V)
    (hg : ∀ i ∈ edges q, 0 < γ i ∧ γ i ≤ 1) (hs : ∀ i ∈ edges q, 1 ≤ size i)
    (hb : ∑ i ∈ edges q, b i ≤ 2*(edges q).card)
    (hp : ∏ i ∈ edges q, size i ≤ Real.exp (edges q).card * D)
    (hD : 0 ≤ D) (hf : 0 ≤ rate) (h : Estimates q U o a F γ b size B X rate) :
    ∑ w ∈ nonzeroEvent q U o a F, chance w ≤
      (Real.exp (111+rate))^(edges q).card * (D * ∏ e ∈ edges q, γ e) := by
  have hg' := fun i hi => (hg i hi).1
  have hsz : Fintype.card V ≤ 2*(edges q).card := by rw [edge_count]; omega
  exact multicut_probability (B := B) (X := X) (Q) γ (fun w => conflicts a F (simulate q o U w))
    (nonzeroEvent q U o a F) chance (chance_nonneg (by omega))
    (fun _ hw => (mem_filter.mp hw).2) (separates q U) (inhabited_groups q U) hsz
    (fun i hi => ⟨(hg' i hi).le,(hg i hi).2⟩) (paid q U o a F γ b size) (fun _ => initial q o)
    (isSegment q U γ) (fun r => tax q U γ r rate)
    (fun w _ r _ => realizes q U o a F γ r _ w) size (fun r => volume q r b) (startsOf q)
    hD hs hp (fun _ _ => filter_subset _ _) (fun r _ => volumes q r b hb)
    (fun r _ => fees q γ r b size) (fun _ _ => rfl)
    (fun r _ => norm q U o a F γ r _ (by omega) hd)
    (fun r _ => play_valid q U o a F γ r _ hn hd (fee_pos q γ r b size hg' hs))
    (fun r hr => other_bound q U o a F γ r b size hf hn hd hg' hs (h.forks r hr))
    (fun r _ _ hc => total_tax q U o a F γ r b size hf hc) h.segments

theorem event_mass (hn : 0 < n) (hd : 0 < d) (hu : U ⊆ edges q) :
    ∑ f ∈ (experiment q o a F).event U, (experiment q o a F).wt U f =
    ∑ w ∈ nonzeroEvent q U o a F, chance w := by
  have h := integrated q o a F hn hd U hu (fun z => if signedValue q a F U z ≠ 0 then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul] at h
  rw [Model.event,nonzeroEvent,sum_filter,sum_filter]
  exact h

theorem sum_exposures (hn : 0 < n) (hd : 0 < d)
    (bound : ∀ U ⊆ edges q, ∑ w ∈ nonzeroEvent q U o a F, chance w ≤
      (Real.exp (111+rate))^(edges q).card * (D * ∏ e ∈ edges q, γ e)) :
    |(experiment q o a F).legalSum| ≤
      (4 * Real.exp (111+rate))^(edges q).card * D * ∏ e ∈ edges q, γ e := by
  apply Model.first_estimate _ (fun u _ => uncut q o a F u) (switch_exists q o a F hn hd)
  · intro u hu f _
    rw [weight_eq q o a F u (mem_powerset.mp hu)]
    apply prod_nonneg
    intro i hi
    have hm := single_mass q o a hn hd u f i
    rw [if_neg (mem_erase.mp hi).1] at hm
    rw [← hm]
    exact sum_nonneg fun b' _ => by split; exact positive hn _; exact le_rfl
  · intro u hu
    rw [event_mass q u o a F hn hd (mem_powerset.mp hu)]
    exact bound _ (mem_powerset.mp hu)

theorem first_product (hn : 1 < n) (hd : 0 < d) (hv : 2 ≤ Fintype.card V)
    (hg : ∀ i ∈ edges q, 0 < γ i ∧ γ i ≤ 1) (hs : ∀ i ∈ edges q, 1 ≤ size i)
    (hb : ∑ i ∈ edges q, b i ≤ 2*(edges q).card)
    (hp : ∏ i ∈ edges q, size i ≤ Real.exp (edges q).card * D)
    (hD : 0 ≤ D) (hf : 0 ≤ rate)
    (h : ∀ U ⊆ edges q, Estimates q U o a F γ b size B X rate) :
    |(experiment q o a F).legalSum| ≤
      (4 * Real.exp (111+rate))^(edges q).card * D * ∏ e ∈ edges q, γ e := by
  exact sum_exposures q o a F γ (by omega) hd
    (fun u hu => paired_estimate q u o a F γ b size B X hn hd hv hg hs hb hp hD hf (h _ hu))


end AKSChecks.Ports
end
