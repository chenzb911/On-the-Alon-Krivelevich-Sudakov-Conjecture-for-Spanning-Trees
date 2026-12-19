import Reconstruct

/- The process on actual independent seeds. Success at a prefix asks
for a compatible continuation and the multicut test. Only the new
action is tested when its conditional probability is evaluated. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports
open Geometry Geometry.Rooting Paired Paired.Seeds
variable {V : Type*} [DecidableEq V] [Fintype V] (q : Eliminate.Tree V) (U : Finset V)
variable {n d : ℕ} (o : Fin n) (a : Atlas n d) (F : Finset (V × V))
variable (γ : V → ℝ) (r : Record V V)
local notation "Q" => tree q U

def succeeds (R : Finset V) (w : V → Seed n d) : Prop :=
  R ⊆ (Q).edges ∧ (Q).Closed R ∧
  r.cut ∈ cuts (edges q) (regions q a F U (simulate q o U w)) ∧
  ∃ t, (Q).Tagged r.cut γ (conflicts a F (simulate q o U w)) R t ∧ (Q).Respects r R t

def advances (R : Finset V) (w : V → Seed n d) (b : Action V n d) : Prop :=
  let J := reveal q r b
  (∃ hr : R.Nonempty, Eligible q U o a F r γ R w ((Q).pick r.cut γ hr) b) ∧
  J.Nonempty ∧ J ⊆ R ∧ succeeds q U o a F γ r (R \ J) w ∧
  ∀ u, (∀ i ∈ edges q \ (R \ J), u i = w i) → checkAction q U o a r b u

theorem can_advance {R : Finset V} {w : V → Seed n d} (hr : R.Nonempty)
    (h : succeeds q U o a F γ r R w) : ∃ b, advances q U o a F γ r R w b := by
  obtain ⟨hR,hc,hcut,t,tagged,keep⟩ := h
  cases tagged with
  | done => exact (not_nonempty_empty hr).elim
  | @move R J t s f v hn st hj hn' nt =>
    have he := (Classical.choose_spec ((Q).exists_pick r.cut γ hn)).1
    obtain ⟨hcl,hkeep,hp,ht⟩ := restrict_record q U hR hc he st hj nt keep
    obtain ⟨b,hel,hj',hchk⟩ := reconstruct q U o a F r w hR hc he st hp ht
    refine ⟨b,?_⟩
    simp only [advances,hj']
    exact ⟨⟨hn,hel⟩,hn',hj,⟨sdiff_subset.trans hR,hcl,hcut,t,nt,hkeep⟩,hchk⟩

def chooseAction (R : Finset V) (w : V → Seed n d) : Action V n d :=
  if h : ∃ b, advances q U o a F γ r R w b then h.choose else .single q.root

theorem choice_ok {R : Finset V} {w : V → Seed n d} (hr : R.Nonempty)
    (h : succeeds q U o a F γ r R w) :
    advances q U o a F γ r R w (chooseAction q U o a F γ r R w) := by
  have he := can_advance q U o a F γ r hr h
  rw [chooseAction,dif_pos he]
  exact he.choose_spec

variable (cost : V → ℝ)
def plan : Plan V (Seed n d) (Action V n d) where
  E := edges q
  base := fun _ => (o,none)
  cost := cost
  scope := reveal q r
  test := checkAction q U o a r
  ok := succeeds q U o a F γ r
  turn := chooseAction q U o a F γ r

theorem legal : (plan q U o a F γ r cost).Legal :=
  fun _ hr _ h => (choice_ok q U o a F γ r hr h).2

abbrev Hist (V : Type*) (n d : ℕ) := Plan.Hist V (Seed n d)
def play := (plan q U o a F γ r cost).process (fun _ => weight)
def initial : Hist V n d := (edges q,fun _ => (o,none))

theorem weight_pos (hn : 1 < n) (hd : 0 < d) (b : Seed n d) : 0 < weight b := by
  have h : (1:ℝ) < n := by exact_mod_cast hn
  have h' : 0 < 1 - 1/(n:ℝ) := sub_pos.mpr ((div_lt_one (by positivity : (0:ℝ) < n)).mpr h)
  rcases b with ⟨x,(_|c)⟩ <;> simp only [weight,coin] <;> positivity

theorem play_valid (hn : 1 < n) (hd : 0 < d) (hc : ∀ e, 0 < cost e) :
    (play q U o a F γ r cost).Valid :=
  Plan.valid _ _ (legal q U o a F γ r cost) hc (fun _ => mass (by omega) hd)
    (fun _ => weight_pos hn hd)

theorem norm (hn : 0 < n) (hd : 0 < d) :
    let p := play q U o a F γ r cost
    p.prob (p.cyl (initial q o)) = 1 :=
  Plan.initial (plan q U o a F γ r cost) _ (fun _ => mass hn hd)

theorem realizes (w : V → Seed n d)
    (ht : r.cut ∈ cuts (edges q) (regions q a F U (simulate q o U w)))
    (hs : (Q).Tagged r.cut γ (conflicts a F (simulate q o U w)) (edges q) r) :
    w ∈ (play q U o a F γ r cost).good (initial q o) := by
  apply Plan.accepts (plan q U o a F γ r cost)
  exact ⟨Subset.rfl,closed_initial _,ht,r,hs,fun i _ => ⟨rfl,Iff.rfl,Iff.rfl,Iff.rfl⟩,
    fun _ _ _ hj _ => hj⟩

theorem covers (hg : ∀ e ∈ edges q, γ e ≤ 1) (w : V → Seed n d)
    (hnz : signedValue q a F U (simulate q o U w) ≠ 0) :
    ∃ t, (Q).fits t ∧ ∀ c, w ∈ (play q U o a F γ t c).good (initial q o) := by
  obtain ⟨t,hfit,ht,hs⟩ := record_exists (Q) γ (conflicts a F (simulate q o U w))
    (separates q U) (inhabited_groups q U) hg hnz
  exact ⟨t,hfit,fun c => realizes q U o a F γ t c w ht hs⟩

theorem eligible_move {h : Hist V n d} {b : Action V n d}
    (hb : b ∈ (play q U o a F γ r cost).moves h) :
    ∃ w ∈ (play q U o a F γ r cost).good h, advances q U o a F γ r h.1 w b := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
  obtain ⟨hg,hr⟩ := mem_filter.mp hw
  exact ⟨w,hg,choice_ok q U o a F γ r hr (mem_filter.mp hg).2⟩

end AKSChecks.Ports
end
