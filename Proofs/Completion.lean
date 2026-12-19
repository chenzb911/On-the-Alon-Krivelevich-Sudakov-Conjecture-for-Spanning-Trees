import Play

/- One successful outcome realizes the exposed labels of every
history on a completion, including the starts of unchosen partners. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports
open Geometry Geometry.Rooting Paired Paired.Seeds
variable {V : Type*} [DecidableEq V] [Fintype V] (q : Eliminate.Tree V) (U : Finset V)
variable {n d : ℕ} (o : Fin n) (a : Atlas n d) (F : Finset (V × V))
variable (γ : V → ℝ) (r : Record V V) (cost : V → ℝ)
local notation "Q" => tree q U
local notation "P" => play q U o a F γ r cost
local notation "L" => plan q U o a F γ r cost

def lead (R : Finset V) := if h : R.Nonempty then (Q).pick r.cut γ h else q.root

theorem exposed_eq {h : Hist V n d} {w u : V → Seed n d}
    (hw : w ∈ (P).cyl h) (hu : u ∈ (P).cyl h) (x : V) (hx : x ∈ (Q).known h.1) :
    simulate q o U w x = simulate q o U u x := by
  have hh := ((L).mem_cyl.mp hw)
  have hh' := ((L).mem_cyl.mp hu)
  apply agree_label
  intro i hi he
  simp only [known,mem_filter] at hx
  have hm : i ∈ (L).see h.1 := mem_sdiff.mpr ⟨hi,fun h' => hx.2 i h' he⟩
  exact (hh i hm).trans (hh' i hm).symm

theorem all_options {h : Hist V n d} {w : V → Seed n d} {b : Action V n d}
    (hw : w ∈ (P).cyl h) (hb : b ∈ (P).moves h) :
    Eligible q U o a F r γ h.1 w (lead q U γ r h.1) b := by
  obtain ⟨u,hu,had⟩ := eligible_move q U o a F γ r cost hb
  obtain ⟨hr,he⟩ := had.1
  rw [lead,dif_pos hr]
  cases he with
  | single hg hs hf hp => exact .single hg hs hf hp
  | fork hg hf hs hx hy hz hn hp hm => exact .fork hg hf hs hx hy hz hn hp hm
  | @target x y hg hs hy hx hn hp ht =>
    rw [exposed_eq q U o a F γ r cost (w := u) (mem_filter.mp hu).1 hw x hx]
    exact .target hg hs hy hx hn hp ht
  | pair hg hg' hs hs' hy hf hx hne hn ht hd hp hp' =>
    exact .pair hg hg' hs hs' hy hf hx hne hn ht hd hp hp'

variable {h t : Hist V n d} {S : Finset (Hist V n d)} {b : Action V n d}

theorem next_info (ht : t ∈ (P).next h b) :
    t.1 = h.1 \ reveal q r b ∧ (P).cyl t ⊆ (P).cyl h ∧
    (reveal q r b).Nonempty ∧ reveal q r b ⊆ h.1 ∧
    part q r (lead q U γ r h.1) ⊆ reveal q r b ∧ lead q U γ r h.1 ∈ reveal q r b := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
  obtain ⟨ha,rfl⟩ := mem_filter.mp hw
  obtain ⟨hg,hr⟩ := mem_filter.mp ha
  obtain ⟨hw,hk⟩ := mem_filter.mp hg
  have hh := choice_ok q U o a F γ r hr hk
  refine ⟨rfl,?_,hh.2.1,hh.2.2.1,?_⟩
  · intro u hu
    exact (L).mem_cyl.mpr fun i hi => ((L).saved.mp hu i
      (sdiff_subset_sdiff Subset.rfl sdiff_subset hi)).trans ((L).mem_cyl.mp hw i hi)
  obtain ⟨hn,hel⟩ := hh.1
  have he := (Classical.choose_spec ((Q).exists_pick r.cut γ hn)).1
  change _ ⊆ reveal q r (chooseAction q U o a F γ r h.1 w) ∧
    _ ∈ reveal q r (chooseAction q U o a F γ r h.1 w)
  rw [lead,dif_pos hn]
  generalize chooseAction q U o a F γ r h.1 w = act at hel ⊢
  cases hel with
  | single _ _ _ hp => exact ⟨Subset.rfl,by rw [reveal,hp]; exact mem_singleton_self _⟩
  | fork _ _ _ _ hx _ _ hp _ =>
    refine ⟨Subset.rfl,?_⟩
    rw [reveal,hp]
    exact mem_union_left _ (mem_filter.mpr ⟨in_rest he,hx⟩)
  | target _ _ hy _ _ hp _ =>
    refine ⟨Subset.rfl,?_⟩
    rw [reveal,hp]
    exact mem_filter.mpr ⟨in_rest he,hy⟩
  | pair _ _ _ _ hy _ _ _ _ _ _ hp _ =>
    refine ⟨subset_union_right,mem_union_right _ ?_⟩
    rw [hp]
    exact mem_filter.mpr ⟨in_rest he,hy⟩

theorem common_outcome (c : (P).Completion h S) :
    ∃ w ∈ (P).cyl h, r.cut ∈ cuts (edges q) (regions q a F U (simulate q o U w)) ∧
      ∀ z ∈ S, w ∈ (P).cyl z ∧ ∀ b ∈ (P).moves z,
        Eligible q U o a F r γ z.1 w (lead q U γ r z.1) b := by
  induction c with
  | stop h _ hz =>
    have hn : ((P).good h).Nonempty := by
      by_contra hem
      rw [Process.Z,not_nonempty_iff_eq_empty.mp hem,Process.prob,sum_empty,zero_div] at hz
      exact (lt_irrefl _ hz)
    obtain ⟨w,hw⟩ := hn
    obtain ⟨hc,hs⟩ := mem_filter.mp hw
    exact ⟨w,hc,hs.2.2.1,by simp⟩
  | @step h b t S _ _ ht _ _ ih =>
    obtain ⟨w,hw,hcut,hop⟩ := ih
    have hc := (next_info q U o a F γ r cost ht).2.1 hw
    refine ⟨w,hc,hcut,?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hz'
    · exact ⟨hc,fun _ => all_options q U o a F γ r cost hc⟩
    · exact hop z hz'

theorem completion_parts (c : (P).Completion h S) :
    (∀ z ∈ S, lead q U γ r z.1 ∈ h.1) ∧
    Set.InjOn (fun z : Hist V n d => lead q U γ r z.1) ↑S ∧
    ∑ z ∈ S, (part q r (lead q U γ r z.1)).card ≤ h.1.card := by
  induction c with
  | stop => simp
  | @step h b t S _ _ ht _ _ ih =>
    obtain ⟨hrest,_,_,hsub,hpart,hm⟩ := next_info q U o a F γ r cost ht
    obtain ⟨hinside,hinj,hsum⟩ := ih
    rw [hrest] at hinside hsum
    have hne (z : Hist V n d) (hz : z ∈ S) : lead q U γ r z.1 ≠ lead q U γ r h.1 :=
      fun eq => (mem_sdiff.mp (hinside z hz)).2 (eq.symm ▸ hm)
    refine ⟨?_,?_,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hu
      · exact hsub hm
      · exact (mem_sdiff.mp (hinside z hu)).1
    · intro x hx y hy eq
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · rfl
      · exact (hne y hy' eq.symm).elim
      · exact (hne x hx' eq).elim
      · exact hinj hx' hy' eq
    · rw [sum_insert (show h ∉ S from fun hx => hne h hx rfl)]
      have hle := card_le_card hpart
      have hle' := card_le_card hsub
      rw [card_sdiff hsub] at hsum
      omega

end AKSChecks.Ports
end
