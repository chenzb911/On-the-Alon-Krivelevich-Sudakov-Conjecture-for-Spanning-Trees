import Zones

/- Specialize the reduction to the paper's edge factors and to the
regular graph. Only the segment accounting remains in this theorem. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports
open Routes Geometry Geometry.Rooting Profile Paired
variable {V : Type*} [DecidableEq V] [Fintype V] (q : Eliminate.Tree V) (U : Finset V)
variable {n d : ℕ} (o : Fin n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {δ C D : ℝ} (host : Host G d δ C D) (F : Finset (V × V))
  (levels : V → Finset ℤ) (tier : V → ℤ) (H : V → ℕ) (size : V → ℝ)

def density (n : ℕ) (i : V) := smooth (tiers levels) (countAt levels) (tier i) / n
def factors (n : ℕ) (δ : ℝ) (i : V) := gamma δ (density levels tier n i) (H i)
def widths (i : V) := (levels i).card

omit [DecidableEq V] in
theorem density_lower {i : V} (hi : tier i ∈ levels i) :
    1/(n:ℝ) ≤ density levels tier n i := by
  have hm : tier i ∈ tiers levels := mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ (single_le_sum (s := tiers levels) (f := fun j => dyad j (tier i) * countAt levels j)
    (fun j _ => mul_nonneg (dyad_pos _ _).le (Nat.cast_nonneg _)) hm)
  have hx : 0 < (layerAt levels (tier i)).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  simp only [dyad,sub_self,Int.natAbs_zero,pow_zero,one_mul,countAt]
  exact_mod_cast hx

variable (B : Type*) (X : B → Type*) [DecidableEq B] [Fintype B]
  [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]

def SegmentAccounting (a : Atlas n d) (γ : V → ℝ) : Prop :=
  ∀ r, used q U o a F γ r → ∀ S,
    (paid q U o a F γ (widths levels) size r).Completion (initial q o) S →
    Nonempty (Process.Accounting (paid q U o a F γ (widths levels) size r) S B X
      (edges q).card (isSegment q U γ r))

local notation "g" => factors levels tier H n δ
local notation "A" => atlas (Host.reg host) (Host.npos host)

theorem fork_specialization (hh : height_ok q H) (ht : ∀ i ∈ edges q, tier i ∈ levels i)
    (r : Record V V) :
    ForkCap q U o (A) F (g) r (widths levels) size (Real.log (2*(72*C))) :=
  fork_cap q U o host _ F _ r _ size (cover host.reg host.npos) rfl
    (paths_paid q U host.pos host.small H _ hh (fun i hi => density_lower levels tier (ht i hi)))

theorem graph_first_product {M : ℝ} (hn : 1 < n) (hv : 2 ≤ Fintype.card V)
    (hh : height_ok q H) (ht : ∀ i ∈ edges q, tier i ∈ levels i)
    (hs : ∀ i ∈ edges q, 1 ≤ size i)
    (hb : ∑ i ∈ edges q, widths levels i ≤ 2*(edges q).card)
    (hp : ∏ i ∈ edges q, size i ≤ Real.exp (edges q).card * M) (hM : 0 ≤ M)
    (data : ∀ U ⊆ edges q, SegmentAccounting q U o F levels size B X (A) (g)) :
    |(experiment q o (A) F).legalSum| ≤
      (4 * Real.exp (111+Real.log (2*(72*C))))^(edges q).card * M * ∏ e ∈ edges q, (g) e := by
  have hg (i : V) (hi : i ∈ edges q) : 0 < (g) i ∧ (g) i ≤ 1 := by
    have h₀ : 0 ≤ density levels tier n i := le_trans (by positivity) (density_lower levels tier (ht i hi))
    have he := gamma_bounds host.pos host.small h₀ (H i)
    exact ⟨host.pos.trans_le he.1,he.2⟩
  have hf : 0 ≤ Real.log (2*(72*C)) := Real.log_nonneg (by linarith [host.large])
  exact first_product q o _ F (g) (widths levels) size B X hn host.deg hv hg hs hb hp hM hf
    (fun W hw => ⟨fun r _ => fork_specialization q W o host F levels tier H size hh ht r,data W hw⟩)

end AKSChecks.Ports
end
