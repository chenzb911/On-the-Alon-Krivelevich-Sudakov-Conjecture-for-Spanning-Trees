import Charges

/- Each block has its own finite state space and background mass. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports.Scene
open Routes Geometry Geometry.Rooting Paired Paired.Fork Profile Kernels
variable {V : Type*} [DecidableEq V] [Fintype V] {n d : ℕ} (c : Scene V n d)

def background (n : ℕ) (B : Finset V) : ℝ := if B = ∅ then 1/n else 0

structure Screen (q : Eliminate.Tree V) (a : Atlas n d) (δ : ℝ) (B : Finset V) where
  X : Type
  fin : Fintype X
  dec : DecidableEq X
  view : @View n d (horizon q) X dec
  ok : @Suitable V X _ dec fin q n d a view B
  size : B = ∅ → @Fintype.card X fin = n
  positive : ∀ x y, 0 ≤ view.step x y
  symmetric : ∀ x y, view.step x y = view.step y x
  row : ∀ x, ∑ z ∈ @univ X fin, view.step x z * background n B = background n B
  bound : ∀ f, @sqMass X fin (@op X fin (fun x y => view.step x y - background n B) f)
      ≤ δ^2 * @sqMass X fin f

attribute [instance] Screen.fin Screen.dec
abbrev Panel (B : Finset V) := Screen c.L.q c.a c.δ B
abbrev Board := (B : Finset V) → c.Panel B
variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {δ C D : ℝ}
  (host : Host G d δ C D)

theorem board_exists (ha : c.a = atlas host.reg host.npos) (hd : c.δ = 3*δ) :
    Nonempty c.Board := by
  suffices ∀ B, Nonempty (c.Panel B) from ⟨fun B => (this B).some⟩
  intro B
  by_cases he : B = ∅
  · subst B
    let s := baseView (cover host.reg host.npos) (horizon c.L.q)
    refine ⟨⟨Fin n,inferInstance,inferInstance,s,?_,fun _ => Fintype.card_fin _,
      prob_nonneg G host.npos d,symmetry_prob d,?_,?_⟩⟩
    · rw [ha]
      exact base_suitable c.L.q host
    · intro x
      simp only [background,if_true,← sum_mul]
      exact (congrArg (· * (1/(n:ℝ))) (prob_rows G host.deg host.reg x)).trans (one_mul _)
    · intro f
      simp only [background,if_true,hd]
      exact base_norm host f
  · let s := liftView (cover host.reg host.npos) (start d c.o) (horizon c.L.q) trivial
    refine ⟨⟨_,inferInstance,inferInstance,s,?_,fun h => (he h).elim,
      nonneg host.npos d,Routes.symmetric d,?_,?_⟩⟩
    · rw [ha]
      exact lift_suitable c.L.q c.o host B he
    · intro x; simp [background,he]
    · intro f
      simp only [background,if_neg he,sub_zero,hd]
      exact ball_norm host f

variable {c}
def label (M : c.Board) (B : Finset V) (x : V) := (M B).view.atLift (c.z x)
def pool (M : c.Board) : Targets (Finset V) (fun B => (M B).X) :=
  supply c.L.q c.U c.r.cut c.L.levels (label M)

theorem pool_n (M : c.Board) : (pool M).n = n := by
  change (Fintype.card (M ∅).X : ℝ) = _
  rw [(M ∅).size rfl]

theorem pool_μ (M : c.Board) (B : Finset V) : (pool M).μ B = background n B := by
  rw [Targets.μ,pool_n]; rfl

theorem pool_u (M : c.Board) (j : ℤ) : (pool M).u j = c.rate j := by
  rw [Targets.u,pool_n]; rfl

theorem pool_occ (M : c.Board) (ha : c.Sound) (hs : ∑ v, widths c.L.levels v ≤ n)
    (hv : ∑ v, widths c.L.levels v ≤ 2*(edges c.L.q).card) :
    (pool M).Occupancy (edges c.L.q).card := by
  have hc := (M ∅).size rfl
  apply occupancy
  · rw [hc]; exact Nat.zero_lt_of_lt ha.hn
  · rw [hc]
    exact_mod_cast hs
  · exact_mod_cast hv

theorem background_sq (M : c.Board) (ha : c.Sound) (B : Finset V) :
    (∑ _ : (M B).X, background n B * background n B) = background n B := by
  by_cases hb : B = ∅
  · have hn := Nat.zero_lt_of_lt ha.hn
    rw [sum_const,card_univ,(M B).size hb,nsmul_eq_mul,background,if_pos hb,
      ← mul_assoc,mul_one_div_cancel (by positivity : (n:ℝ) ≠ 0),one_mul]
  simp [background,hb]

end AKSChecks.Ports.Scene
end
