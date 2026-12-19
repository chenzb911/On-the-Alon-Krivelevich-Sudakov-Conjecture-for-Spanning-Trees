import SharedLayout

/- Sum over the root label and identify the real and complex weights
before applying either of the two product inequalities. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Messages.Realizes
open Data Data.TreeTypes Eliminate Routes
variable {V E T : Type*} [Fintype V] [Fintype E] [DecidableEq V] {n k : ℕ}
 {d : Data (Fin n) T} {t : d.TreeTypes} {l : Layout V E} {q : Eliminate.Tree V}
 (a : Realizes q l t) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

theorem root_sum (reg : G.IsRegularOfDegree k) (hn : 0 < n) (hw : d.W = W G k) :
    l.legalSum univ a.raw =
      ∑ o : Fin n, ((Ports.experiment q o (Ports.atlas reg hn) (exclusions l)).legalSum : ℂ) := by
  have same (f : V → Fin n) :
      a.raw f = (↑(∏ v ∈ Ports.edges q, Kernels.centered G k (f (q.parent v)) (f v)) : ℂ) := by
    rw [a.reindex,Complex.ofReal_prod,raw,hw]
    exact prod_congr rfl fun e _ => by rw [a.par,Kernels.real_W]
  rw [Layout.legalSum,← sum_fiberwise_of_maps_to (g := fun f : V → Fin n => f q.root)
    (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro o _
  simp only [Multicut.Model.legalSum,Ports.experiment,Complex.ofReal_sum,sum_filter,
    legal_exclusions,same,apply_ite Complex.ofReal,Complex.ofReal_zero]
  rfl

def gammaProduct (d : Data (Fin n) T) (l : Layout V E) [Fintype E] :=
  ∏ i, gamma d.δ (d.u (l.layer i)) (l.height i)

include a in
theorem same_gamma {ρ : ℝ} (hd : d.δ = ρ)
    (hu : ∀ j, d.u j = Profile.smooth a.support a.count j / n) :
    (∏ v ∈ Ports.edges q, Ports.factors a.layers a.inc a.ht n ρ v) = gammaProduct d l := by
  rw [a.reindex,gammaProduct]
  apply prod_congr rfl
  intro e _
  simp only [Ports.factors,Ports.density,a.layer,a.height,hd,hu,a.same_counts]
  rfl

def firstConstant (C : ℝ) := 4 * Real.exp (111 + Real.log (2*(72*C)))

variable {δ C D : ℝ} (host : Host G k δ C D)
include host in
theorem first_full (hv : 2 ≤ Fintype.card V)
    (hs : a.mass ≤ n) (hm : a.mass ≤ 2*Fintype.card E)
    (hw : d.W = W G k) (hd : d.δ = 3*δ) (h1 : d.δ ≤ 1)
    (hu : ∀ j, d.u j = Profile.smooth a.support a.count j / n)
    (deg : V × ℤ → ℕ) (hg : ∀ i, (Positions.block (index l) i).card ≤ deg i) :
    ‖l.legalSum univ a.raw‖ ≤ n * (firstConstant C)^(Fintype.card E) *
      majorant l deg * gammaProduct d l := by
  have hvol : ∑ v, Ports.widths a.layers v ≤ 2*(Ports.edges q).card := by
    rw [a.widths_sum,a.number]; exact hm
  have hn : ∑ v, Ports.widths a.layers v ≤ n := a.widths_sum.le.trans hs
  have hp : 0 ≤ majorant l deg := prod_nonneg fun _ _ => Nat.cast_nonneg _
  rw [a.root_sum host.reg host.npos hw]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _o : Fin n, firstConstant C ^ Fintype.card E * majorant l deg * gammaProduct d l := by
      apply sum_le_sum
      intro o _
      rw [Complex.norm_real,Real.norm_eq_abs]
      have h := Ports.first_product_bound a.layout o host (hd ▸ h1) hv hn hvol (a.list_estimate deg hg) hp
      change |(Ports.experiment q o _ (exclusions l)).legalSum| ≤
        (firstConstant C)^(Ports.edges q).card * majorant l deg *
          ∏ e ∈ Ports.edges q, Ports.factors a.layers a.inc a.ht n (3*δ) e at h
      rw [a.number,a.same_gamma hd hu] at h
      exact h
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end AKSChecks.Messages.Realizes
end
