import AKSChecks
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/- Concrete graphs in Theorem 1. The proof of MainStatement is in
SpanningTrees.lean. -/
open Finset
noncomputable section
namespace AKSChecks.Trees

variable {n : ℕ} (T H : SimpleGraph (Fin n)) [DecidableRel T.Adj] [DecidableRel H.Adj]

/-- Choose precisely one orientation of each undirected edge. -/
def edges := T.edgeFinset.image (fun e => e.out)

theorem representative (e : Sym2 (Fin n)) : s(e.out.1,e.out.2) = e := by
  exact e.out_eq

theorem edges_adj {e : Fin n × Fin n} (he : e ∈ edges T) : T.Adj e.1 e.2 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  rw [← T.mem_edgeSet, representative]
  exact SimpleGraph.mem_edgeFinset.mp hp

theorem edges_count (ht : T.IsTree) : (edges T).card = n-1 := by
  have hc := ht.card_edgeFinset
  rw [Fintype.card_fin] at hc
  have hi : Function.Injective (fun e : Sym2 (Fin n) => e.out) := by
    intro a b h
    rw [← representative a, ← representative b, show a.out = b.out from h]
  rw [edges,card_image_of_injective _ hi]
  omega

def Embeds (T H : SimpleGraph (Fin n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ ⦃x y⦄, T.Adj x y → H.Adj (σ x) (σ y)

omit [DecidableRel H.Adj] in
theorem preserves_iff (σ : Equiv.Perm (Fin n)) :
    (∀ e ∈ edges T, H.Adj (σ e.1) (σ e.2)) ↔
    ∀ ⦃x y⦄, T.Adj x y → H.Adj (σ x) (σ y) := by
  constructor
  · intro h x y hxy
    have hm : s(x,y) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (T.mem_edgeSet.mpr hxy)
    have he := h _ (mem_image_of_mem (fun e => e.out) hm)
    rcases Sym2.eq_iff.mp (representative s(x,y)) with h' | h'
    · rw [h'.1, h'.2] at he
      exact he
    · rw [h'.1, h'.2] at he
      exact he.symm
  · exact fun h _ he => h (edges_adj T he)

theorem tree_count (ht : T.IsTree) {d : ℕ} (hd : 0 < d) :
    Z H d (edges T) 1 =
      (((n : ℂ) - 1) / d) ^ (n - 1) * ((copies H (edges T)).card / (n.factorial : ℂ)) := by
  have hn : 0 < n := by
    obtain ⟨x⟩ := ht.isConnected.nonempty
    exact Nat.zero_lt_of_lt x.isLt
  exact Z_one H d _ hn hd (fun _ he => (edges_adj T he).ne) (edges_count T ht)

theorem tree_embedding (G : SimpleGraph (Fin n)) (ht : T.IsTree)
    {d : ℕ} (hd : 0 < d) (hsub : H ≤ G) (hz : Z H d (edges T) 1 ≠ 0) : Embeds T G := by
  obtain ⟨x⟩ := ht.isConnected.nonempty
  obtain ⟨σ,hσ⟩ := embedding_of_nonzero H d (edges T) (Nat.zero_lt_of_lt x.isLt) hd
    (fun _ he => (edges_adj T he).ne) (edges_count T ht) hz hsub
  exact ⟨σ,(preserves_iff T G σ).mp hσ⟩

theorem tree_iff (ht : T.IsTree) {d : ℕ} (hd : 0 < d) (reg : H.IsRegularOfDegree d) :
    Z H d (edges T) 1 ≠ 0 ↔ Embeds T H := by
  refine ⟨tree_embedding T H H ht hd le_rfl, ?_⟩
  rintro ⟨σ,hσ⟩
  have hc : 0 < (copies H (edges T)).card :=
    card_pos.mpr ⟨σ,mem_filter.mpr ⟨mem_univ _,(preserves_iff T H σ).mpr hσ⟩⟩
  obtain ⟨x⟩ := ht.isConnected.nonempty
  have hlt := H.degree_lt_card_verts x
  rw [reg.degree_eq, Fintype.card_fin] at hlt
  have hn1 : (n:ℂ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  rw [tree_count T H ht hd]
  exact mul_ne_zero (pow_ne_zero _ (div_ne_zero hn1 (Nat.cast_ne_zero.mpr hd.ne')))
    (div_ne_zero (Nat.cast_ne_zero.mpr hc.ne') (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))

/-- A squared norm inequality for the adjacency operator on mean-zero
real functions. It states the spectral hypothesis without division by λ. -/
def spectral (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : ℝ) : Prop :=
  ∀ f : Fin n → ℝ, ∑ x, f x = 0 →
    ∑ x, (∑ y, G.adjMatrix ℝ x y * f y)^2 ≤ L^2 * ∑ x, (f x)^2

/-- The quantitative statement proved by alon_krivelevich_sudakov. -/
def MainStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Δ : ℕ, 2 ≤ Δ → ∀ n d : ℕ, 0 < d →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsRegularOfDegree d → spectral G ((d:ℝ)/(C*(Δ:ℝ)^4)) →
      ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
        T.IsTree → (∀ x, T.degree x ≤ Δ) → Embeds T G

/-- Equivalence with nonvanishing of the embedding polynomial at one. -/
theorem reduction_iff :
    MainStatement ↔
    ∃ C : ℝ, 0 < C ∧ ∀ Δ : ℕ, 2 ≤ Δ → ∀ n d : ℕ, 0 < d →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsRegularOfDegree d → spectral G ((d:ℝ)/(C*(Δ:ℝ)^4)) →
      ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
        T.IsTree → (∀ x, T.degree x ≤ Δ) → Z G d (edges T) 1 ≠ 0 := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    intro Δ hΔ n d hd G iG reg hs T iT ht deg
    exact (tree_iff T G ht hd reg).mpr (h Δ hΔ n d hd G reg hs T ht deg)
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    intro Δ hΔ n d hd G iG reg hs T iT ht deg
    exact (tree_iff T G ht hd reg).mp (h Δ hΔ n d hd G reg hs T ht deg)

end AKSChecks.Trees
end
