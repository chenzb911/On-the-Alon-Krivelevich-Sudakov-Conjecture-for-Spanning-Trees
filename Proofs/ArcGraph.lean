import ArcMatrices

/- Passing from an oriented unit matrix to a simple undirected graph.
The orientation is used both for exact degrees and for the norm. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs
open Sampling Routes Paired Kernels
variable {n a : ℕ} {A S : Edges n} {D E : ℝ} {G H : SimpleGraph (Fin n)}

def Oriented (A : Edges n) := ∀ x y, (x,y) ∈ A → (y,x) ∉ A

def graph (S : Edges n) (h : Oriented S) : SimpleGraph (Fin n) where
  Adj x y := (x,y) ∈ S ∨ (y,x) ∈ S
  symm := fun _ _ => Or.symm
  loopless := fun x hx => (h x x (hx.elim id id)) (hx.elim id id)

theorem orient_sub (ha : Oriented A) (hs : S ⊆ A) : Oriented S :=
  fun x y h h' => ha x y (hs h) (hs h')

theorem graph_sub (ho : Oriented S) (hs : S ⊆ A) (ha : ∀ e ∈ A, G.Adj e.1 e.2) :
    graph S ho ≤ G := by
  intro x y h
  rcases h with h|h
  · exact ha (x,y) (hs h)
  · exact (ha (y,x) (hs h)).symm

theorem graph_matrix (h : Oriented S) [DecidableRel (graph S h).Adj] (x y : Fin n) :
    (graph S h).adjMatrix ℝ x y = mat S x y + mat S y x := by
  rw [SimpleGraph.adjMatrix_apply]
  by_cases he : (x,y) ∈ S
  · have ha : (graph S h).Adj x y := Or.inl he
    simp [ha,mat,he,h x y he]
  by_cases he' : (y,x) ∈ S
  · have ha : (graph S h).Adj x y := Or.inr he'
    simp [ha,mat,he,he']
  have ha : ¬ (graph S h).Adj x y := fun h => Or.elim h he he'
  simp [ha,mat,he,he']

theorem graph_regular (ho : Oriented S) [DecidableRel (graph S ho).Adj]
    (hr : ∀ i, (row S i).card = a) (hc : ∀ j, (col S j).card = a) :
    (graph S ho).IsRegularOfDegree (2*a) := by
  intro x
  have he : ∑ y, (graph S ho).adjMatrix ℝ x y = ((graph S ho).degree x:ℝ) := by
    simpa [dotProduct] using (graph S ho).adjMatrix_dotProduct x (fun _ => (1:ℝ))
  simp_rw [graph_matrix ho] at he
  rw [sum_add_distrib,entry_row,entry_col,hr,hc] at he
  rw [two_mul]
  exact_mod_cast he.symm

theorem trace_mono (h : H ≤ G) (v : Fin n) (w : List (Fin n)) (hw : trace H v w) :
    trace G v w := by
  induction w with
  | nil => trivial
  | cons x w ih => exact ⟨h hw.1,ih hw.2⟩

theorem cycles_mono (h : H ≤ G) (v : Fin n) (s : ℕ) : cycles H v s ⊆ cycles G v s := by
  intro w hw
  obtain ⟨hr,hc⟩ := mem_filter.mp hw
  obtain ⟨⟨hl,ht⟩,he⟩ := (mem_runs H v).mp hr
  exact mem_filter.mpr ⟨(mem_runs G v).mpr ⟨⟨hl,trace_mono h v _ ht⟩,he⟩,hc⟩

theorem deleted (hs : S ⊆ A) :
    ∀ i j, mat (A \ S) i j = mat A i j - mat S i j := by
  intro i j
  by_cases h : (i,j) ∈ S
  · simp [mat,h,hs h]
  · simp [mat,h]

def Small (A : Edges n) (z : ℝ) : Prop :=
  (∀ i, ((row A i).card:ℝ) ≤ z) ∧ (∀ i, ((col A i).card:ℝ) ≤ z)

theorem loss_bound (hs : S ⊆ A) (hu : Small A (a + 5*E))
    (hr : ∀ i, (row S i).card = a) (hc : ∀ j, (col S j).card = a) :
    Small (A \ S) (5*E) := by
  constructor
  · intro i
    rw [← entry_row]
    simp_rw [deleted hs]
    rw [sum_sub_distrib,entry_row,entry_row,hr]
    linarith [hu.1 i]
  · intro j
    rw [← entry_col]
    simp_rw [deleted hs]
    rw [sum_sub_distrib,entry_col,entry_col,hc]
    linarith [hu.2 j]

end AKSChecks.Arcs
end
