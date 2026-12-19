import Switch

/- The multicut expansion for the actual product weight. The coupling
in Switch.lean works simultaneously for every cut, including the empty
one. Here the projection law transfers it to the original label sum. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports
open Multicut
variable {V : Type*} [DecidableEq V] [Fintype V] (q : Eliminate.Tree V)
variable {n d : ℕ} (o : Fin n) (a : Atlas n d) (F : Finset (V × V))

def valid (F : Finset (V × V)) (f : V → Fin n) := ∀ p ∈ F, f p.1 ≠ f p.2

def experiment : Model V (V → Fin n) where
  edges := edges q
  space := univ.filter fun f => f q.root = o
  legal := (univ.filter fun f => f q.root = o).filter (valid F)
  step := fun f v => a.P (f (q.parent v)) (f v)
  uniform := fun _ _ => 1/(n:ℝ)
  regions := fun U f => regions q a F U (forced q a U f)

theorem weight_eq (U : Finset V) (hu : U ⊆ edges q) (f : V → Fin n) :
    (experiment q o a F).wt U f = ∏ i ∈ edges q, likelihood q a U f i := by
  refine Eq.trans ?_ (prod_sdiff hu (f := likelihood q a U f))
  rw [Model.wt]
  apply congrArg₂ (· * ·)
  · apply prod_congr rfl
    intro i hi
    exact (if_neg (mem_sdiff.mp hi).2).symm
  · apply prod_congr rfl
    intro i hi
    exact (if_pos hi).symm

omit [Fintype V] in
theorem tag_empty (U : Finset V) (x : V) : tag q U ∅ x = none := by
  induction x using (measure q.depth).wf.induction with
  | h x ih =>
    rw [tag]
    split
    · rfl
    next hr => simp [ih _ (q.up _ hr)]

theorem uncut (U : Finset V) :
    ((experiment q o a F).space.filter fun f =>
      ∅ ∈ cuts (experiment q o a F).edges ((experiment q o a F).regions U f)) =
      (experiment q o a F).legal := by
  ext f
  simp only [experiment,mem_filter,component_test q a F _ (empty_subset (edges q)),
    passes,tag_empty,if_true,true_implies,forced_proj,valid]

theorem integrated (hn : 0 < n) (hd : 0 < d) (U : Finset V) (hu : U ⊆ edges q)
    (L : (V → Lift n d) → ℝ) :
    (∑ f ∈ (experiment q o a F).space,
      L (forced q a U f) * (experiment q o a F).wt U f) =
    ∑ w, L (simulate q o U w) * chance w := by
  have ht := integrate q o a hn hd U (fun f => L (forced q a U f))
  simp only [show ∀ w : V → Seed n d,
      forced q a U (labels q a o U w) = simulate q o U w from
        fun w => funext (actual_forced q o a U w)] at ht
  simp_rw [weight_eq q o a F U hu]
  exact ht.symm

theorem test_seeds (hn : 0 < n) (hd : 0 < d) (U S : Finset V) (hu : U ⊆ edges q) :
    (experiment q o a F).test S U =
      ∑ w, if S ∈ cuts (edges q) (regions q a F U (simulate q o U w)) then chance w else 0 := by
  have h := integrated q o a F hn hd U hu
    (fun z => if S ∈ cuts (edges q) (regions q a F U z) then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul] at h
  exact h

theorem switch_law (hn : 0 < n) (hd : 0 < d) {S U U' : Finset V} (hs : S ⊆ edges q)
    (hu : U ⊆ edges q) (hu' : U' ⊆ edges q) (same : ∀ x ∉ S, x ∈ U ↔ x ∈ U') :
    (experiment q o a F).test S U = (experiment q o a F).test S U' := by
  rw [test_seeds q o a F hn hd U S hu,test_seeds q o a F hn hd U' S hu']
  exact sum_congr rfl fun w _ => if_congr (pointwise_switch q o w a F hs same) rfl rfl

theorem toggle_law (hn : 0 < n) (hd : 0 < d) {S U : Finset V} (hs : S ⊆ edges q)
    (hu : U ⊆ edges q) {e : V} (he : e ∈ S) :
    (experiment q o a F).test S (toggle e U) = (experiment q o a F).test S U := by
  have hb : toggle e U ⊆ edges q := by
    unfold toggle
    split
    · exact (erase_subset _ _).trans hu
    · exact insert_subset (hs he) hu
  apply switch_law q o a F hn hd hs hb hu
  intro x hx
  have hxe : x ≠ e := fun heq => hx (heq.symm ▸ he)
  unfold toggle
  split <;> simp [hxe]

theorem switch_exists (hn : 0 < n) (hd : 0 < d) :
    ∀ S ∈ (experiment q o a F).edges.powerset, S ≠ ∅ →
    ∃ e ∈ S, ∀ U ∈ (experiment q o a F).edges.powerset,
      (experiment q o a F).test S (toggle e U) = (experiment q o a F).test S U := by
  intro S hs hne
  obtain ⟨e,he,_⟩ := exists_max_image S q.depth (nonempty_iff_ne_empty.mpr hne)
  exact ⟨e,he,fun U hu => toggle_law q o a F hn hd (mem_powerset.mp hs) (mem_powerset.mp hu) he⟩

def signedValue (U : Finset V) (z : V → Lift n d) : ℤ :=
  ∑ S ∈ cuts (edges q) (regions q a F U z), (-1:ℤ)^S.card

theorem expansion (hn : 0 < n) (hd : 0 < d) :
    (experiment q o a F).legalSum =
      ∑ U ∈ (edges q).powerset, (-1:ℝ)^U.card *
        ∑ w, (signedValue q a F U (simulate q o U w):ℝ) * chance w := by
  rw [Model.expansion _ (fun U _ => uncut q o a F U) (switch_exists q o a F hn hd)]
  apply sum_congr rfl
  intro U hu
  exact congrArg ((-1:ℝ)^U.card * ·)
    (integrated q o a F hn hd U (mem_powerset.mp hu) (fun z => (signedValue q a F U z:ℝ)))

end AKSChecks.Ports
end
