import BlockSplit

/- Exact multiplication of two labeling sums over disjoint supports.
The sums use all maps. The restrictions on labels are encoded in
functions of the values on the appropriate vertex support. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Sampling.Forest.Blocks
variable {n : ℕ} {A B F : Edges n}
abbrev Labels (F : Edges n) := ↥(vertices F) → Fin n
abbrev Test (n : ℕ) := (Fin n → Fin n) → ℂ

def Local (A : Edges n) (p : Test n) : Prop :=
  ∀ f g, Set.EqOn f g ↑(vertices A) → p f = p g

def restrict (A : Edges n) (f : Fin n → Fin n) : Labels A := fun x => f x.val

theorem extend_eq (f : Labels A) {x : Fin n} (h : x ∈ vertices A) :
    extendLabel f x = f ⟨x,h⟩ := dif_pos h

theorem ext_res (A : Edges n) (f : Fin n → Fin n) :
    Set.EqOn (extendLabel (restrict A f)) f ↑(vertices A) :=
  fun _ hx => extend_eq _ hx

def assignmentEquiv (hd : Disjoint (vertices A) (vertices B)) :
    Labels (A ∪ B) ≃ Labels A × Labels B where
  toFun f := (restrict A (extendLabel f),restrict B (extendLabel f))
  invFun u x := if x.val ∈ vertices A then extendLabel u.1 x.val else extendLabel u.2 x.val
  left_inv f := by
    funext x
    have hx : x.val ∈ vertices A ∪ vertices B := by simpa only [v_union] using x.property
    dsimp only
    split
    · rename_i h
      exact (ext_res A _ h).trans (extend_eq f x.property)
    · rename_i h
      exact (ext_res B _ ((mem_union.mp hx).resolve_left h)).trans (extend_eq f x.property)
  right_inv u := by
    apply Prod.ext
    · funext x
      dsimp only [restrict]
      rw [extend_eq _ (vertex_sub (subset_union_left (s₁ := A) (s₂ := B)) x.property)]
      exact (if_pos x.property).trans (extend_eq u.1 x.property)
    · funext x
      dsimp only [restrict]
      rw [extend_eq _ (vertex_sub (subset_union_right (s₁ := A) (s₂ := B)) x.property)]
      have hn : x.val ∉ vertices A := fun h => disjoint_left.mp hd h x.property
      exact (if_neg hn).trans (extend_eq u.2 x.property)

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
def raw (F : Edges n) (f : Fin n → Fin n) := ∏ e ∈ F, W G k (f e.1) (f e.2)
def integral (F : Edges n) (p : Test n) :=
  (n:ℂ)^F.card / (n:ℂ)^(vertices F).card *
    ∑ f : Labels F, p (extendLabel f) * raw G k F (extendLabel f)

theorem raw_eq (f : Labels F) :
    raw G k F (extendLabel f) = ∏ e : ↥F, W G k (f (fstV e)) (f (sndV e)) := by
  unfold raw
  rw [← prod_attach,attach_eq_univ]
  apply prod_congr rfl
  intro e _
  rw [extend_eq _ (edge_support _ _ e.property).1,extend_eq _ (edge_support _ _ e.property).2]
  rfl

theorem raw_local (F : Edges n) : Local F (raw G k F) := by
  intro f g h
  exact prod_congr rfl fun e he => by
    rw [h (edge_support _ _ he).1,h (edge_support _ _ he).2]

theorem integral_congr (F : Edges n) {p q : Test n} (h : ∀ f, p f = q f) :
    integral G k F p = integral G k F q := by rw [funext h]

theorem integral_factor (hd : Disjoint (vertices A) (vertices B))
    {p q : Test n} (hp : Local A p) (hq : Local B q) :
    integral G k A p * integral G k B q = integral G k (A ∪ B) (fun f => p f * q f) := by
  have he := edge_sep hd
  rw [integral,integral,integral,card_union_of_disjoint he,v_card hd,pow_add,pow_add,
    mul_mul_mul_comm,div_mul_div_comm,sum_mul_sum,← Fintype.sum_prod_type
      (fun ab : Labels A × Labels B => p (extendLabel ab.1) * raw G k A (extendLabel ab.1) *
        (q (extendLabel ab.2) * raw G k B (extendLabel ab.2)))]
  congr 1
  symm
  apply Fintype.sum_equiv (assignmentEquiv hd)
  intro f
  change _ = p (extendLabel (restrict A (extendLabel f))) * raw G k A (extendLabel (restrict A (extendLabel f))) *
    (q (extendLabel (restrict B (extendLabel f))) * raw G k B (extendLabel (restrict B (extendLabel f))))
  rw [hp _ _ (ext_res _ _),hq _ _ (ext_res _ _),raw_local G k A _ _ (ext_res _ _),
    raw_local G k B _ _ (ext_res _ _),raw,prod_union he]
  exact mul_mul_mul_comm _ _ _ _

theorem integral_sum {ι : Type*} (F : Edges n) (s : Finset ι) (p : ι → Test n) :
    ∑ i ∈ s, integral G k F (p i) = integral G k F (fun f => ∑ i ∈ s, p i f) := by
  unfold integral
  simp_rw [sum_mul]
  rw [← mul_sum,sum_comm]

theorem injective_extend (f : Labels F) :
    Set.InjOn (extendLabel f) ↑(vertices F) ↔ Function.Injective f := by
  constructor
  · intro h x y he
    exact Subtype.ext (h x.property y.property (by rw [extend_eq _ x.property,extend_eq _ y.property]; exact he))
  · intro h x hx y hy he
    rw [extend_eq _ hx,extend_eq _ hy] at he
    exact congrArg Subtype.val (h he)

def injTest (F : Edges n) (f : Fin n → Fin n) : ℂ :=
  if Set.InjOn f ↑(vertices F) then 1 else 0

theorem moment_integral (F : Edges n) : moment G k F = integral G k F (injTest F) := by
  rw [moment,integral]
  congr 1
  simp_rw [injTest,ite_mul,one_mul,zero_mul,← sum_filter]
  apply sum_bij (fun (f : ↥(vertices F) ↪ Fin n) _ => (f : Labels F))
  · exact fun f _ => mem_filter.mpr ⟨mem_univ _,(injective_extend _).mpr f.injective⟩
  · exact fun _ _ _ _ h => Function.Embedding.ext (congrFun h)
  · exact fun f h => ⟨⟨f,(injective_extend _).mp (mem_filter.mp h).2⟩,mem_univ _,rfl⟩
  · intro f _
    rw [injWeight,attach_eq_univ,raw_eq]

end AKSChecks.Sampling.Forest.Blocks
end
