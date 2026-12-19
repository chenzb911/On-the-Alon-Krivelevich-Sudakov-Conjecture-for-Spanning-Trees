import Records
import Supply
import Evaluation
import Trees

/- Coupling the combinatorial and probabilistic parts of Section 3.
The model conditions are instantiated for the lifted and projected
labels in the proof of the paired exposure estimate. -/

open Finset
noncomputable section

namespace AKSChecks.Geometry.Rooting
variable {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype V]
variable {Q : Rooting E V} {T R : Finset E} {γ : E → ℝ} {C : Finset (Conflict V)}

/-- Record exactly the additional marks made in one move. A pair of
segments has no marks linking their two owners. -/
inductive TaggedStep (Q : Rooting E V) (T : Finset E) (γ : E → ℝ)
    (C : Finset (Conflict V)) (R : Finset E) (e : E) :
    Finset E → Finset E → Finset E → Finset V → Prop
  | single (h : γ e = 1) : TaggedStep Q T γ C R e {e} {e} ∅ ∅
  | fork {w} (hw : w ∈ C) (hg : γ e < 1) (hf : w.fork = true)
      (hr : Q.block T e = ∅) (hl : w.left ∈ Q.below e) (hu : w.right ∈ Q.below e) :
      TaggedStep Q T γ C R e (Q.path R w.left ∪ Q.path R w.right) ∅ {e} {w.left,w.right}
  | target {w x y} (hw : w ∈ C) (hg : γ e < 1) (hxy : EitherEnd w x y)
      (hy : y ∈ Q.below e) (hx : x ∈ Q.known R)
      (hb : Q.signature T x = Q.block T e ∨
        ∃ s ∈ T, Q.signature T x = insert s (Q.block T e))
      (coord : w.fork = true → Q.block T e = ∅) :
      TaggedStep Q T γ C R e (Q.path R y) ∅ ∅ ∅
  | pair {w x y f} (hw : w ∈ C) (hg : γ e < 1) (hxy : EitherEnd w x y)
      (hy : y ∈ Q.below e) (hf : f ∈ Q.front R) (hf0 : γ f < 1)
      (hx : x ∈ Q.below f) (hne : f ≠ e) (hb : Q.block T f = Q.block T e)
      (hd : Disjoint (Q.path R x) (Q.path R y))
      (coord : w.fork = true → Q.block T e = ∅) :
      TaggedStep Q T γ C R e (Q.path R x ∪ Q.path R y) ∅ ∅ ∅

inductive Tagged (Q : Rooting E V) (T : Finset E) (γ : E → ℝ)
    (C : Finset (Conflict V)) : Finset E → Record E V → Prop
  | done : Tagged Q T γ C ∅ ⟨T,id,∅,∅,∅⟩
  | move {R J r s f v} (hr : R.Nonempty)
      (step : TaggedStep Q T γ C R (Q.pick T γ hr) J s f v)
      (hj : J ⊆ R) (hn : J.Nonempty) (next : Tagged Q T γ C (R \ J) r) :
      Tagged Q T γ C R ⟨T, glue J (Q.moveOwner R) r.owner, s ∪ r.singles,
        f ∪ r.forks, v ∪ r.marks⟩

theorem tag_step {e : E} {J : Finset E} (he : e ∈ R)
    (hs : Step Q T γ C R e J) :
    ∃ s ⊆ R, ∃ f ⊆ R, ∃ v, TaggedStep Q T γ C R e J s f v := by
  cases hs with
  | singleton h => exact ⟨_,singleton_subset_iff.mpr he,_,empty_subset _,_,.single h⟩
  | fork hw hg hf hr hl hu =>
      exact ⟨_,empty_subset _,_,singleton_subset_iff.mpr he,_,.fork hw hg hf hr hl hu⟩
  | target hw hg hxy hy hx hb coord =>
      exact ⟨_,empty_subset _,_,empty_subset _,_,.target hw hg hxy hy hx hb coord⟩
  | pair hw hg hxy hy hf hf0 hx hne hb hd coord =>
      exact ⟨_,empty_subset _,_,empty_subset _,_,.pair hw hg hxy hy hf hf0 hx hne hb hd coord⟩

theorem tag_schedule {owner : E → E} (h : Assigned Q T γ C R owner) :
    ∃ r, Tagged Q T γ C R r ∧ r.owner = owner ∧ r.cut = T ∧ r.singles ⊆ R ∧ r.forks ⊆ R := by
  induction h with
  | done => exact ⟨_,.done,rfl,rfl,Subset.rfl,Subset.rfl⟩
  | @move R J f hr hs hj hn _ ih =>
    obtain ⟨r,htr,he,_,hsi,hfo⟩ := ih
    have hep := (mem_filter.mp (Classical.choose_spec (Q.exists_pick T γ hr)).1).1
    obtain ⟨s,hS,F,hF,v,hm⟩ := tag_step hep hs
    refine ⟨_,.move hr hm hj hn htr,?_,rfl,union_subset hS (hsi.trans sdiff_subset),
      union_subset hF (hfo.trans sdiff_subset)⟩
    exact congrArg (glue J (Q.moveOwner R)) he

theorem record_exists (Q : Rooting E V) (γ : E → ℝ) (C : Finset (Conflict V))
    (sep : Set.InjOn Q.below ↑Q.edges) (hn : ∀ e ∈ Q.edges, (Q.below e).Nonempty)
    (hg : ∀ e ∈ Q.edges, γ e ≤ 1)
    (hnz : (∑ S ∈ cuts Q.edges (C.image Q.region), (-1 : ℤ)^S.card) ≠ 0) :
    ∃ r, Q.fits r ∧ r.cut ∈ cuts Q.edges (C.image Q.region) ∧ Q.Tagged r.cut γ C Q.edges r := by
  classical
  obtain ⟨T,hT,f,ha,hp⟩ := partition_from_nonzero Q γ C sep hn hg hnz
  obtain ⟨r,ht,hf,hc,hs,hfo⟩ := tag_schedule ha
  rw [← hf] at hp
  subst T
  exact ⟨r,⟨mem_powerset.mp (mem_filter.mp hT).1,hp,hs,hfo⟩,hT,ht⟩

end AKSChecks.Geometry.Rooting

namespace AKSChecks.Paired
open Geometry Geometry.Rooting
variable {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype V]

omit [DecidableEq E] in
theorem restore_cost (M I : Finset E) (m : ℕ) (t : E → ℕ) (a : E → ℝ)
    {G D : ℝ} (hg : 0 ≤ G) (ha : ∀ e ∈ M, 1 ≤ a e)
    (hi : I ⊆ M) (ht : ∑ e ∈ I, t e ≤ 2*m)
    (hp : ∏ e ∈ M, a e ≤ Real.exp m * D) :
    G * (∏ e ∈ I, (2:ℝ)^(4 * t e) * a e) ≤ Real.exp (9*m) * (D * G) := by
  classical
  have h0 : 0 ≤ ∏ e ∈ I, a e := prod_nonneg fun i h => zero_le_one.trans (ha i (hi h))
  have hprod : ∏ e ∈ I, a e ≤ ∏ e ∈ M, a e := by
    rw [← prod_sdiff hi]
    apply le_mul_of_one_le_left h0
    have hx := prod_le_prod (s := M \ I) (f := fun _ => (1:ℝ)) (g := a)
      (fun _ _ => zero_le_one) (fun i h => ha i (mem_sdiff.mp h).1)
    simpa only [prod_const_one] using hx
  have ht' : (∑ e ∈ I, 4 * t e) ≤ 8*m := by rw [← mul_sum]; omega
  have hpow : (2:ℝ)^(∑ e ∈ I, 4 * t e) ≤ Real.exp (8*m) := by
    calc
      _ ≤ Real.exp 1 ^ (8*m) := by
        apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht').trans
        exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [prod_mul_distrib, prod_pow_eq_pow_sum]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hpow (hprod.trans hp) h0 (Real.exp_pos _).le) hg).trans
  rw [show (9:ℝ)*m = 8*m + m by ring, Real.exp_add]
  exact le_of_eq (by ring)

def relevant {Ω : Type*} (Q : Rooting E V) (γ : E → ℝ) (C : Ω → Finset (Conflict V))
    (event : Finset Ω) (r : Record E V) :=
  Q.fits r ∧ ∃ x ∈ event, r.cut ∈ cuts Q.edges ((C x).image Q.region) ∧ Q.Tagged r.cut γ (C x) Q.edges r

/-- The random-labeling interface. Each tagged schedule must lead to
an accepted history for its compressed record. The quantitative inputs
are one-step mass relations, local counts and matrix/transition data.
There is no assumed upper bound on a record's success probability. -/
theorem multicut_probability
    {Ω H A B : Type*} {X : B → Type*} [DecidableEq H]
    [DecidableEq B] [Fintype B] [∀ b, Fintype (X b)] [∀ b, DecidableEq (X b)]
    (Q : Rooting E V) (γ : E → ℝ) (C : Ω → Finset (Conflict V))
    (event : Finset Ω) (wt : Ω → ℝ) (hw : ∀ x, 0 ≤ wt x)
    (nonzero : ∀ x ∈ event, (∑ S ∈ cuts Q.edges ((C x).image Q.region), (-1:ℤ)^S.card) ≠ 0)
    (sep : Set.InjOn Q.below ↑Q.edges) (hn : ∀ e ∈ Q.edges, (Q.below e).Nonempty)
    (hsize : Fintype.card V ≤ 2 * Q.edges.card)
    (hg : ∀ e ∈ Q.edges, 0 ≤ γ e ∧ γ e ≤ 1)
    (p : Record E V → Process Ω H A) (init : Record E V → H)
    (segment : Record E V → H → Bool) (tax : Record E V → H → ℝ)
    (realized : ∀ x ∈ event, ∀ r, Q.fits r → r.cut ∈ cuts Q.edges ((C x).image Q.region) → Q.Tagged r.cut γ (C x) Q.edges r →
      x ∈ (p r).good (init r))
    (a : E → ℝ) (vol : Record E V → E → ℕ) (I : Record E V → Finset E)
    {D f : ℝ} (hd : 0 ≤ D) (ha : ∀ e ∈ Q.edges, 1 ≤ a e)
    (pos : ∏ e ∈ Q.edges, a e ≤ Real.exp Q.edges.card * D)
    (part : ∀ r, relevant Q γ C event r → I r ⊆ Q.edges)
    (size : ∀ r, relevant Q γ C event r → ∑ e ∈ I r, vol r e ≤ 2*Q.edges.card)
    (remaining : ∀ r, relevant Q γ C event r → (p r).remaining (init r) =
      (∏ e ∈ Q.edges, γ e) * ∏ e ∈ I r, (2:ℝ)^(4 * vol r e) * a e)
    (same : ∀ r, relevant Q γ C event r → (p r).wt = wt)
    (norm : ∀ r, relevant Q γ C event r → (p r).prob ((p r).cyl (init r)) = 1)
    (valid : ∀ r, relevant Q γ C event r → (p r).Valid)
    (other : ∀ r, relevant Q γ C event r → ∀ z, segment r z = false → (p r).factor z ≤ Real.exp (tax r z))
    (spent : ∀ r, relevant Q γ C event r → ∀ S, (p r).Completion (init r) S →
      ∑ z ∈ S, (if segment r z then 0 else tax r z) ≤ f*Q.edges.card)
    (data : ∀ r, relevant Q γ C event r → ∀ S, (p r).Completion (init r) S →
      Nonempty (Process.Accounting (p r) S B X Q.edges.card (segment r))) :
    ∑ x ∈ event, wt x ≤ (Real.exp (111+f))^Q.edges.card * (D * ∏ e ∈ Q.edges, γ e) := by
  classical
  have hex (x : Ω) (hx : x ∈ event) := record_exists Q γ (C x) sep hn
    (fun e he => (hg e he).2) (nonzero x hx)
  choose recd ok test tag using hex
  let R := event.attach.image fun x => recd x.1 x.2
  have hrec (r : Record E V) (hr : r ∈ R) : relevant Q γ C event r := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hr
    exact ⟨ok x.1 x.2,x.1,x.2,test x.1 x.2,tag x.1 x.2⟩
  have hcov (x : Ω) (hx : x ∈ event) : ∃ r ∈ R, x ∈ (p r).good (init r) :=
    ⟨recd x hx,mem_image.mpr ⟨⟨x,hx⟩,mem_attach _ _,rfl⟩,realized x hx _ (ok x hx) (test x hx) (tag x hx)⟩
  have hcard : (R.card : ℝ) ≤ Real.exp (6 * Q.edges.card) := by
    have h1 : (R.card : ℝ) ≤ 64^Q.edges.card := by
      exact_mod_cast records_card hn hsize R (fun i hi => (hrec i hi).1)
    apply h1.trans
    rw [mul_comm, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by norm_num)
    have hexp : (2:ℝ)^6 ≤ (Real.exp 1)^6 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
    rw [← Real.exp_nat_mul] at hexp
    norm_num at hexp
    exact hexp
  have g0 : 0 ≤ ∏ e ∈ Q.edges, γ e := prod_nonneg fun e he => (hg e he).1
  have hcost (r : Record E V) (hr : r ∈ R) :
      (p r).remaining (init r) ≤ Real.exp (9 * Q.edges.card) * (D * ∏ e ∈ Q.edges, γ e) := by
    have hh := hrec r hr
    rw [remaining r hh]
    exact restore_cost _ _ _ _ _ g0 ha (part r hh) (size r hh) pos
  have h := finite_exposure R event wt hw p init segment tax hd g0 hcard hcov
    (fun i hi => same i (hrec i hi)) (fun i hi => norm i (hrec i hi)) hcost
    (fun i hi => valid i (hrec i hi)) (fun i hi => other i (hrec i hi))
    (fun i hi => spent i (hrec i hi)) (fun i hi => data i (hrec i hi))
  rw [← Real.exp_nat_mul, mul_comm (Q.edges.card:ℝ)]
  norm_num at h
  exact h
end AKSChecks.Paired
end
