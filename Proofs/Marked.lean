import Expansion

/- Section 5. Mark the unique component through x and order every
other component. A direct injection keeps track of the factorial. -/
open Finset
noncomputable section
namespace AKSChecks.Marked

variable {A I : Type*} [DecidableEq I]

def orderings (s : Finset A) (rest : A → Finset I) (k : ℕ) :=
  s.sigma fun f => (univ : Finset (Fin k ≃ ↥(rest f)))

def pack (first : A → I) (rest : A → Finset I) (k : ℕ)
    (u : Σ f : A, Fin k ≃ ↥(rest f)) : I × (Fin k → I) :=
  (first u.1, fun i => (u.2 i).val)

omit [DecidableEq I] in
theorem range_pack (first : A → I) (rest : A → Finset I) (k : ℕ)
    (u : Σ f : A, Fin k ≃ ↥(rest f)) :
    Set.range (pack first rest k u).2 = ↑(rest u.1) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact (u.2 i).property
  · intro hx
    obtain ⟨i,hi⟩ := u.2.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩

theorem pack_inj (s : Finset A) (first : A → I) (rest : A → Finset I) (k : ℕ)
    (recover : ∀ f ∈ s, ∀ g ∈ s, first f = first g → rest f = rest g → f = g) :
    Set.InjOn (pack first rest k) ↑(orderings s rest k) := by
  rintro ⟨f,σ⟩ hf ⟨g,τ⟩ hg he
  have hrest := congrArg (fun p : I × (Fin k → I) => Set.range p.2) he
  dsimp only at hrest
  rw [range_pack,range_pack] at hrest
  have hfg : f = g := recover f (mem_sigma.mp hf).1 g (mem_sigma.mp hg).1
    (congrArg Prod.fst he) (Finset.coe_injective hrest)
  subst g
  have hστ : σ = τ := by
    ext i
    exact congrFun (congrArg Prod.snd he) i
  rw [hστ]

theorem ordered_sum (s : Finset A) (first : A → I) (rest : A → Finset I) (k : ℕ)
    (marked all : Finset I) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (recover : ∀ f ∈ s, ∀ g ∈ s, first f = first g → rest f = rest g → f = g)
    (root : ∀ f ∈ s, first f ∈ marked) (others : ∀ f ∈ s, rest f ⊆ all)
    (length : ∀ f ∈ s, (rest f).card = k) :
    ∑ f ∈ s, (k.factorial:ℝ) * (p (first f) * ∏ i ∈ rest f, p i) ≤
      (∑ i ∈ marked, p i) * (∑ i ∈ all, p i)^k := by
  classical
  let value (u : I × (Fin k → I)) := p u.1 * ∏ i, p (u.2 i)
  let big := marked ×ˢ Fintype.piFinset (fun _ : Fin k => all)
  have hsub : (orderings s rest k).image (pack first rest k) ⊆ big := by
    intro u hu
    obtain ⟨⟨f,σ⟩,hf,rfl⟩ := mem_image.mp hu
    have hm := (mem_sigma.mp hf).1
    exact mem_product.mpr ⟨root f hm,Fintype.mem_piFinset.mpr
      (fun i => others f hm (σ i).property)⟩
  calc
    _ = ∑ u ∈ (orderings s rest k).image (pack first rest k), value u := by
      rw [sum_image (pack_inj s first rest k recover),orderings,sum_sigma]
      apply sum_congr rfl
      intro f hf
      have ht : ∀ σ : Fin k ≃ ↥(rest f), value (pack first rest k ⟨f,σ⟩) =
          p (first f) * ∏ i ∈ rest f, p i := by
        intro σ
        have h := Equiv.prod_comp σ (fun i => p i.val)
        rw [← attach_eq_univ,prod_attach] at h
        exact congrArg (fun z => p (first f) * z) h
      have he : Fintype.card (Fin k) = Fintype.card ↥(rest f) := by simp [length f hf]
      simp only [ht,sum_const,card_univ,Fintype.card_equiv (Fintype.equivOfCardEq he),
        Fintype.card_fin,nsmul_eq_mul]
    _ ≤ ∑ u ∈ big, value u := sum_le_sum_of_subset_of_nonneg hsub
      (fun u _ _ => mul_nonneg (hp _) (prod_nonneg fun _ _ => hp _))
    _ = _ := by
      unfold big value
      rw [sum_product]
      have h : (∑ f ∈ Fintype.piFinset (fun _ : Fin k => all), ∏ i, p (f i)) =
          (∑ i ∈ all, p i)^k := by
        rw [← prod_univ_sum (fun _ : Fin k => all) (fun _ i => p i),prod_const,
          card_univ,Fintype.card_fin]
      simp only [← mul_sum,h,← sum_mul]

theorem fixed_components (s : Finset A) (first : A → I) (rest : A → Finset I) (k : ℕ)
    (marked all : Finset I) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (recover : ∀ f ∈ s, ∀ g ∈ s, first f = first g → rest f = rest g → f = g)
    (root : ∀ f ∈ s, first f ∈ marked) (others : ∀ f ∈ s, rest f ⊆ all)
    (length : ∀ f ∈ s, (rest f).card = k)
    {h n : ℝ} (hn : 0 < n) (hm : ∑ i ∈ marked, p i ≤ h) (hw : ∑ i ∈ all, p i ≤ n*h)
    (cost : A → ℝ) (hc : ∀ f ∈ s, cost f ≤
      ((k+1).factorial:ℝ) / n^k * (p (first f) * ∏ i ∈ rest f, p i)) :
    ∑ f ∈ s, cost f ≤ ((k:ℝ)+1) * h^(k+1) := by
  have h0 : 0 ≤ h := (sum_nonneg fun i _ => hp i).trans hm
  have hsum := ordered_sum s first rest k marked all p hp recover root others length
  have hprod := mul_le_mul hm (pow_le_pow_left₀ (sum_nonneg fun _ _ => hp _) hw k)
    (pow_nonneg (sum_nonneg fun _ _ => hp _) k) h0
  apply (sum_le_sum hc).trans
  calc
    _ = (((k:ℝ)+1) / n^k) *
      ∑ f ∈ s, (k.factorial:ℝ) * (p (first f) * ∏ i ∈ rest f, p i) := by
      rw [mul_sum,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      apply sum_congr rfl
      intro f _
      ring
    _ ≤ (((k:ℝ)+1) / n^k) * (h*(n*h)^k) :=
      mul_le_mul_of_nonneg_left (hsum.trans hprod) (by positivity)
    _ = _ := by rw [mul_pow,pow_succ]; field_simp; ring

theorem short_series (N : ℕ) {h : ℝ} (hp : 0 ≤ h) (hsmall : h ≤ 1/4) :
    ∑ k ∈ range N, ((k:ℝ)+1)*h^(k+1) ≤ 1/2 := by
  have hg (n : ℕ) : (n:ℝ)+1 ≤ 2^n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Nat.cast_succ,pow_succ]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have he : (∑ k ∈ range N, (1/2:ℝ)^k * (1/4)) + (1/2:ℝ)^N / 2 = 1/2 := by
    induction N with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ,pow_succ]; linarith
  calc
    _ ≤ ∑ k ∈ range N, (1/2:ℝ)^k * (1/4) := by
      apply sum_le_sum
      intro k _
      apply (mul_le_mul (hg k) (pow_le_pow_left₀ hp hsmall (k+1))
        (by positivity) (by positivity)).trans
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num
    _ ≤ _ := by linarith [show 0 ≤ (1/2:ℝ)^N by positivity]

theorem marked_bound (s : Finset A) (first : A → I) (rest : A → Finset I)
    (marked all : Finset I) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (recover : ∀ f ∈ s, ∀ g ∈ s, first f = first g → rest f = rest g → f = g)
    (root : ∀ f ∈ s, first f ∈ marked) (others : ∀ f ∈ s, rest f ⊆ all)
    {n : ℝ} (hn : 0 < n) (hm : ∑ i ∈ marked, p i ≤ 1/4) (hw : ∑ i ∈ all, p i ≤ n*(1/4))
    (cost : A → ℝ) (hc : ∀ f ∈ s, cost f ≤
      (((rest f).card+1).factorial:ℝ) / n^(rest f).card * (p (first f) * ∏ i ∈ rest f, p i)) :
    ∑ f ∈ s, cost f ≤ 1/2 := by
  have hb : ∀ f ∈ s, (rest f).card ∈ range (all.card+1) :=
    fun f hf => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (others f hf)))
  rw [← sum_fiberwise_of_maps_to hb]
  apply le_trans _ (short_series (all.card+1) (by norm_num : (0:ℝ) ≤ 1/4) le_rfl)
  apply sum_le_sum
  intro k _
  apply fixed_components _ first rest k marked all p hp _ _ _ _ hn hm hw cost
  · intro f hf
    obtain ⟨hm',he⟩ := mem_filter.mp hf
    simpa only [he] using hc f hm'
  · intro f hf g hg
    exact recover f (mem_filter.mp hf).1 g (mem_filter.mp hg).1
  · exact fun f hf => root f (mem_filter.mp hf).1
  · exact fun f hf => others f (mem_filter.mp hf).1
  · exact fun f hf => (mem_filter.mp hf).2

/-- It suffices to prove the bound at each vertex. Counting every
component at all its vertices only increases its total weight. -/
theorem forget_root {V : Type*} [Fintype V] (all : Finset I)
    (atVertex : V → Finset I) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (cover : ∀ i ∈ all, ∃ v, i ∈ atVertex v)
    (small : ∀ v, ∑ i ∈ atVertex v, p i ≤ 1/4) :
    ∑ i ∈ all, p i ≤ (Fintype.card V:ℝ) * (1/4) := by
  classical
  calc
    _ ≤ ∑ i ∈ all, ∑ v : V, if i ∈ atVertex v then p i else 0 := by
      apply sum_le_sum
      intro i hi
      obtain ⟨v,hv⟩ := cover i hi
      have hh := single_le_sum (s := univ) (f := fun z => if i ∈ atVertex z then p i else 0)
        (fun z _ => by dsimp; split <;> simp [hp]) (mem_univ v)
      simpa only [if_pos hv] using hh
    _ ≤ ∑ _ : V, (1/4:ℝ) := by
      rw [sum_comm]
      apply sum_le_sum
      intro v _
      rw [sum_ite_mem]
      exact (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => hp i)).trans (small v)
    _ = _ := by simp [nsmul_eq_mul]

theorem component_series (N : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/5) :
    ∑ k ∈ range N, s^(k+1) ≤ 1/4 := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ s (_+1)]
    rw [← sum_mul,pow_one]
    nlinarith

end AKSChecks.Marked
end
