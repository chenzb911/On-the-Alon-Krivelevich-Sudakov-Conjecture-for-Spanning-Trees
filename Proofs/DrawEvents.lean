import DrawCycles

/- The dependency neighbourhood of a star is paid for at its centre.
For a cycle it suffices to use the vertices lying on the cycle. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Draw
open Sampling Paired.Seeds ProductLaw Routes Rings
variable {n : ℕ} {q D p : ℝ}

abbrev Test (n : ℕ) := (Fin n × Bool × Bool) ⊕ Finset (Sym2 (Fin n))

def cost (p D : ℝ) : Test n → ℝ
  | .inl _ => 8 * Real.exp (-D/1000)
  | .inr S => 2 * (8*p)^S.card

theorem cost_nonneg (hp : 0 ≤ p) (D : ℝ) (x : Test n) : 0 ≤ cost p D x := by
  cases x <;> simp only [cost] <;> positivity

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def scope : Test n → Finset (Sym2 (Fin n))
  | .inl t => star G t.1
  | .inr S => S

def bad (D : ℝ) : Test n → Ω n → Prop
  | .inl (v,b,d), w => ¬(7*D/8 ≤ deg G w v b d ∧ deg G w v b d ≤ 9*D/8)
  | .inr S, w => survive S w

def around (D : ℝ) (v : Fin n) : Finset (Test n) :=
  ((insert v (G.neighborFinset v) ×ˢ (univ : Finset (Bool × Bool))).image Sum.inl) ∪
    ((shortAt G D v).image Sum.inr)

def tests (D : ℝ) := univ.biUnion (around G D)

def good (D : ℝ) : Ω n → Prop := avoid (bad G D) (tests G D)

theorem bad_reads (D : ℝ) (x : Test n) : Reads (scope G x) (bad G D x) := by
  rcases x with ⟨v,b,d⟩|S
  · intro u w h
    simp only [bad,deg_reads G v b d u w h]
  · exact survive_reads S

theorem inl_around {v x : Fin n} {b d : Bool} :
    Sum.inl (x,b,d) ∈ around G D v ↔ x = v ∨ G.Adj v x := by
  simp [around]

theorem inr_around {v : Fin n} {S : Finset (Sym2 (Fin n))} :
    Sum.inr S ∈ around G D v ↔ S ∈ shortAt G D v := by
  simp [around]

theorem inl_tests (D : ℝ) (x : Fin n) (b d : Bool) :
    Sum.inl (x,b,d) ∈ tests G D :=
  mem_biUnion.mpr ⟨x,mem_univ _,(inl_around G).mpr (.inl rfl)⟩

theorem inr_tests {S : Finset (Sym2 (Fin n))} :
    Sum.inr S ∈ tests G D ↔ ∃ v, S ∈ shortAt G D v := by
  simp only [tests,mem_biUnion,mem_univ,true_and,inr_around]

theorem in_neighbourhood {x : Test n} {e : Sym2 (Fin n)} {v : Fin n}
    (h : x ∈ tests G D) (he : e ∈ scope G x) (hv : v ∈ e) : x ∈ around G D v := by
  rcases x with ⟨y,b,d⟩|S
  · apply (inl_around G).mpr
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    rcases Sym2.mem_iff.mp hv with rfl|rfl
    · exact .inl rfl
    · exact .inr ((G.mem_neighborFinset _ _).mp hz).symm
  · obtain ⟨u,hu⟩ := (inr_tests G).mp h
    exact (inr_around G).mpr (shortAt_rebase G hu he hv)

theorem good_degrees {w : Ω n} (h : good G D w) (v : Fin n) (b d : Bool) :
    7*D/8 ≤ deg G w v b d ∧ deg G w v b d ≤ 9*D/8 :=
  not_not.mp (h _ (inl_tests G D v b d))

theorem good_cycles {w : Ω n} (h : good G D w) :
    ∀ y s, (cycles (unionGraph G w) y s).Nonempty → (n:ℝ) < (240*D)^s :=
  good_girth G w (fun v _ hs => h _ ((inr_tests G).mpr ⟨v,hs⟩))

theorem around_bound (a : Prepared G q D)
    (hb : ∀ v, ((G.degree v:ℝ)+1)*32*Real.exp (-D/1000) ≤ 3/500) (v : Fin n) :
    ∑ x ∈ around G D v, cost (D/q) D x ≤ 1/50 := by
  have hD := a.dpos
  have hq := a.qpos
  have hc := cost_nonneg (n := n) (by positivity : 0 ≤ D/q) D
  unfold around
  apply (charge_union _ _ _ hc).trans
  have he : (∑ x ∈ ((insert v (G.neighborFinset v) ×ˢ (univ : Finset (Bool × Bool))).image
      (Sum.inl : (Fin n × Bool × Bool) → Test n)), cost (D/q) D x) ≤ 3/500 := by
    apply (sum_image_le_of_nonneg (fun _ _ => hc _)).trans
    have hm : v ∉ G.neighborFinset v := by simp
    simp only [cost,sum_const,nsmul_eq_mul,card_product,card_insert_of_not_mem hm,
      G.card_neighborFinset_eq_degree,card_univ,Fintype.card_prod,Fintype.card_bool]
    push_cast
    linarith [hb v]
  have hr : (∑ x ∈ ((shortAt G D v).image (Sum.inr : Finset (Sym2 (Fin n)) → Test n)),
      cost (D/q) D x) ≤ 14/1000 := by
    apply (sum_image_le_of_nonneg (fun _ _ => hc _)).trans
    simp only [cost,← mul_sum]
    linarith [shortAt_bound G a v]
  linarith

theorem cover_bound (hp : 0 ≤ p) (hb : ∀ v, ∑ x ∈ around G D v, cost p D x ≤ 1/50)
    (V : Finset (Fin n)) {U : Finset (Test n)} (hu : U ⊆ V.biUnion (around G D)) :
    ∑ x ∈ U, cost p D x ≤ V.card/50 := by
  apply (sum_le_sum_of_subset_of_nonneg hu (fun x _ _ => cost_nonneg hp _ x)).trans
  apply (charge_cover V _ _ (cost_nonneg hp D)).trans
  apply (sum_le_sum (fun v _ => hb v)).trans
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem near_bound (hp : 0 ≤ p) (hb : ∀ v, ∑ x ∈ around G D v, cost p D x ≤ 1/50)
    (S : Finset (Sym2 (Fin n))) (V : Finset (Fin n))
    (hv : ∀ e ∈ S, ∃ v ∈ V, v ∈ e) :
    ∑ x ∈ near (scope G) (tests G D) S, cost p D x ≤ V.card/50 := by
  apply cover_bound G hp hb V
  intro x hx
  obtain ⟨ht,hn⟩ := mem_filter.mp hx
  obtain ⟨e,he,hx⟩ := Finset.not_disjoint_iff.mp hn
  obtain ⟨v,hv',hve⟩ := hv e he
  exact mem_biUnion.mpr ⟨v,hv',in_neighbourhood G ht hx hve⟩

theorem ends (S : Finset (Sym2 (Fin n))) :
    ∃ V : Finset (Fin n), V.card ≤ S.card ∧ ∀ e ∈ S, ∃ v ∈ V, v ∈ e := by
  have he (e : Sym2 (Fin n)) : ∃ v, v ∈ e := by
    induction e using Sym2.inductionOn with
    | _ x y => exact ⟨x,Sym2.mem_mk_left _ _⟩
  choose f hf using he
  exact ⟨S.image f,card_image_le,fun e h => ⟨f e,mem_image_of_mem _ h,hf e⟩⟩

theorem near_size (hp : 0 ≤ p) (hb : ∀ v, ∑ x ∈ around G D v, cost p D x ≤ 1/50)
    (S : Finset (Sym2 (Fin n))) :
    ∑ x ∈ near (scope G) (tests G D) S, cost p D x ≤ S.card/50 := by
  obtain ⟨V,hv,hh⟩ := ends S
  exact (near_bound G hp hb S V hh).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hv) (by norm_num))

theorem near_star (hp : 0 ≤ p) (hb : ∀ v, ∑ x ∈ around G D v, cost p D x ≤ 1/50)
    (v : Fin n) :
    ∑ x ∈ near (scope G) (tests G D) (star G v), cost p D x ≤ 1/50 := by
  have he : ∀ e ∈ star G v, ∃ x ∈ ({v} : Finset (Fin n)), x ∈ e := by
    intro e he
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    exact ⟨v,mem_singleton_self _,Sym2.mem_mk_left _ _⟩
  simpa only [card_singleton,Nat.cast_one] using near_bound G hp hb _ _ he

end AKSChecks.Arcs.Draw
end
