import Panels

/- Count local starts by the actual parent and layer. Equality of
two local labels forces equality of the parents because the common
completion passes the cut test. Uniform starts are counted by their
distinct children. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports.Scene
open Geometry Geometry.Rooting Paired Paired.Fork Profile
variable {V I : Type*} [DecidableEq V] [Fintype V] {n d : ℕ} {c : Scene V n d}
variable (M : c.Board) {B : Finset V} {j : ℤ} {x y e : V}

theorem home_label (ha : c.Sound) (hx : c.Q.signature c.r.cut x = B)
    (hy : c.Q.signature c.r.cut y = B) (hi : j ∈ c.L.levels x) (hj : j ∈ c.L.levels y)
    (h : label M B x = label M B y) : x = y := by
  have diff (i k : V) (hs : c.Q.signature c.r.cut i = B) (ht : c.Q.signature c.r.cut k = B)
      (hz : label M B i = label M B k) (hf : (i,k) ∈ c.L.F) : False := by
    have same := (sig_eq c.L.q c.U c.r.cut ha.cut i k).mp (hs.trans ht.symm)
    have hp := ((component_test c.L.q c.a c.L.F c.z ha.cut).mp ha.test (i,k) hf) same
    change (if tag c.L.q c.U c.r.cut i = none then c.a.read (c.z i) ≠ c.a.read (c.z k)
      else c.z i ≠ c.z k) at hp
    simp only [← sig_empty c.L.q c.U c.r.cut ha.cut i,show (tree c.L.q c.U).signature c.r.cut i = B from hs] at hp
    split at hp
    next hb => exact hp (((M B).ok.base hb _ _).mp hz)
    next hb =>
      have hB : B.Nonempty := nonempty_iff_ne_empty.mpr hb
      obtain ⟨v,hv⟩ := hB
      have h₁ := (up_iff c.L.q c.U c.r.cut i v).mp (hs.symm ▸ hv)
      have h₂ := (up_iff c.L.q c.U c.r.cut k v).mp (ht.symm ▸ hv)
      have anc := (common_anchor c.L.q c.U c.o c.w (ha.cut h₁.1) h₁.2).trans
        (common_anchor c.L.q c.U c.o c.w (ha.cut h₂.1) h₂.2).symm
      have lim (i : V) : (c.z i).2.length ≤ horizon c.L.q :=
        (Nat.le_add_right _ _).trans (in_horizon c.L.q c.U c.o c.w i).le
      exact hp (((M B).ok.lift hb _ _ (clean_lift _ _ _ _ _) (clean_lift _ _ _ _ _)
        (lim i) (lim k) anc).mp hz)
  by_contra hne
  exact (c.L.forbidden x y hne j hi hj).elim (diff x y hx hy h) (diff y x hy hx h.symm)

theorem local_parent (he : e ∈ edges c.L.q) (hu : e ∉ c.U) :
    c.node e = c.L.q.parent e ∧ c.L.tier e ∈ c.L.levels (c.node e) ∧
    c.Q.signature c.r.cut (c.node e) = c.block e := by
  have hp : c.node e = c.L.q.parent e := if_neg hu
  exact ⟨hp,by rw [hp]; exact c.L.parent _ he,(parent_signature c.L.q c.U c.r.cut he).symm⟩

theorem uniform_block (ha : c.Sound) (he : e ∈ edges c.L.q) (hu : e ∈ c.U) :
    c.block e = ∅ := by
  rw [block,Q,parent_signature c.L.q c.U c.r.cut he,
    show (c.L.q.move c.U).parent e = c.L.q.root from if_pos hu]
  exact signature_root c.L.q c.U c.r.cut ha.cut

theorem in_pool (hx : j ∈ c.L.levels x) (hb : B ∈ zones c.L.q c.U c.r.cut x) :
    label M B x ∈ (pool M).Z B j :=
  mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,hb⟩,rfl⟩

def family (B : Finset V) (j : ℤ) (A : Finset I) (idx : I → V) :
    (pool M).Family B j I where
  indices := A
  tier := fun i => c.L.tier (idx i)
  flat := fun i => decide (idx i ∈ c.U)
  label := fun i => label M B (c.node (idx i))
  size := fun i => c.L.size (idx i)
  wt := fun i => (c.startAt (M B).view (idx i)).target ((c.L.tier (idx i)-j).natAbs)

theorem branch_counts (ha : c.Sound) (A : Finset I) (idx : I → V)
    (inj : Set.InjOn idx ↑A) (edges' : ∀ i ∈ A, idx i ∈ edges c.L.q)
    (blocks : ∀ i ∈ A, c.block (idx i) = B) :
    (family M B j A idx).Counts := by
  let f := family M B j A idx
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    exact mem_biUnion.mpr ⟨idx i,mem_univ _,c.L.child _ (edges' i hi)⟩
  · intro i hi hflat
    have he := edges' i hi
    have hp := local_parent he (of_decide_eq_false hflat)
    apply in_pool M hp.2.1
    exact mem_filter.mpr ⟨mem_univ _,⟨_,hp.2.2.trans (blocks i hi)⟩,by
      rw [show (tree c.L.q c.U).signature c.r.cut (c.node (idx i)) = B from hp.2.2.trans (blocks i hi)]
      exact ⟨Subset.rfl,Nat.le_succ _⟩⟩
  · intro i hi hflat
    apply le_trans _ (c.L.list _ (edges' i hi))
    apply Nat.cast_le.mpr
    have hp := local_parent (edges' i hi) (of_decide_eq_false hflat)
    apply card_le_card_of_injOn idx _ (inj.mono (show ↑(f.locals (f.tier i) (f.label i)) ⊆ (↑A : Set I)
      from fun _ h => (mem_filter.mp h).1))
    intro k hk
    obtain ⟨hk,he,hf,hl⟩ := mem_filter.mp hk
    have hp' := local_parent (edges' k hk) (of_decide_eq_false hf)
    have he' : c.L.tier (idx k) = c.L.tier (idx i) := he
    have hi' := hp'.2.1
    rw [he'] at hi'
    have same := home_label M ha (hp'.2.2.trans (blocks k hk)) (hp.2.2.trans (blocks i hi)) hi' hp.2.1 hl
    exact mem_filter.mpr ⟨edges' k hk,hp'.1.symm.trans (same.trans hp.1),he'⟩
  · intro l _
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn idx _ (inj.mono (show ↑(f.uniforms l) ⊆ (↑A : Set I)
      from fun _ h => (mem_filter.mp h).1))
    intro k hk
    obtain ⟨hk,ht,_⟩ := mem_filter.mp hk
    have ht' : c.L.tier (idx k) = l := ht
    exact mem_filter.mpr ⟨mem_univ _,ht' ▸ c.L.child _ (edges' _ hk)⟩
  · intro i hi x
    have he := edges' i hi
    have hs := c.L.size1 _ he
    rw [pool_μ]
    by_cases hu : idx i ∈ c.U
    · have hb := (blocks i hi).symm.trans (uniform_block ha he hu)
      simp only [family,startAt,Start.target,sourceLaw,if_pos hu,decide_eq_true hu,if_true,
        background,if_pos hb,dyad]
      exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) hs) (by positivity)
    · simp only [family,startAt,Start.target,sourceLaw,if_neg hu,decide_eq_false hu,
        Bool.false_eq_true,if_false,point,dyad,label,node,z]
      split_ifs <;> simp_all only [eq_comm,not_true_eq_false,mul_one,mul_zero,mul_one_div,
        le_refl]

end AKSChecks.Ports.Scene
end
