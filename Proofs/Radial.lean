import CoverBall

/- A direct radial majorant replaces the infinite-tree norm and the
uniformity-on-spheres argument for this return estimate. -/
open Finset
noncomputable section
namespace AKSChecks.Routes
open Paired Paired.Fork Kernels
variable {n d T : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] {o : Fin n}
variable {δ C D : ℝ}

def back (x : State o H T) : State o H T := by
  refine ⟨x.val.tail,?_⟩
  obtain ⟨w,hw⟩ := x
  rw [ball_mem] at hw ⊢
  cases w with
  | nil => exact hw
  | cons y w =>
    exact ⟨⟨Nat.le_of_succ_le hw.1.1,hw.1.2.2⟩,hw.2.2⟩

theorem directions {x y : State o H T} (h : K d x y ≠ 0) :
    y = x ∨ (y = back x ∧ level x = level y + 1) ∨ level y = level x + 1 := by
  have he := reverse_step (incoming h)
  unfold advance at he
  split at he
  · exact Or.inl (Subtype.ext he.symm)
  next hne =>
    split at he
    next hb =>
      refine Or.inr (Or.inl ⟨Subtype.ext he.symm,?_⟩)
      unfold level
      rw [← he,List.length_tail]
      have hl := List.length_pos_iff.mpr hb.1
      omega
    next => exact Or.inr (Or.inr (by unfold level; rw [← he,List.length_cons]))

variable (a : Host H d δ C D)
include a

theorem holding (r : Fin n) : 1/(n:ℝ) ≤ δ := by
  have hlt := H.degree_lt_card_verts r
  rw [a.reg r,Fintype.card_fin] at hlt
  have hd := a.deg
  apply (one_div_le_one_div_of_le (by positivity : (0:ℝ) < d)
    (show (d:ℝ) ≤ n by exact_mod_cast hlt.le)).trans
  exact a.inverse.trans (by nlinarith [a.pos,a.small])

theorem majorant (x : State o H T) :
    let ρ := (1/(d:ℝ))/δ
    ∑ y, K d x y * ρ^(level y) ≤ (3*δ) * ρ^(level x) := by
  let ρ := (1/(d:ℝ))/δ
  have hd := a.deg
  have hδ := a.pos
  have hp : 0 < ρ := by unfold ρ; positivity
  have hρ : ρ ≤ δ := (div_le_iff₀ hδ).mpr (by simpa [sq] using a.inverse)
  let c := δ * ρ^(level x)
  have hc : 0 ≤ c := by unfold c; positivity
  have each (y : State o H T) : K d x y * ρ^(level y) ≤
      (if y=x then c else 0) + (if y=back x then c else 0) + K d x y * c := by
    have hk := nonneg a.npos d x y
    have h1 : 0 ≤ (if y=x then c else 0) := by split <;> simp [hc]
    have h2 : 0 ≤ (if y=back x then c else 0) := by split <;> simp [hc]
    have hz := add_nonneg (add_nonneg h1 h2) (mul_nonneg hk hc)
    by_cases he : K d x y = 0
    · rw [he,zero_mul]; simpa [he] using hz
    rcases directions he with h|⟨h,hl⟩|hl
    · subst y
      apply le_add_of_le_of_nonneg _ (mul_nonneg hk hc)
      apply le_add_of_le_of_nonneg _ h2
      rw [if_pos rfl]
      have hstep := step_le (d := d) a.npos x x
      rw [if_pos rfl] at hstep
      exact mul_le_mul_of_nonneg_right (hstep.trans (holding a o)) (by positivity)
    · apply le_add_of_le_of_nonneg _ (mul_nonneg hk hc)
      apply le_add_of_nonneg_of_le h1
      rw [if_pos h]
      have hxy : x ≠ y := fun hh => by rw [hh] at hl; omega
      have hstep := step_le (d := d) a.npos x y
      rw [if_neg hxy] at hstep
      apply (mul_le_mul_of_nonneg_right hstep (by positivity : 0 ≤ ρ^(level y))).trans
      unfold c
      rw [hl,pow_succ',← mul_assoc,show δ*ρ=1/(d:ℝ) from mul_div_cancel₀ _ hδ.ne']
    · apply le_add_of_nonneg_of_le (add_nonneg h1 h2)
      rw [hl,pow_succ']
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ (by positivity)) hk
  apply (sum_le_sum (s := univ) (fun y _ => each y)).trans
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',if_pos (mem_univ _),
    if_pos (mem_univ _),← sum_mul]
  have hh := mul_le_of_le_one_left hc (row_sum a.npos hd a.reg x)
  change c + c + (∑ y, K d x y) * c ≤ 3*δ*ρ^(level x)
  linarith [show c=δ*ρ^(level x) from rfl]

theorem endpoint (k : ℕ) (x : State o H T) :
    iter (K d) (point (centre o H T)) k x ≤
      (3*δ)^k * ((1/(d:ℝ))/δ)^(level x) := by
  have hδ := a.pos
  induction k generalizing x with
  | zero =>
    simp only [iter,point,pow_zero,one_mul]
    split
    next he => subst x; exact (pow_zero _).symm.le
    next => positivity
  | succ k ih =>
    let ρ := (1/(d:ℝ))/δ
    rw [iter,op]
    calc
      _ ≤ ∑ y, K d x y * ((3*δ)^k * ρ^(level y)) :=
        sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (ih y) (nonneg a.npos d x y))
      _ = (3*δ)^k * ∑ y, K d x y * ρ^(level y) := by
        rw [mul_sum]
        exact sum_congr rfl (fun _ _ => by ring)
      _ ≤ (3*δ)^k * (3*δ*ρ^(level x)) :=
        mul_le_mul_of_nonneg_left (majorant a x) (by positivity)
      _ = _ := by rw [pow_succ (3*δ),← mul_assoc ((3*δ)^k)]

def bad (H : SimpleGraph (Fin n)) (o : Fin n) (T t : ℕ) :=
  (univ : Finset (State o H T)).filter fun x =>
    π x = o ∧ x ≠ centre o H T ∧ level x ≤ t

omit a [DecidableRel H.Adj] in
theorem shell_injection (t h : ℕ) :
    ((bad H o T t).filter fun x => level x = h).card ≤ (reduced H o h).card := by
  classical
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro x hx
  obtain ⟨hb,he⟩ := mem_filter.mp hx
  obtain ⟨_,hπ,hne,_⟩ := mem_filter.mp hb
  obtain ⟨⟨_,ht⟩,hs⟩ := (ball_mem _ _).mp x.property
  exact mem_filter.mpr ⟨(mem_runs H o).mpr ⟨⟨he,ht⟩,hπ⟩,hs,
    fun h => hne (Subtype.ext h)⟩

omit a in
theorem mass_formula (o : Fin n) {t : ℕ} (ht : t ≤ T) :
    iter (prob H d) (point o) t o - iter (K d) (point (centre o H T)) t (centre o H T) =
    ∑ x ∈ bad H o T t, iter (K d) (point (centre o H T)) t x := by
  let c := centre o H T
  let f := iter (K d) (point c) t
  have he : iter (prob H d) (point o) t o = push π f o :=
    congrFun (project π (K d) (prob H d) c t (project_law d ht) t le_rfl).symm o
  have hmem : c ∈ univ.filter (fun x : State o H T => π x = o) :=
    mem_filter.mpr ⟨mem_univ c,rfl⟩
  rw [he,push,← sum_filter,← add_sum_erase _ _ hmem]
  change f c + _ - f c = _
  rw [add_sub_cancel_left]
  symm
  apply sum_subset
  · intro x hx
    obtain ⟨hu,hπ,hne,_⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hu,hπ⟩⟩
  · intro x hx hn
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    obtain ⟨hu,hπ⟩ := mem_filter.mp hx
    by_contra h
    exact hn (mem_filter.mpr ⟨hu,hπ,hne,reachable d t x h⟩)

theorem shell_cost (o : Fin n) (T t h : ℕ) (hh : h ≤ t) :
    (∑ x ∈ (bad H o T t).filter fun x => level x = h, iter (K d) (point (centre o H T)) t x) ≤
      (3:ℝ)^t * ((t:ℝ)+1)^2 * C^t * 3 * rate (1/n) δ t := by
  have hδ := a.pos
  have hd := a.deg
  have hc := a.large
  have hm := (constant_bounds a.npos).1
  let m := (3*δ)^t * ((1/(d:ℝ))/δ)^h
  calc
    _ ≤ ∑ _x ∈ (bad H o T t).filter (fun x => level x = h), m := by
      apply sum_le_sum
      intro x hx
      have he := endpoint a t x
      rw [(mem_filter.mp hx).2] at he
      exact he
    _ ≤ ((reduced H o h).card:ℝ) * m := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (shell_injection t h)) (by unfold m; positivity)
    _ = ((reduced H o h).card * (1/(d:ℝ))^h) * ((3:ℝ)^t * δ^(t-h)) := by
      have he : δ^t = δ^(t-h)*δ^h := by rw [← pow_add,Nat.sub_add_cancel hh]
      unfold m
      rw [mul_pow,he,div_pow]
      field_simp
      ring
    _ ≤ (((h:ℝ)+1)^2 * (C^h * (3 * rate (1/n) δ h))) * ((3:ℝ)^t * δ^(t-h)) :=
      mul_le_mul_of_nonneg_right (shell a o h) (by positivity)
    _ = (3:ℝ)^t * ((h:ℝ)+1)^2 * C^h * 3 * (δ^(t-h) * rate (1/n) δ h) := by ring
    _ ≤ _ := by
      have hr := rate_shift hm hδ a.small (t-h) h
      rw [Nat.sub_add_cancel hh] at hr
      have hn := rate_nonneg hm δ h
      have hl : (h:ℝ) ≤ t := by exact_mod_cast hh
      apply mul_le_mul _ hr (by positivity) (by positivity)
      gcongr
      exact hc


theorem distinct_return (o : Fin n) {t T : ℕ} (ht : 0 < t) (hr : t ≤ T) :
    iter (prob H d) (point o) t o - iter (K d) (point (centre o H T)) t (centre o H T) ≤
      (72*C)^t * (1/(n:ℝ) + Real.sqrt (1/(n:ℝ) * δ^t)) := by
  have hm := (constant_bounds a.npos).1
  have hn := rate_nonneg hm δ t
  have hc := a.large
  have hcov : ∀ x ∈ bad H o T t, level x ∈ range (t+1) := fun x hx =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2.2.2)
  rw [mass_formula o hr,← sum_fiberwise_of_maps_to hcov]
  apply (sum_le_sum (fun h hh => shell_cost a o T t h
    (Nat.le_of_lt_succ (mem_range.mp hh)))).trans
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_succ]
  have hx : (t:ℝ)+1 ≤ 2^t := by exact_mod_cast (Nat.lt_two_pow_self (n := t))
  have hy : (3:ℝ) ≤ 3^t := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (show 1 ≤ t by omega)
  calc
    _ = (3:ℝ)^t * ((t:ℝ)+1)^3 * C^t * 3 * rate (1/n) δ t := by ring
    _ ≤ (3:ℝ)^t * (2^t)^3 * C^t * 3^t * rate (1/n) δ t := by gcongr
    _ = (72*C)^t * rate (1/n) δ t := by
      rw [← pow_mul,Nat.mul_comm t,pow_mul,← mul_pow,← mul_pow,← mul_pow]
      ring

/-- In this instance of the fork lemma the distinct-return bound and
the projection law are both conclusions of the finite-ball construction. -/
theorem fork_bound (o : Fin n) (i j k : ℕ) (hk : 0 < k) (hr : i+j ≤ T)
    {u stem left right : ℝ} (hu : 1/(n:ℝ) ≤ u)
    (hs : 0 < stem) (hs1 : stem ≤ 1)
    (hl : δ^i ≤ left) (hb : δ^j ≤ right)
    (hl' : Real.sqrt u ≤ stem*left) (hb' : Real.sqrt u ≤ stem*right) :
    fork π (iter (K d) (point (centre o H T)) i) (iter (K d) (point (centre o H T)) j) ≤
      (2*(72*C))^(k+(i+j)) * (stem*left*right) := by
  exact Fork.bound π (K d) (prob H d) (symmetric _) (symmetry_prob _) (centre o H T) i j
    (project_law d hr) a.pos a.small (constant_bounds a.npos).1 hu hs hs1 hl hb hl' hb'
    (by linarith [a.large]) k hk (fun ht => distinct_return a o ht hr)

end AKSChecks.Routes
end
