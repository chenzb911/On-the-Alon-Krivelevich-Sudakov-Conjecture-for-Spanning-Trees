import Monomials

/- A concrete correspondence between the vertices of a rooted tree and
the ordered descriptions in the message recursion. No polynomial or
probability estimate is assumed in this correspondence. -/
open Finset
noncomputable section
namespace AKSChecks.Messages
open Data Data.TreeTypes Eliminate
variable {V E X T : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq V]
variable {d : Data X T} {t : d.TreeTypes} {l : Layout V E} {q : Eliminate.Tree V}

theorem list_product (a : List (Child T)) (f : ℕ → Child T → ℂ) (p : ℕ) :
    evalList f p a = ∏ i : Fin a.length, f (p+i) (a.get i) := by
  induction a generalizing p with
  | nil => simp [evalList]
  | cons x xs ih =>
    change _ = ∏ i : Fin (xs.length + 1), f (p+i) ((x::xs).get i)
    rw [evalList,ih,Fin.prod_univ_succ]
    simp [Nat.add_assoc, Nat.add_comm 1]

abbrev Slots (t : d.TreeTypes) (u : T) :=
  Σ i : Fin (t.width u + 1), Fin (t.children u i).length

structure Realizes (q : Eliminate.Tree V) (l : Layout V E) (t : d.TreeTypes) where
  kind : V → T
  inc : V → ℤ
  ht : V → ℕ
  pos : V → ℕ
  vertex : E → V
  eligible : ∀ u, kind u ∈ d.types (inc u) (ht u)
  sites : ∀ u, l.sites u = doubled (t.lo (kind u)) (t.width (kind u)) (t.mark (kind u))
  nonroot : ∀ a, vertex a ≠ q.root
  inj : Function.Injective vertex
  onto : ∀ u, u ≠ q.root → ∃ a, vertex a = u
  par : ∀ a, q.parent (vertex a) = l.parent a
  layer : ∀ a, inc (vertex a) = l.layer a
  height : ∀ a, ht (vertex a) = l.height a
  position : ∀ a, pos (vertex a) = l.pos a
  slot : ∀ u, Slots t (kind u) ≃ ↥(q.kids u)
  indexed : ∀ u (s : Slots t (kind u)), let v := (slot u s).val
    inc v = t.lo (kind u) + s.1.val ∧ pos v = s.2.val ∧
    (t.children (kind u) s.1).get s.2 = ⟨ht v,kind v⟩

namespace Realizes
variable (a : Realizes q l t)

def send (v : Val X) (u : V) (y x : X) : ℂ :=
  if u = q.root then 1 else
    xfun v (a.inc u) (a.ht u) (a.pos u) y * d.W y x /
      (((a.pos u:ℝ)+1:ℝ):ℂ) / (tau d.δ (d.u (a.inc u)) (a.ht u):ℂ)

def message (v : Val X) (u : V) (y : X) :=
  ∑ x, t.gen v (a.ht u) (a.kind u) x * a.send v u y x

def system (x₀ : X) (v : Val X) : Tree.Weights V X where
  z := x₀
  site := fun u => t.base v (a.kind u)
  edge := a.send v
  msg := a.message v

omit [Fintype E] in
theorem sent_formula (v : Val X) (u : V) (hn : u ≠ q.root) (y : X) :
    a.message v u y =
      xfun v (a.inc u) (a.ht u) (a.pos u) y *
        (act d.W (t.gen v (a.ht u) (a.kind u)) y /
          (tau d.δ (d.u (a.inc u)) (a.ht u):ℂ)) / (((a.pos u:ℝ)+1:ℝ):ℂ) := by
  simp only [message,send,if_neg hn,act,div_eq_mul_inv,mul_sum,sum_mul]
  apply sum_congr rfl
  intro x _
  ring

omit [Fintype E] in
theorem gen_rec (v : Val X) (u : V) (x : X) :
    t.gen v (a.ht u) (a.kind u) x =
      t.base v (a.kind u) x * ∏ k ∈ q.kids u, a.message v k x := by
  rw [gen]
  congr 1
  simp_rw [list_product,Nat.zero_add]
  rw [← Fintype.prod_sigma']
  conv_rhs => rw [← prod_attach]
  apply Fintype.prod_equiv (a.slot u)
  intro s
  obtain ⟨hi,hp,hy⟩ := a.indexed u s
  have hb := (t.below _ _ _ (a.eligible u) s.1 (by omega)).2 _
    (List.get_mem _ s.2)
  rw [hy] at hb
  have hnr := (mem_filter.mp (a.slot u s).property).2.1
  rw [hy,dif_pos hb.1,a.sent_formula v _ hnr x,hi,hp]

omit [Fintype E] in
theorem recurs (v : Val X) (x₀ : X) : q.recurrence (a.system x₀ v) := by
  intro u y
  change a.message v u y = _
  rw [message]
  apply sum_congr rfl
  intro x _
  rw [a.gen_rec v u x]
  simp only [system]
  ring

variable [DecidableEq X]
omit [Fintype E] in
theorem eliminates (v : Val X) (x₀ : X) :
    ∑ f : V → X, ∏ u, t.base v (a.kind u) (f u) *
        a.send v u (q.atParent x₀ f u) (f u) =
      ∑ x, t.gen v (a.ht q.root) (a.kind q.root) x := by
  have h := q.tree_sum _ (a.recurs v x₀)
  refine h.trans ?_
  change a.message v q.root x₀ = _
  simp [message,send]

omit [DecidableEq X] [Fintype X] in
theorem edge_prod (g : V → ℂ) (hg : g q.root = 1) :
    ∏ u, g u = ∏ e, g (a.vertex e) := by
  rw [← mul_prod_erase _ _ (mem_univ q.root),hg,one_mul]
  symm
  apply prod_bij (fun e _ => a.vertex e)
  · exact fun e _ => mem_erase.mpr ⟨a.nonroot e,mem_univ _⟩
  · exact fun _ _ _ _ h => a.inj h
  · intro u hu
    obtain ⟨e,he⟩ := a.onto u (mem_erase.mp hu).1
    exact ⟨e,mem_univ e,he⟩
  · exact fun _ _ => rfl

def raw (f : V → X) := ∏ i, d.W (f (l.parent i)) (f (a.vertex i))
def mass := ∑ u, (t.width (a.kind u) + 1)
def positions (l : Layout V E) [Fintype E] := ∏ i, ((l.pos i:ℝ)+1)
def gains (d : Data X T) (l : Layout V E) [Fintype E] :=
  ∏ i, tau d.δ (d.u (l.layer i)) (l.height i)

omit [DecidableEq X] [Fintype X] in
theorem products (v : Val X) (f : V → X) (x₀ : X) :
    ∏ u, t.base v (a.kind u) (f u) * a.send v u (q.atParent x₀ f u) (f u) =
    (a.raw f * ((∏ u, ∏ i ∈ l.sites u, zfun v i (f u)) *
      ∏ e, xfun v (l.layer e) (l.height e) (l.pos e) (f (l.parent e)))) /
    (((1024:ℝ)^a.mass * positions l * gains d l : ℝ) : ℂ) := by
  rw [prod_mul_distrib,a.edge_prod (fun u => a.send v u (q.atParent x₀ f u) (f u))
    (by simp [send])]
  have hs (u : V) : t.base v (a.kind u) (f u) =
      (∏ i ∈ l.sites u, zfun v i (f u)) / ((1024:ℂ)^(t.width (a.kind u)+1)) := by
    rw [a.sites]; rfl
  have he (e : E) : a.send v (a.vertex e) (q.atParent x₀ f (a.vertex e)) (f (a.vertex e)) =
      xfun v (l.layer e) (l.height e) (l.pos e) (f (l.parent e)) *
        d.W (f (l.parent e)) (f (a.vertex e)) / (((l.pos e:ℝ)+1:ℝ):ℂ) /
          (tau d.δ (d.u (l.layer e)) (l.height e) : ℂ) := by
    simp only [send,if_neg (a.nonroot e),Eliminate.Tree.atParent,a.par,a.layer,a.height,a.position]
  simp only [hs,he,raw,mass,positions,gains,prod_div_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_prod,Complex.ofReal_ofNat]
  ring

omit [DecidableEq X] [Fintype X] [Fintype E] in
include a in
theorem supported {Z J : Finset ℤ} {H : ℕ} (h : t.Covers Z J H) :
    (∀ u, l.sites u ⊆ Z) ∧ (∀ e, l.layer e ∈ J ∧ l.height e < H ∧ l.pos e < t.P) := by
  constructor
  · intro u
    rw [a.sites]
    exact h.root _ _ _ (a.eligible u)
  intro e
  have hc : a.vertex e ∈ q.kids (l.parent e) :=
    mem_filter.mpr ⟨mem_univ _,a.nonroot e,a.par e⟩
  obtain ⟨s,hs⟩ := (a.slot (l.parent e)).surjective ⟨a.vertex e,hc⟩
  have hb := (a.indexed (l.parent e) s)
  simp only [hs,a.position] at hb
  have hp := (t.below _ _ _ (a.eligible (l.parent e)) s.1 (by omega)).1
  have hl := h.levels _ _ ⟨_,a.eligible (a.vertex e)⟩
  rw [a.layer,a.height] at hl
  exact ⟨hl.1,hl.2,hb.2.1.symm ▸ lt_of_lt_of_le s.2.isLt hp⟩

omit [DecidableEq X] [Fintype X] [Fintype V] [DecidableEq V] in
theorem gain_pos (hd : 0 < d.δ) : 0 < gains d l := by
  unfold gains
  apply prod_pos
  intro e _
  exact div_pos hd (Real.sqrt_pos.mpr (div_pos (w_pos hd _ _) (w_pos hd _ _)))

omit [DecidableEq X] [Fintype X] [DecidableEq V] [Fintype V] in
theorem position_pos (l : Layout V E) : 0 < positions l :=
  prod_pos fun _ _ => by positivity

theorem identity (hd : 0 < d.δ) {Z J : Finset ℤ} {H : ℕ} (h : t.Covers Z J H)
    (x₀ : X) (v : Val X) :
    (∑ f : V → X, a.raw f * ∏ i ∈ box Z J H t.P, v i ^ l.exponent i f) =
      (((1024:ℝ)^a.mass * positions l * gains d l : ℝ) : ℂ) *
        ∑ x, t.gen v (a.ht q.root) (a.kind q.root) x := by
  have hp := position_pos l
  have hg := gain_pos (l := l) hd
  have hn : (((1024:ℝ)^a.mass * positions l * gains d l : ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity : 0 < (1024:ℝ)^a.mass * positions l * gains d l).ne'
  rw [← a.eliminates v x₀,mul_sum]
  apply sum_congr rfl
  intro f _
  rw [a.products v f x₀,l.factorization Z J H t.P (a.supported h).1 (a.supported h).2,
    mul_div_cancel₀ _ hn]

/-- Section 4 for a finite rooted realization. Only combinatorial,
profile, and matrix data are inputs. -/
theorem tau_estimate {Z J : Finset ℤ} {H : ℕ} (h : t.Covers Z J H)
    (S : Finset ℤ) (count : ℤ → ℝ) (m : ℕ)
    (hn : 0 < d.n) (hm : ∀ i ∈ S, 0 ≤ count i)
    (hsize : ∑ i ∈ S, count i ≤ 2*(m:ℝ))
    (hu : ∀ j, d.u j = Profile.smooth S count j / d.n)
    (hd : 0 < d.δ) (h1 : d.δ ≤ 1)
    (row : ∀ x, ∑ y, ‖d.W x y‖ ≤ 2)
    (spec : ∀ f, ∑ x, ‖act d.W f x‖ ^ 2 ≤ d.δ ^ 2 * ∑ x, ‖f x‖ ^ 2)
    (D : ℝ) (pos : positions l ≤ D) (size : a.mass ≤ 2*m) :
    ‖l.legalSum univ a.raw‖ ≤ d.n * ((1024:ℝ)^2 * Real.exp 48)^m * D * gains d l := by
  have hc : 0 < Fintype.card X := by
    unfold Data.n at hn
    exact_mod_cast hn
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp hc
  exact l.second_estimate t univ a.raw Z J H (a.supported h).1 h S count m a.mass hn hm
    hsize hu hd h1 row spec _ _ _ (a.eligible q.root) D (positions l) (gains d l)
    (position_pos l) (gain_pos hd) pos size (a.identity hd h x₀)

end Realizes
end AKSChecks.Messages
end
