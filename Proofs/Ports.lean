import PortWord
import Seeds

/- Number the d neighbours at each lift. Swapping two indices at the
new vertex makes the reverse move use the incoming colour. -/
open Finset
noncomputable section
namespace AKSChecks.Ports
open Kernels
variable {n d : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

structure Frame (G : SimpleGraph (Fin n)) (d : ℕ) [DecidableRel G.Adj] where
  atV : Fin n
  port : Fin d ≃ ↥(G.neighborFinset atV)

variable (reg : G.IsRegularOfDegree d)

def numbers (x : Fin n) (h : G.IsRegularOfDegree d) : Fin d ≃ ↥(G.neighborFinset x) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,G.card_neighborFinset_eq_degree,h])).symm

def base (reg : G.IsRegularOfDegree d) (x : Fin n) : Frame G d := ⟨x,numbers x reg⟩

def follow (reg : G.IsRegularOfDegree d) (u : Frame G d) (c : Fin d) : Frame G d :=
  let y := (u.port c).val
  let e := numbers y reg
  let a : ↥(G.neighborFinset y) :=
    ⟨u.atV,(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (u.port c).property).symm⟩
  ⟨y,(Equiv.swap c (e.symm a)).trans e⟩

theorem back_port (u : Frame G d) (c : Fin d) :
    ((follow reg u c).port c).val = u.atV := by
  simp [follow]

abbrev Lift (n d : ℕ) := Fin n × List (Fin d)
abbrev Seed (n d : ℕ) := Fin n × Option (Fin d)

def chart (reg : G.IsRegularOfDegree d) (o : Fin n) : List (Fin d) → Frame G d
  | [] => base reg o
  | c::w => follow reg (chart reg o w) c

def proj (reg : G.IsRegularOfDegree d) (z : Lift n d) := (chart reg z.1 z.2).atV
def jump (z : Lift n d) (c : Option (Fin d)) : Lift n d := (z.1,move c z.2)
def start (d : ℕ) (x : Fin n) : Lift n d := (x,[])

theorem hop_proj (z : Lift n d) (c : Fin d) :
    proj reg (jump z (some c)) = ((chart reg z.1 z.2).port c).val := by
  rcases z with ⟨o,w⟩
  change (chart reg o (hop c w)).atV = ((chart reg o w).port c).val
  unfold hop
  split
  next h =>
    have he := decons h
    conv_rhs => rw [he,chart,back_port]
  rfl

theorem unique_colour (z : Lift n d) : Function.Injective (fun c => proj reg (jump z c)) := by
  have ne (c : Fin d) : proj reg z ≠ proj reg (jump z (some c)) := by
    rw [hop_proj]
    exact ((G.mem_neighborFinset _ _).mp ((chart reg z.1 z.2).port c).property).ne
  rintro (_|i) (_|j) h
  · rfl
  · exact (ne j h).elim
  · exact (ne i h.symm).elim
  · simp only [hop_proj] at h
    exact congrArg some ((chart reg z.1 z.2).port.injective (Subtype.ext h))

def code (reg : G.IsRegularOfDegree d) (z : Lift n d) (x : Fin n) : Option (Fin d) :=
  if h : x ∈ G.neighborFinset (proj reg z) then
    some ((chart reg z.1 z.2).port.symm ⟨x,h⟩) else none

theorem decode (z : Lift n d) (c : Option (Fin d)) :
    code reg z (proj reg (jump z c)) = c := by
  cases c with
  | none =>
    change code reg z (proj reg z) = none
    simp [code]
  | some c =>
    rw [hop_proj,code,dif_pos (show ((chart reg z.1 z.2).port c).val ∈ G.neighborFinset (proj reg z) from ((chart reg z.1 z.2).port c).property)]
    simp

def coin (n : ℕ) : Option (Fin d) → ℝ
  | none => 1/(n:ℝ)
  | some _ => (1-1/(n:ℝ))/d

def weight (b : Seed n d) := (1/(n:ℝ)) * coin n b.2

theorem positive (hn : 0 < n) (b : Seed n d) : 0 ≤ weight b := by
  have he := sub_nonneg.mpr (constant_bounds hn).2
  rcases b with ⟨x,(_|c)⟩ <;> simp only [weight,coin] <;> positivity

theorem coin_sum (n : ℕ) (hd : 0 < d) : ∑ c : Option (Fin d), coin n c = 1 := by
  rw [Fintype.sum_option]
  simp only [coin,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)]
  ring

theorem mass (hn : 0 < n) (hd : 0 < d) : ∑ b : Seed n d, weight b = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [weight,← mul_sum,coin_sum n hd,mul_one,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

theorem reset_mass (hd : 0 < d) (x : Fin n) :
    ∑ b : Seed n d, (if b.1 = x then weight b else 0) = 1/(n:ℝ) := by
  rw [Fintype.sum_prod_type]
  simp only [weight,← ite_sum_zero]
  simp [← mul_sum,coin_sum n hd]

theorem port_mass (z : Lift n d) (x : Fin n) :
    ∑ c, (if proj reg (jump z c) = x then coin n c else 0) = prob G d (proj reg z) x := by
  rw [Fintype.sum_option]
  simp only [coin,hop_proj]
  change (if proj reg z = x then 1/(n:ℝ) else 0) +
    (∑ c : Fin d, if ((chart reg z.1 z.2).port c).val = x then (1-1/(n:ℝ))/d else 0) = _
  have eq := Equiv.sum_comp (chart reg z.1 z.2).port (fun y =>
    if y.val = x then (1-1/(n:ℝ))/d else 0)
  rw [eq,prob,SimpleGraph.adjMatrix_apply]
  unfold proj
  by_cases ha : G.Adj (chart reg z.1 z.2).atV x
  · let y : ↥(G.neighborFinset (chart reg z.1 z.2).atV) := ⟨x,(G.mem_neighborFinset _ _).mpr ha⟩
    rw [sum_eq_single_of_mem y (mem_univ y)]
    · simp [y,ha,ha.ne,div_eq_mul_inv]
    · intro u _ hu
      exact if_neg (fun he => hu (Subtype.ext he))
  · rw [sum_eq_zero]
    · split <;> simp_all
    · intro u _
      apply if_neg
      intro he
      subst x
      exact ha ((G.mem_neighborFinset _ _).mp u.property)

theorem step_mass (hn : 0 < n) (z : Lift n d) (x : Fin n) :
    ∑ b : Seed n d, (if proj reg (jump z b.2) = x then weight b else 0) =
      prob G d (proj reg z) x := by
  rw [Fintype.sum_prod_type]
  simp only [weight,← mul_ite_zero,← mul_sum,port_mass reg,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_assoc,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),one_mul]

  field_simp

end AKSChecks.Ports
end
