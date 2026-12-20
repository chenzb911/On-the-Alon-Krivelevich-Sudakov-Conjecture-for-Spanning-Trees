import DrawDegrees

/- Coordinate replacement under the original product law. Symbols 1 and 2
are the two orientations. All remaining symbols mean deletion. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Arcs.Tilt
open Draw Paired.Seeds
variable {n : ℕ}

abbrev Edge (n : ℕ) := Sym2 (Fin n)
abbrev Family (n : ℕ) := Finset (Finset (Edge n))

def avg (p : ℝ) (f : Ω n → ℝ) := ∑ w, wt (dist p) w * f w

def bit (e : Edge n) (b : Fin 5) (w : Ω n) : ℝ := if w e = b then 1 else 0

def delta (e : Edge n) (b : Fin 5) (f : Ω n → ℝ) (w : Ω n) :=
  f (Function.update w e b) - f w

structure Rate (p : ℝ) : Prop where
  lo : 0 ≤ p
  hi : 4*p ≤ 1

variable {p : ℝ}

theorem avg_mono (r : Rate p) {f g : Ω n → ℝ} (h : ∀ w, f w ≤ g w) :
    avg p f ≤ avg p g :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w)
    (prod_nonneg fun i _ => pos_dist r.lo r.hi i (w i))

theorem avg_nn (r : Rate p) {f : Ω n → ℝ} (h : ∀ w, 0 ≤ f w) : 0 ≤ avg p f :=
  sum_nonneg fun w _ => mul_nonneg (prod_nonneg fun i _ => pos_dist r.lo r.hi i (w i)) (h w)

theorem avg_scale (p c : ℝ) (f : Ω n → ℝ) :
    avg p (fun w => c * f w) = c * avg p f := by
  simp only [avg,mul_sum,mul_left_comm c]

theorem avg_sub (p : ℝ) (f g : Ω n → ℝ) :
    avg p (fun w => f w - g w) = avg p f - avg p g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_add (p : ℝ) (f g : Ω n → ℝ) :
    avg p (fun w => f w + g w) = avg p f + avg p g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sum {ι : Type*} (p : ℝ) (s : Finset ι) (f : ι → Ω n → ℝ) :
    avg p (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, avg p (f i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem pin (p : ℝ) (e : Edge n) {b : Fin 5} (hb : b ≠ 0) (f : Ω n → ℝ) :
    avg p (fun w => bit e b w * f w) =
      p * avg p (fun w => f (Function.update w e b)) := by
  have he : avg p (bit e b) = p := by
    simpa [avg,bit,Draw.dist,hb] using mixed p {e} (fun _ x => if x = b then 1 else 0)
  let g := fun w => f (Function.update w e b)
  have hi := independent (dist p) (total_dist p) {e} (univ.erase e) (by simp)
    (bit e b) g (by
      intro u v h
      simp only [bit,h e (mem_singleton_self _)]) (by
        intro u v h
        dsimp only [g]
        apply congrArg f
        funext i
        by_cases hi : i = e
        · subst i; rw [Function.update_self,Function.update_self]
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact h i (mem_erase.mpr ⟨hi,mem_univ _⟩))
  change _ = p * avg p g
  rw [show p * avg p g = avg p (bit e b) * avg p g by rw [he]]
  refine Eq.trans ?_ hi
  apply sum_congr rfl
  intro w _
  ·
    rw [← mul_assoc]
    by_cases hw : w e = b
    · simp [g,← hw]
    · simp [bit,hw]

theorem centered (p : ℝ) (e : Edge n) {b : Fin 5} (hb : b ≠ 0) (f : Ω n → ℝ) :
    avg p (fun w => (bit e b w - p) * f w) = p * avg p (delta e b f) := by
  unfold delta
  simp only [sub_mul,avg_sub,pin p e hb,avg_scale,delta,mul_sub]

theorem twice (p : ℝ) {e g : Edge n} (h : e ≠ g) {a b : Fin 5} (ha : a ≠ 0)
    (hb : b ≠ 0) (f : Ω n → ℝ) :
    avg p (fun w => (bit e a w - p) * ((bit g b w - p) * f w)) =
      p * (p * avg p (delta g b (delta e a f))) := by
  rw [centered p e ha,← centered p g hb]
  unfold delta
  simp only [delta,bit,Function.update_of_ne h.symm,mul_sub]

end AKSChecks.Arcs.Tilt
end
