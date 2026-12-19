import Kernels

/- A word lists departure vertices. The final vertex r is implicit.
The word is read from the current lift back to the chosen centre. -/
open Finset
noncomputable section
namespace AKSChecks.Routes
variable {Y : Type*} (G : SimpleGraph Y) (r : Y)

def tip : List Y → Y
  | [] => r
  | y::_ => y

def trace : List Y → Prop
  | [] => True
  | y::w => G.Adj y (tip r w) ∧ trace w

def straight : List Y → Prop
  | [] => True
  | x::w => (w = [] ∨ x ≠ tip r w.tail) ∧ straight w

theorem tip_join (a b : List Y) : tip r (a++b) = tip (tip r b) a := by
  cases a <;> rfl

theorem trace_join (a b : List Y) :
    trace G r (a++b) ↔ trace G (tip r b) a ∧ trace G r b := by
  induction a with
  | nil => simp [trace]
  | cons x a ih => simp only [List.cons_append,trace,tip_join,ih,and_assoc]

theorem split_hit (w : List Y) (x : Y) (hx : x ∈ w ++ [r]) :
    ∃ a b, w = a ++ b ∧ tip r b = x ∧ x ∉ a := by
  induction w with
  | nil =>
    simp at hx
    exact ⟨[],[],rfl,hx.symm,by simp⟩
  | cons y w ih =>
    by_cases hy : x = y
    · exact ⟨[],y::w,rfl,hy.symm,by simp⟩
    obtain ⟨a,b,h,he,hn⟩ := ih ((List.mem_cons.mp hx).resolve_left hy)
    exact ⟨y::a,b,by simp [h],he,by simp [hy,hn]⟩

/-- Delete a simple cycle from a reduced word containing a repeated vertex.
The remainder is allowed to backtrack. The deletion position is |a|. -/
theorem delete_cycle (w : List Y) (hp : trace G r w) (hs : straight r w)
    (hn : ¬(w ++ [r]).Nodup) :
    ∃ a b c, w = a ++ c ++ b ∧ trace G r (a ++ b) ∧
      tip r (a ++ b) = tip r w ∧ c.Nodup ∧ 3 ≤ c.length ∧
      trace G (tip r b) c ∧ tip (tip r b) c = tip r b := by
  induction w with
  | nil => simp at hn
  | cons x w ih =>
    obtain ⟨had,hp'⟩ := hp
    obtain ⟨hb,hs'⟩ := hs
    by_cases h : (w ++ [r]).Nodup
    · have hx : x ∈ w ++ [r] := by by_contra hbad; exact hn (List.nodup_cons.mpr ⟨hbad,h⟩)
      obtain ⟨a,b,he,ht,hx'⟩ := split_hit r w x hx
      subst w
      have ha := ((List.nodup_append.mp h).1)
      have hlen : 3 ≤ (x::a).length := by
        cases a with
        | nil =>
          simp only [List.nil_append,ht] at had
          exact (had.ne rfl).elim
        | cons z a =>
          cases a with
          | nil =>
            simp only [List.cons_append,List.nil_append,List.cons_ne_nil,false_or,
              List.tail_cons,ht] at hb
            exact (hb rfl).elim
          | cons => simp
      refine ⟨[],b,x::a,by simp,(trace_join G r a b).mp hp' |>.2,ht,
        List.nodup_cons.mpr ⟨hx',?_⟩,hlen,?_,ht.symm⟩
      · exact (List.nodup_append.mp ha).1
      · rw [trace,← tip_join]
        exact ⟨had,((trace_join G r a b).mp hp').1⟩
    obtain ⟨a,b,c,he,ht,hi,hc,hl,hp'',hlast⟩ := ih hp' hs' h
    exact ⟨x::a,b,c,by rw [he]; rfl,⟨hi.symm ▸ had,ht⟩,rfl,hc,hl,hp'',hlast⟩

variable [DecidableEq Y] [Fintype Y]

def words : ℕ → Finset (List Y)
  | 0 => {[]}
  | k+1 => (univ ×ˢ words k).image fun z => z.1 :: z.2

theorem words_mem (w : List Y) (k : ℕ) : w ∈ words k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [words]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons x w => simp [words,ih]

def paths (h : ℕ) : Finset (List Y) := by
  classical
  exact (words h).filter (trace G r)

def runs (h : ℕ) (x : Y) := (paths G r h).filter fun w => tip r w = x
def cycles (h : ℕ) := (runs G r h r).filter fun w => w.Nodup ∧ 3 ≤ h
def reduced (h : ℕ) : Finset (List Y) := by
  classical
  exact (runs G r h r).filter fun w => straight r w ∧ w ≠ []

theorem mem_paths {w : List Y} {k : ℕ} : w ∈ paths G r k ↔ w.length = k ∧ trace G r w := by
  classical
  simp only [paths,mem_filter,words_mem]

theorem mem_runs {w : List Y} {k : ℕ} {x : Y} :
    w ∈ runs G r k x ↔ (w.length = k ∧ trace G r w) ∧ tip r w = x := by
  simp only [runs,mem_filter,mem_paths]

theorem length_bounds {w : List Y} {k : ℕ} (hw : w ∈ cycles G r k) :
    3 ≤ k ∧ k ≤ Fintype.card Y := by
  obtain ⟨h,hnd,hk⟩ := mem_filter.mp hw
  rw [← (mem_runs G r |>.mp h).1.1] at *
  exact ⟨hk,hnd.length_le_card⟩

def insertions (s j : ℕ) (w : List Y) : Finset (List Y) :=
  (cycles G (tip r (w.drop j)) s).image (fun c => w.take j ++ c ++ w.drop j)

def layer (h s : ℕ) :=
  (range (h+1)).biUnion fun j =>
    (runs G r (h-s) r).biUnion (insertions G r s j)

theorem covered (h : ℕ) :
    reduced G r h ⊆ (range (h+1)).biUnion (layer G r h) := by
  classical
  intro w hw
  obtain ⟨h₁,hs,hn⟩ := mem_filter.mp hw
  obtain ⟨⟨hl,hp⟩,he⟩ := (mem_runs G r).mp h₁
  have hrep : ¬(w ++ [r]).Nodup := by
    cases w with
    | nil => contradiction
    | cons x w =>
      change x = r at he
      subst x
      simp
  obtain ⟨a,b,c,hc,ha,ht,hnd,hsz,htr,hc'⟩ := delete_cycle G r w hp hs hrep
  have hlen : a.length + c.length + b.length = h := by simpa [hc,Nat.add_assoc] using hl
  refine mem_biUnion.mpr ⟨c.length,mem_range.mpr (by omega),mem_biUnion.mpr
    ⟨a.length,mem_range.mpr (by omega),mem_biUnion.mpr ⟨a++b,(mem_runs G r).mpr
      ⟨⟨by rw [List.length_append]; omega,ha⟩,ht.trans he⟩,?_⟩⟩⟩
  unfold insertions
  rw [List.drop_left]
  refine mem_image.mpr ⟨c,mem_filter.mpr ⟨(mem_runs G _).mpr
    ⟨⟨rfl,htr⟩,hc'⟩,hnd,hsz⟩,?_⟩
  rw [List.take_left,hc]

theorem shell_count (h : ℕ) (N : ℕ → ℝ) 
    (hc : ∀ y s, (cycles G y s).card ≤ N s) :
    ((reduced G r h).card:ℝ) ≤ ∑ s ∈ range (h+1),
      ((h:ℝ)+1) * ((runs G r (h-s) r).card:ℝ) * N s := by
  apply (Nat.cast_le.mpr (card_le_card (covered G r h))).trans
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro s _
  unfold layer
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _j ∈ range (h+1), ((runs G r (h-s) r).card:ℝ) * N s := by
      apply sum_le_sum
      intro i _
      apply (Nat.cast_le.mpr card_biUnion_le).trans
      rw [Nat.cast_sum]
      apply (sum_le_card_nsmul _ _ _ (fun w _ => ?_)).trans
      · rw [nsmul_eq_mul]
      · exact (Nat.cast_le.mpr card_image_le).trans (hc _ _)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,mul_assoc]

variable [DecidableRel G.Adj]

theorem runs_succ (h : ℕ) (x : Y) :
    ((runs G r (h+1) x).card:ℝ) =
      ∑ y, G.adjMatrix ℝ x y * (runs G r h y).card := by
  let F := (paths G r h).filter (fun w => G.Adj x (tip r w))
  have e : runs G r (h+1) x = F.image (List.cons x) := by
    ext w
    cases w with
    | nil => simp [mem_runs]
    | cons y w =>
      simp only [mem_runs,F,mem_image,mem_filter,mem_paths,List.cons.injEq,tip,
        List.length_cons,Nat.add_right_cancel_iff,trace]
      aesop
  rw [e,card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
  have he := sum_fiberwise (paths G r h) (tip r)
    (fun w => if G.Adj x (tip r w) then (1:ℝ) else 0)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at he
  apply he.symm.trans
  apply sum_congr rfl
  intro y _
  rw [SimpleGraph.adjMatrix_apply]
  calc
    _ = ∑ _ ∈ runs G r h y, if G.Adj x y then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro w hw
      rw [(mem_filter.mp hw).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

open Paired Paired.Fork

theorem ordinary (d : ℕ) (h : ℕ) (x : Y) :
    ((runs G r h x).card:ℝ) * (1/(d:ℝ))^h =
      iter (fun a b => G.adjMatrix ℝ a b / d) (point r) h x := by
  induction h generalizing x with
  | zero =>
    have he : runs G r 0 x = if x = r then {[]} else ∅ := by
      ext w
      cases w <;> by_cases hx : x = r <;> simp [mem_runs,hx,tip,trace,Ne.symm]
    rw [he]
    simp [iter,point]
    split <;> simp
  | succ h ih =>
    rw [runs_succ,iter,op,sum_mul]
    apply sum_congr rfl
    intro y _
    rw [← ih y,pow_succ]
    ring

end AKSChecks.Routes
end
