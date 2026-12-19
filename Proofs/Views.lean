import SegmentLaw

/- The two actual coordinate systems. All non-root blocks use the
same finite ball; the word is encoded from a fixed chart origin.
The discarded anchor is constant within each such block and its
children. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Ports
open Routes Paired Paired.Seeds Paired.Fork Kernels
variable {n d T : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (reg : Cover G d)

def baseView (T : ℕ) : View n d T (Fin n) where
  atLift := reg.read
  step := prob G d
  law := by
    intro z _ _ x
    rw [reg.transition,symmetry_prob]

variable (origin : Lift n d) (ho : clean origin.2)
def encode (T : ℕ) (z : Lift n d) : State (reg.read origin) G T :=
  if h : route reg origin z.2 ∈ ball (reg.read origin) G T then ⟨_,h⟩ else centre _ _ _

include ho in
theorem encode_val (z : Lift n d) (hc : clean z.2) (hl : z.2.length ≤ T) :
    (encode reg origin T z).val = route reg origin z.2 := by
  have hv := route_valid reg origin ho z.2 hc
  rw [encode,dif_pos ((ball_mem _ _).mpr ⟨⟨by rw [route_length]; exact hl,hv.1⟩,hv.2⟩)]

include ho in
theorem encode_eq {x y : Lift n d} (hx : clean x.2) (hy : clean y.2)
    (h : x.2.length ≤ T) (h' : y.2.length ≤ T) (ha : x.1 = y.1) :
    encode reg origin T x = encode reg origin T y ↔ x = y := by
  refine ⟨fun he => Prod.ext ha ?_,congrArg _⟩
  exact route_inj reg origin ((encode_val reg origin ho x hx h).symm.trans
    ((congrArg Subtype.val he).trans (encode_val reg origin ho y hy h')))

theorem jump_length (z : Lift n d) (c : Option (Fin d)) :
    (jump z c).2.length ≤ z.2.length + 1 := by
  cases c with
  | none => exact Nat.le_succ _
  | some c =>
    simp only [jump,move,hop]
    split <;> simp only [List.length_tail,List.length_cons] <;> omega

def liftView (T : ℕ) (h : clean origin.2) : View n d T (State (reg.read origin) G T) where
  atLift := encode reg origin T
  step := K d
  law := by
    intro z hz hl x
    have he (b : Seed n d) :
        encode reg origin T (jump z b.2) = x ↔ route reg origin (move b.2 z.2) = x.val := by
      rw [Subtype.ext_iff,encode_val reg origin h _ (move_clean _ _ hz)
        ((jump_length _ _).trans hl)]
      rfl
    simp only [he,jump_route reg origin h]
    have hπ : π (encode reg origin T z) = reg.read (shift z.2 origin) := by
      rw [π,encode_val reg origin h z hz hl.le,route_tip]
    rw [K,hπ,encode_val reg origin h z hz hl.le]

variable {V : Type*} [DecidableEq V] [Fintype V] (q : Eliminate.Tree V) (U : Finset V) (o : Fin n)
def horizon := univ.sup q.depth + Fintype.card V + 1

omit [Fintype V] in
theorem word_length (w : V → Seed n d) (v : V) : (simulate q o U w v).2.length ≤ q.depth v := by
  induction v using (measure q.depth).wf.induction with
  | h v ih =>
    rw [simulate]
    split
    · exact Nat.zero_le _
    next hv =>
      split
      · exact Nat.zero_le _
      · exact (jump_length _ _).trans (Nat.succ_le_of_lt ((ih _ (q.up v hv)).trans_lt (q.up v hv)))

theorem in_horizon (w : V → Seed n d) (v : V) :
    (simulate q o U w v).2.length + Fintype.card V < horizon q := by
  have hh := (word_length q U o w v).trans (le_sup (f := q.depth) (mem_univ v))
  exact Nat.lt_succ_of_le (Nat.add_le_add_right hh _)

end AKSChecks.Ports
end
