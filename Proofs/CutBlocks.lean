import SeedTree

/- A block is named by its first vertex below the cut. The root block
has no name. Toggling any collection of cut edges preserves these names,
even though the ancestors of the name itself can change. -/
open Finset
noncomputable section
namespace AKSChecks.Ports
open Geometry
variable {V : Type*} [DecidableEq V] (q : Eliminate.Tree V)

def tag (U S : Finset V) (v : V) : Option V :=
  if _h : v = q.root then none else if v ∈ S then some v else
    if v ∈ U then none else tag U S (q.parent v)
termination_by q.depth v
decreasing_by exact q.up _ _h

theorem tag_same {U U' S : Finset V}
    (same : ∀ x ∉ S, x ∈ U ↔ x ∈ U') (x : V) : tag q U S x = tag q U' S x := by
  induction x using (measure q.depth).wf.induction with
  | h x ih =>
    rw [tag.eq_def q U S x,tag.eq_def q U' S x]
    split
    · rfl
    next hr =>
      split
      · rfl
      next hs => rw [if_congr (same x hs) rfl (ih _ (q.up _ hr))]

theorem tag_member {U S : Finset V} (v b : V) (h : tag q U S v = some b) : b ∈ S := by
  induction v using (measure q.depth).wf.induction with
  | h v ih =>
    rw [tag] at h
    split at h
    · contradiction
    next hr =>
      split at h
      next hs => exact (Option.some.inj h) ▸ hs
      next =>
        split at h
        · contradiction
        · exact ih _ (q.up _ hr) h

variable [Fintype V]

def tree (U : Finset V) : Rooting V V where
  edges := edges q
  below := (q.move U).group
  rank := (q.move U).order id
  inj := (q.move U).order_inj id
  laminar := by
    intro a _ b _ x ha hb
    have he := (q.move U).chain ((q.move U).mem_group.mp ha) ((q.move U).mem_group.mp hb)
    exact he.imp ((q.move U).nested) ((q.move U).nested)
  postorder := fun x _ y _ h => (q.move U).order_lt id x y (card_lt_card h)

theorem up_iff (U S : Finset V) (x b : V) :
    b ∈ (tree q U).signature S x ↔ b ∈ S ∧ (q.move U).Up x b := by
  exact mem_filter.trans (and_congr_right fun _ => (q.move U).mem_group)

omit [Fintype V] [DecidableEq V] in
theorem root_up {p : Eliminate.Tree V} {b : V} (h : p.Up p.root b) : b = p.root := by
  exact p.anti (p.top b) h

theorem signature_root (U S : Finset V) (hS : S ⊆ edges q) :
    (tree q U).signature S q.root = ∅ := by
  apply eq_empty_of_forall_not_mem
  intro b hb
  obtain ⟨hs,hu⟩ := (up_iff q U S _ _).mp hb
  exact (mem_erase.mp (hS hs)).1 (root_up (p := q.move U) hu)

theorem sig_parent (U S : Finset V) (v : V) (hr : v ≠ q.root) (hs : v ∉ S) :
    (tree q U).signature S v = (tree q U).signature S ((q.move U).parent v) := by
  ext b
  rw [up_iff,up_iff]
  refine and_congr_right (fun hb => ⟨fun h => ?_, fun h => .step hr h⟩)
  cases h with
  | refl => exact (hs hb).elim
  | step _ h => exact h

theorem sig_tag (U S : Finset V) (hS : S ⊆ edges q) (v : V) :
    (tree q U).signature S v =
      (tag q U S v).elim ∅ (fun u => (tree q U).signature S u) := by
  induction v using (measure q.depth).wf.induction with
  | h v ih =>
    rw [tag]
    split
    next hr => subst v; exact signature_root q U S hS
    next hr =>
      split
      · rfl
      next hs =>
        rw [sig_parent q U S v hr hs]
        split
        next hu => simp only [Eliminate.Tree.move,if_pos hu,Option.elim_none]; exact signature_root q U S hS
        next hu => simp only [Eliminate.Tree.move,if_neg hu]; exact ih _ (q.up _ hr)

theorem sig_empty (U S : Finset V) (hS : S ⊆ edges q) (v : V) :
    (tree q U).signature S v = ∅ ↔ tag q U S v = none := by
  rw [sig_tag q U S hS]
  cases he : tag q U S v with
  | none => simp
  | some b =>
    have hh : b ∈ (tree q U).signature S b :=
      (up_iff q U S _ _).mpr ⟨tag_member q v b he,.refl _⟩
    simp [nonempty_iff_ne_empty.mp (show ((tree q U).signature S b).Nonempty from ⟨b,hh⟩)]

theorem sig_eq (U S : Finset V) (hS : S ⊆ edges q) (x y : V) :
    (tree q U).signature S x = (tree q U).signature S y ↔ tag q U S x = tag q U S y := by
  constructor
  · intro eq
    have iff' : tag q U S x = none ↔ tag q U S y = none := by
      rw [← sig_empty q U S hS,← sig_empty q U S hS,eq]
    rw [sig_tag q U S hS x,sig_tag q U S hS y] at eq
    cases hx : tag q U S x with
    | none => exact (iff'.mp hx).symm
    | some b =>
      cases hy : tag q U S y with
      | none => exact hx.symm.trans (iff'.mpr hy)
      | some c =>
        rw [hx,hy] at eq
        change (tree q U).signature S b = (tree q U).signature S c at eq
        have hb : b ∈ (tree q U).signature S b :=
          (up_iff q U S _ _).mpr ⟨tag_member q x b hx,.refl _⟩
        have hc : c ∈ (tree q U).signature S c :=
          (up_iff q U S _ _).mpr ⟨tag_member q y c hy,.refl _⟩
        rw [eq] at hb
        rw [← eq] at hc
        exact congrArg some ((q.move U).anti ((up_iff q U S _ _).mp hc).2
          ((up_iff q U S _ _).mp hb).2)
  · intro h
    rw [sig_tag q U S hS x,sig_tag q U S hS y,h]

end AKSChecks.Ports
end
