import Seeds

/- A history fixes only the previously exposed coordinates. For one
action we keep each resulting prefix just once, irrespective of how
many full outcomes witness that prefix. -/
open Finset
open scoped Classical
noncomputable section
namespace AKSChecks.Paired.Seeds

variable {I B A : Type*} [DecidableEq I] [Fintype I] [DecidableEq B] [Fintype B]

structure Plan (I B A : Type*) [DecidableEq I] where
  E : Finset I
  base : I → B
  cost : I → ℝ
  scope : A → Finset I
  test : A → (I → B) → Prop
  ok : Finset I → (I → B) → Prop
  turn : Finset I → (I → B) → A

namespace Plan
variable (P : Plan I B A) (p : I → B → ℝ)
abbrev Hist (I B : Type*) := Finset I × (I → B)

def see (R : Finset I) := P.E \ R
def save (R : Finset I) (u : I → B) : Hist I B := (R,splice (P.see R) u P.base)
def cyl (h : Hist I B) := univ.filter fun w : I → B => ∀ i ∈ P.see h.1, w i = h.2 i
def good (h : Hist I B) := (P.cyl h).filter (P.ok h.1)
def active (h : Hist I B) := (P.good h).filter fun _ => h.1.Nonempty
def moves (h : Hist I B) := (P.active h).image (P.turn h.1)
def next (h : Hist I B) (a : A) :=
  ((P.active h).filter fun w => P.turn h.1 w = a).image (P.save (h.1 \ P.scope a))
def fresh (h : Hist I B) (a : A) (u : I → B) := P.test a (splice (P.see h.1) h.2 u)
def process : Process (I → B) (Hist I B) A where
  wt := wt p
  cyl := P.cyl
  good := P.good
  moves := P.moves
  next := P.next
  remaining := fun h => ∏ i ∈ h.1, P.cost i
  spent := fun _ a => ∏ i ∈ P.scope a, P.cost i
  q := fun h a => ∑ u ∈ univ.filter (P.fresh h a), wt p u
  rank := fun h => h.1.card

def init : Hist I B := (P.E,P.base)

omit [Fintype I] [Fintype B] [DecidableEq B] in
def Legal : Prop := ∀ R, R.Nonempty → ∀ w, P.ok R w →
  let a := P.turn R w
  (P.scope a).Nonempty ∧ P.scope a ⊆ R ∧ P.ok (R \ P.scope a) w ∧
  ∀ u, (∀ i ∈ P.see (R \ P.scope a), u i = w i) → P.test a u

theorem mem_cyl {h : Hist I B} {w : I → B} :
    w ∈ P.cyl h ↔ ∀ i ∈ P.see h.1, w i = h.2 i := by simp [cyl]

theorem saved {R : Finset I} {w u : I → B} :
    u ∈ P.cyl (P.save R w) ↔ ∀ i ∈ P.see R, u i = w i := by
  rw [mem_cyl]
  exact forall_congr' fun i => forall_congr' fun hi => by
    change i ∈ P.see R at hi
    simp [save,splice,hi]

theorem disjoint_next (h : Hist I B) (a : A) :
    (↑(P.next h a) : Set (Hist I B)).PairwiseDisjoint P.cyl := by
  intro x hx y hy hne
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hy
  apply disjoint_left.mpr
  intro w hu hv
  apply hne
  refine Prod.ext rfl ?_
  funext i
  simp only [save,splice]
  split
  next hi => exact ((P.saved.mp hu) i hi).symm.trans ((P.saved.mp hv) i hi)
  · rfl

theorem next_sub (hl : P.Legal) (h : Hist I B) (a : A) :
    (P.next h a).biUnion P.cyl ⊆ (P.cyl h).filter (P.fresh h a) := by
  intro w hw
  obtain ⟨t,ht,htw⟩ := mem_biUnion.mp hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
  obtain ⟨hact,rfl⟩ := mem_filter.mp hv
  obtain ⟨hg,hr⟩ := mem_filter.mp hact
  obtain ⟨hc,hok⟩ := mem_filter.mp hg
  have hold := P.mem_cyl.mp hc
  have hnew := P.saved.mp htw
  refine mem_filter.mpr ⟨P.mem_cyl.mpr ?_,(hl h.1 hr v hok).2.2.2 _ ?_⟩
  · intro i hi
    exact (hnew i (sdiff_subset_sdiff Subset.rfl sdiff_subset hi)).trans (hold i hi)
  · intro i hi
    by_cases he : i ∈ P.see h.1
    · exact (if_pos he).trans (hold i he).symm
    · exact (if_neg he).trans (hnew i hi)

theorem refresh (hp : ∀ i, ∑ b, p i b = 1) (h : Hist I B) (a : A) :
    (∑ w ∈ (P.cyl h).filter (P.fresh h a), wt p w) =
      (∑ w ∈ univ.filter (P.fresh h a), wt p w) * ∑ w ∈ P.cyl h, wt p w := by
  have hind := independent p hp (P.see h.1) (univ \ P.see h.1) disjoint_sdiff_self_right
    (fun w => if w ∈ P.cyl h then 1 else 0) (fun w => if P.fresh h a w then 1 else 0)
    (by
      intro u v hu
      have he : u ∈ P.cyl h ↔ v ∈ P.cyl h := by
        rw [mem_cyl,mem_cyl]
        exact forall_congr' fun i => forall_congr' fun hi => by rw [hu i hi]
      simp only [he])
    (by
      intro u v hu
      have he : splice (P.see h.1) h.2 u = splice (P.see h.1) h.2 v := by
        funext i
        unfold splice
        split
        · rfl
        next hi => exact hu _ (mem_sdiff.mpr ⟨mem_univ _,hi⟩)
      simp only [fresh,he])
  rw [mul_comm]
  simpa only [mul_ite_zero,mul_one,← sum_filter,filter_mem_eq_inter,univ_inter,
    filter_inter] using hind

theorem valid (hl : P.Legal) (hc : ∀ i, 0 < P.cost i)
    (hp : ∀ i, ∑ b, p i b = 1) (hpos : ∀ i b, 0 < p i b) :
    (P.process p).Valid := by
  have hwt (w : I → B) : 0 < wt p w := prod_pos fun i _ => hpos i _
  have hcost (R : Finset I) : 0 < ∏ i ∈ R, P.cost i := prod_pos fun i _ => hc i
  have step (h : Hist I B) (a : A) (ha : a ∈ P.moves h) :
      (P.scope a).Nonempty ∧ P.scope a ⊆ h.1 := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
    obtain ⟨hg,hr⟩ := mem_filter.mp hw
    have hs := hl _ hr w (mem_filter.mp hg).2
    exact ⟨hs.1,hs.2.1⟩
  refine ⟨fun w => (hwt w).le,?_,fun _ => filter_subset _ _,fun _ => hcost _,?_,
    fun _ _ _ => hcost _,fun _ _ _ => sum_nonneg fun w _ => (hwt w).le,?_,?_,?_,?_⟩
  · intro h
    have hx : h.2 ∈ P.cyl h := P.mem_cyl.mpr fun _ _ => rfl
    exact sum_pos (fun w _ => hwt w) ⟨_,hx⟩
  · intro h hr
    change h.1.card = 0 at hr
    change (∏ i ∈ h.1, P.cost i) = 1
    rw [card_eq_zero.mp hr,prod_empty]
  · intro h hr w hw
    have hn := card_pos.mp (show 0 < h.1.card from hr)
    have ha : w ∈ P.active h := mem_filter.mpr ⟨hw,hn⟩
    refine ⟨_,mem_image_of_mem (P.turn h.1) ha,_,mem_image_of_mem (P.save _) (mem_filter.mpr
      ⟨ha,rfl⟩),?_⟩
    exact mem_filter.mpr ⟨P.saved.mpr (fun _ _ => rfl),(hl _ hn w (mem_filter.mp hw).2).2.2.1⟩
  · intro h a ha t ht
    obtain ⟨u,_,rfl⟩ := mem_image.mp ht
    exact card_lt_card (sdiff_ssubset (step h a ha).2 (step h a ha).1)
  · intro h a ha t ht
    obtain ⟨u,_,rfl⟩ := mem_image.mp ht
    exact (eq_div_iff (hcost (P.scope a)).ne').mpr (prod_sdiff (step h a ha).2)
  · intro h a _
    change (∑ t ∈ P.next h a, ∑ w ∈ P.cyl t, wt p w) ≤
      (∑ w ∈ univ.filter (P.fresh h a), wt p w) * ∑ w ∈ P.cyl h, wt p w
    rw [← sum_biUnion (P.disjoint_next h a),← P.refresh p hp]
    exact sum_le_sum_of_subset_of_nonneg (P.next_sub hl h a) (fun w _ _ => (hwt w).le)

theorem initial (hp : ∀ i, ∑ b, p i b = 1) :
    (P.process p).prob ((P.process p).cyl P.init) = 1 := by
  have he : P.cyl P.init = univ := by ext; simp [mem_cyl,see,init]
  change (∑ w ∈ P.cyl P.init, wt p w) = 1
  rw [he,total p hp]

theorem accepts (w : I → B) (h : P.ok P.E w) : w ∈ (P.process p).good P.init := by
  exact mem_filter.mpr ⟨P.mem_cyl.mpr (by simp [init,see]),h⟩

end Plan
end AKSChecks.Paired.Seeds
end
