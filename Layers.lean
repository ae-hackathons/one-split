import Fractional
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod

namespace Splits
open Finset
structure Layers (X : Type) where
  O : Finset X
  l : ℕ
  r : ℕ
  d : ℕ
  pos : 0 < d
  lev : X → ℕ
  next : X → Finset X
  lt : l < r
  bounds : ∀ x ∈ O, l ≤ lev x ∧ lev x ≤ r
  sizes : ∀ i, l ≤ i → i ≤ r → 2*d ≤ (O.filter fun x => lev x = i).card
  base : (O.filter fun x => lev x = l).card = 2*d
  live : ∀ x ∈ O, (next x).Nonempty
  step : ∀ x ∈ O, ∀ y ∈ next x, y ∈ O ∧ lev y = min (lev x+1) r
  back : ∀ x ∈ O, lev x = r → ∀ y ∈ next x, x ∈ next y

namespace Layers
variable {X : Type} [DecidableEq X] (L : Layers X)

def slice (i : ℕ) := L.O.filter fun x => L.lev x = i
def inner := L.O.filter fun x => L.l < L.lev x
def outer (x : X) := (true,x)
def inside (x : X) := (false,x)
def nodes := L.O.image outer ∪ L.inner.image inside
theorem os {x : X} : outer x ∈ L.nodes ↔ x ∈ L.O := by simp [nodes,outer,inside]
theorem ins {x : X} : inside x ∈ L.nodes ↔ x ∈ L.inner := by simp [nodes,outer,inside]
theorem node {b : Bool} {x : X} (h : (b,x) ∈ L.nodes) : x ∈ L.O := by
  cases b
  · exact (mem_filter.mp ((L.ins).mp h)).1
  exact L.os.mp h

omit [DecidableEq X] in theorem sliceMem {x : X} {i} : x ∈ L.slice i ↔ x ∈ L.O ∧ L.lev x = i := mem_filter

structure Auto (p : X → X) : Prop where
  inv : Function.Involutive p
  keep : ∀ x ∈ L.O, p x ∈ L.O
  level : ∀ x ∈ L.O, L.lev (p x) = L.lev x
  adj : ∀ x ∈ L.O, ∀ y ∈ L.next x, p y ∈ L.next (p x)

variable {L} {p : X → X}

theorem Auto.onto (a : L.Auto p) {S : Finset X} (keep : ∀ x ∈ S, p x ∈ S) :
    S.image p = S := by
  apply eq_of_subset_of_card_le _ (card_image_of_injective S a.inv.injective).ge
  intro y hy
  obtain ⟨x,h,rfl⟩ := mem_image.mp hy
  exact keep x h

omit [DecidableEq X] in theorem Auto.deg (a : L.Auto p) {x} (h : x ∈ L.O) :
    (L.next (p x)).card = (L.next x).card := by
  have le (y) (hy : y ∈ L.O) : (L.next y).card ≤ (L.next (p y)).card :=
    card_le_card_of_injOn p (a.adj y hy) a.inv.injective.injOn
  exact le_antisymm (by simpa only [a.inv x] using le _ (a.keep _ h)) (le x h)

def Trans (L : Layers X) := ∀ x ∈ L.inner, ∀ y ∈ L.inner, L.lev x = L.lev y →
  ∃ p, L.Auto p ∧ p x = y

noncomputable section
variable (L)
def density (i : ℕ) : ℝ := (2*L.d:ℝ) / (L.slice i).card
def arc (x y : X) : ℝ :=
  if y ∈ L.next x then L.density (L.lev x) / (L.next x).card else 0

omit [DecidableEq X] in theorem den {i} (h : (L.slice i).Nonempty) :
    (L.slice i).card * L.density i = 2*(L.d:ℝ) := by
  have pos : 0 < ((L.slice i).card:ℝ) := by exact_mod_cast card_pos.mpr h
  unfold density
  rw [mul_div_cancel₀ _ pos.ne']

omit [DecidableEq X] in theorem den_bounds {x} (h : x ∈ L.O) : 0 ≤ L.density (L.lev x) ∧ L.density (L.lev x) ≤ 1 := by
  have pos : 0 < ((L.slice (L.lev x)).card:ℝ) := by
    exact_mod_cast card_pos.mpr (show (L.slice (L.lev x)).Nonempty from ⟨x,mem_filter.mpr ⟨h,rfl⟩⟩)
  have le : 2*(L.d:ℝ) ≤ ((L.slice (L.lev x)).card:ℝ) := by
    exact_mod_cast L.sizes _ (L.bounds _ h).1 (L.bounds _ h).2
  exact ⟨div_nonneg (by simp) pos.le,(div_le_iff₀ pos).mpr (by simpa)⟩

omit [DecidableEq X] in theorem base_den {x} (h : x ∈ L.O) (e : L.lev x = L.l) : L.density (L.lev x) = 1 := by
  have z := L.den (show (L.slice L.l).Nonempty from ⟨x,mem_filter.mpr ⟨h,e⟩⟩)
  have pos : 0 < ((L.slice L.l).card:ℝ) := by
    exact_mod_cast card_pos.mpr (show (L.slice L.l).Nonempty from ⟨x,mem_filter.mpr ⟨h,e⟩⟩)
  rw [e]
  apply mul_left_cancel₀ pos.ne'
  rw [z,mul_one]
  exact_mod_cast L.base.symm

theorem send {x} (h : x ∈ L.O) {S : Finset X} (sub : L.next x ⊆ S) :
    ∑ y ∈ S, L.arc x y = L.density (L.lev x) := by
  have pos : ((L.next x).card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr (L.live _ h)).ne'
  unfold arc
  rw [sum_ite_mem,inter_eq_right.mpr sub,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ pos]

variable {L}
theorem Auto.arc_eq (a : L.Auto p) {x} (h : x ∈ L.O) (y : X) :
    L.arc (p x) (p y) = L.arc x y := by
  have iff : p y ∈ L.next (p x) ↔ y ∈ L.next x :=
    ⟨fun i => by simpa only [a.inv x,a.inv y] using a.adj _ (a.keep _ h) _ i,a.adj _ h y⟩
  simp only [arc,iff,a.deg h,a.level _ h]

theorem incoming (tr : L.Trans) {y} (h : y ∈ L.inner) :
    (∑ x ∈ L.O, if L.lev x = L.r then 0 else L.arc x y) = L.density (L.lev y) := by
  obtain ⟨hy,lo⟩ := mem_filter.mp h
  have hi := (L.bounds _ hy).2
  let i := L.lev y
  let A := L.slice (i-1)
  let B := L.slice i
  have reduce : (∑ x ∈ L.O, if L.lev x = L.r then 0 else L.arc x y) =
      ∑ x ∈ A, L.arc x y := by
    unfold A slice
    rw [sum_filter]
    apply sum_congr rfl
    intro x hx
    dsimp [i]
    by_cases q : y ∈ L.next x
    · have := (L.step x hx y q).2
      have := (L.bounds x hx).2
      split_ifs <;> first | rfl | omega
    simp [arc,q]
  have same (z) (hz : z ∈ B) : (∑ x ∈ A, L.arc x z) = ∑ x ∈ A, L.arc x y := by
    obtain ⟨v,t⟩ := mem_filter.mp hz
    obtain ⟨p,a,rfl⟩ := tr y h z (mem_filter.mpr ⟨v,t.symm ▸ lo⟩) t.symm
    have im : A.image p = A := a.onto (by
      intro x hx
      obtain ⟨j,k⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨a.keep _ j,(a.level _ j).trans k⟩)
    conv_lhs => rw [← im,sum_image a.inv.injective.injOn]
    exact sum_congr rfl (fun x hx => a.arc_eq (mem_filter.mp hx).1 _)
  have pos : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr (show B.Nonempty from ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩)
  have ne : A.Nonempty := card_pos.mp (lt_of_lt_of_le (by have := L.pos; omega : 0 < 2*L.d)
    (L.sizes (i-1) (by dsimp [i]; omega) (by dsimp [i]; omega)))
  rw [reduce]
  apply mul_left_cancel₀ pos.ne'
  rw [L.den (show (L.slice (L.lev y)).Nonempty from ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩),
    ← nsmul_eq_mul,← sum_const,← sum_congr rfl same,sum_comm]
  have out (x) (hx : x ∈ A) : ∑ z ∈ B, L.arc x z = L.density (i-1) := by
    obtain ⟨xo,xe⟩ := mem_filter.mp hx
    rw [L.send xo (by
      intro z hz
      obtain ⟨zo,ze⟩ := L.step x xo z hz
      exact mem_filter.mpr ⟨zo,by dsimp [i] at *; omega⟩),xe]
  rw [sum_congr rfl out,sum_const,nsmul_eq_mul]
  exact L.den ne

variable (L)
def cross (x y : X) := if x = y then 1-L.density (L.lev x)
  else if L.lev x = L.r then 0 else L.arc x y
def w : Bool × X → Bool × X → ℝ
  | (true,x),(true,y) => if L.lev x = L.r then L.arc x y else 0
  | (true,x),(false,y) => L.cross x y
  | (false,y),(true,x) => L.cross x y
  | (false,_),(false,_) => 0

theorem sum_nodes (g : Bool × X → ℝ) :
    ∑ z ∈ L.nodes, g z = (∑ x ∈ L.O, g (outer x)) + ∑ x ∈ L.inner, g (inside x) := by
  have sep : Disjoint (L.O.image outer) (L.inner.image inside) := by
    simp [disjoint_left,outer,inside]
  rw [nodes,sum_union sep,sum_image (by intro x _ y _ h; exact congrArg Prod.snd h),
     sum_image (by intro x _ y _ h; exact congrArg Prod.snd h)]

theorem cross_eq {x} (h : x ∈ L.O) (y) :
    L.cross x y = (if y=x then 1-L.density (L.lev x) else 0) +
      if L.lev x = L.r then 0 else L.arc x y := by
  by_cases e : x=y
  · subst y
    by_cases t : L.lev x = L.r
    · simp [cross,t]
    have n : x ∉ L.next x := fun i => by have := (L.step _ h _ i).2; omega
    simp [cross,t,arc,n]
  simp [cross,e,Ne.symm e]

theorem FlowOf (tr : L.Trans) : Flow L.w L.nodes := by
  have nn (x) (h : x ∈ L.O) (y) : 0 ≤ L.arc x y := by
    unfold arc; split
    · exact div_nonneg (L.den_bounds h).1 (by simp)
    · exact le_rfl
  have cr (x) (h : x ∈ L.O) (y) : 0 ≤ L.cross x y := by
    unfold cross
    split_ifs
    · exact sub_nonneg.mpr (L.den_bounds h).2
    · exact le_rfl
    · exact nn x h y
  constructor
  · rintro ⟨a,x⟩ hx ⟨b,y⟩ hy
    have i := L.node hx
    have j := L.node hy
    cases a <;> cases b <;> simp only [w]
    · exact le_rfl
    · exact cr y j x
    · exact cr x i y
    split
    · exact nn x i y
    exact le_rfl
  · rintro ⟨a,x⟩ hx ⟨b,y⟩ hy
    have i := L.node hx
    have j := L.node hy
    cases a <;> cases b <;> try rfl
    have deg (x y) (i : x ∈ L.O) (j : y ∈ L.O) (tx : L.lev x = L.r) (ty : L.lev y = L.r) :
        (L.next x).card = (L.next y).card := by
      have := L.lt
      obtain ⟨p,h,rfl⟩ := tr x (mem_filter.mpr ⟨i,by omega⟩) y
        (mem_filter.mpr ⟨j,by omega⟩) (by omega)
      exact (h.deg i).symm
    have z (x y) (i : x ∈ L.O) (tx : L.lev x = L.r) (n : L.lev y ≠ L.r) :
        y ∉ L.next x := fun l => by have := (L.step x i y l).2; omega
    simp only [w]
    split_ifs with u v v
    · have iff : y ∈ L.next x ↔ x ∈ L.next y :=
        ⟨L.back x i u y,L.back y j v x⟩
      simp only [arc,u,v,iff,deg x y i j u v]
    · simp [arc,z x y i u v]
    · simp [arc,z y x j v u]
    · rfl
  · rintro ⟨a,x⟩ hx
    have i := L.node hx
    rw [L.sum_nodes]
    cases a
    · have l := L.ins.mp hx
      simp only [w,inside,outer,sum_const_zero,add_zero]
      have eq (y) (j : y ∈ L.O) :
          L.cross y x = (if x=y then 1-L.density (L.lev y) else 0) +
          if L.lev y = L.r then 0 else L.arc y x := L.cross_eq j x
      rw [sum_congr rfl eq,sum_add_distrib,incoming tr l,sum_ite_eq,if_pos i]
      ring
    · simp only [w,inside,outer,L.cross_eq i,sum_add_distrib,sum_ite_eq' ,
        ← ite_sum_zero]
      have de : (if x ∈ L.inner then 1-L.density (L.lev x) else 0) =
          1-L.density (L.lev x) := by
        split
        · rfl
        next nh =>
          have lo := (L.bounds _ i).1
          have e : L.lev x = L.l := by
            by_contra ne; exact nh (mem_filter.mpr ⟨i,by omega⟩)
          rw [L.base_den i e,sub_self]
      rw [de]
      by_cases t : L.lev x = L.r
      · simp [t,L.send i (show L.next x ⊆ L.O from fun _ h => (L.step _ i _ h).1)]
      · have sub : L.next x ⊆ L.inner := by
          intro y h
          obtain ⟨j,e⟩ := L.step x i y h
          have := L.bounds x i
          exact mem_filter.mpr ⟨j,by omega⟩
        simp [t,L.send i sub]

def Link (a b : Bool × X) := a ∈ L.nodes ∧ b ∈ L.nodes ∧ 0 < L.w a b

theorem top_link {x y} (e : L.Link (outer x) (outer y)) :
    L.lev x = L.r ∧ y ∈ L.next x ∧ L.lev y = L.r := by
  have h := e.2.2
  simp only [w,outer,arc] at h
  split_ifs at h <;> try exact False.elim (lt_irrefl _ h)
  next t u =>
    have := (L.step _ (L.os.mp e.1) _ u).2
    exact ⟨t,u,by omega⟩

theorem cross_link {x y} (h : L.Link (outer x) (inside y)) :
    x = y ∨ (L.lev x < L.r ∧ y ∈ L.next x ∧ L.lev y = L.lev x + 1) := by
  by_cases e : x = y
  · exact Or.inl e
  have a := L.os.mp h.1
  have := (L.bounds _ a).2
  have l := h.2.2
  simp only [w,outer,inside,cross,if_neg e,arc] at l
  split_ifs at l <;> try exact False.elim (lt_irrefl _ l)
  next t q =>
    have := (L.step _ a _ q).2
    exact Or.inr ⟨by omega,q,by omega⟩

variable {L}
def lift (p : X → X) (u : Bool × X) := (u.1,p u.2)
theorem Auto.nodes (a : L.Auto p) (x) (hx : x ∈ L.nodes) : lift p x ∈ L.nodes := by
  rcases x with ⟨b,x⟩
  cases b
  · obtain ⟨i,j⟩ := mem_filter.mp (L.ins.mp hx)
    exact L.ins.mpr (mem_filter.mpr ⟨a.keep _ i,by rwa [a.level _ i]⟩)
  exact L.os.mpr (a.keep _ (L.os.mp hx))
theorem Auto.weight (a : L.Auto p) (x) (hx : x ∈ L.nodes) (y) (hy : y ∈ L.nodes) :
    L.w (lift p x) (lift p y) = L.w x y := by
  rcases x with ⟨b,x⟩
  rcases y with ⟨c,y⟩
  have i := L.node hx
  have j := L.node hy
  cases b <;> cases c <;> simp only [w,lift,cross,a.inv.injective.eq_iff,a.arc_eq i,
    a.arc_eq j,a.level _ i,a.level _ j]

end
end Layers
end Splits
