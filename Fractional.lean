import Marriage
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.BooleanAlgebra

namespace Splits
open Finset
variable {α : Type} [DecidableEq α] {V A B C D : Finset α}
  {w : α → α → ℝ}

def mass (w : α → α → ℝ) (A B : Finset α) := ∑ x ∈ A, ∑ y ∈ B, w x y
def boundary (w : α → α → ℝ) (V A : Finset α) := mass w A (V \ A)

structure Flow (w : α → α → ℝ) (V : Finset α) : Prop where
  nn : ∀ x ∈ V, ∀ y ∈ V, 0 ≤ w x y
  sym : ∀ x ∈ V, ∀ y ∈ V, w x y = w y x
  row : ∀ x ∈ V, ∑ y ∈ V, w x y = 1

omit [DecidableEq α] in theorem Flow.flip (f : Flow w V) (a : A ⊆ V) (b : B ⊆ V) :
    mass w A B = mass w B A := by
  unfold mass
  rw [sum_comm]
  exact sum_congr rfl fun y hy => sum_congr rfl fun x hx => f.sym x (a hx) y (b hy)

omit [DecidableEq α] in theorem Flow.total (f : Flow w V) (a : A ⊆ V) : mass w A V = A.card := by
  unfold mass
  rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun x h => f.row x (a h))]
  simp

omit [DecidableEq α] in theorem Flow.bound (f : Flow w V) (a : A ⊆ V) (b : B ⊆ V) (c : C ⊆ B) :
    mass w A C ≤ mass w A B := by
  exact sum_le_sum fun x hx => sum_le_sum_of_subset_of_nonneg c
    (fun y hy _ => f.nn x (a hx) y (b hy))

theorem Flow.diff (f : Flow w V) (a : A ⊆ V) (b : B ⊆ V) :
    mass w A (V \ B) = A.card - mass w A B := by
  rw [← f.total a]
  unfold mass
  rw [← sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => eq_sub_of_add_eq (sum_sdiff b))

theorem Flow.bip (f : Flow w V) (a : A ⊆ V) (odd : A.card % 2 = 1)
    (b : B ⊆ A) (c : C ⊆ A) (part : A = B ∪ C) (dis : Disjoint B C)
    (k : ℕ) (left : mass w B B = 2*k) (right : mass w C C = 0) :
    1 ≤ boundary w V A := by
  have bv := b.trans a
  have cv := c.trans a
  have eq (X) : mass w A X = mass w B X + mass w C X := by
    unfold mass
    rw [part,sum_union dis]
  have one := f.bound bv (Subset.rfl : V ⊆ V) a
  have two := f.bound cv (Subset.rfl : V ⊆ V) a
  rw [f.total bv,f.flip bv a,eq,left,f.flip cv bv] at one
  rw [f.total cv,f.flip cv a,eq,right] at two
  have sum : A.card = B.card + C.card := by rw [part,card_union_of_disjoint dis]
  have sum' : (A.card:ℝ) = B.card + (C.card:ℝ) := by exact_mod_cast sum
  have s : B.card + 1 ≤ C.card + 2*k ∨ C.card + 2*k + 1 ≤ B.card := by omega
  have sr : (B.card:ℝ)+1 ≤ C.card + 2*(k:ℝ) ∨ (C.card:ℝ)+2*(k:ℝ)+1 ≤ B.card := by
    exact_mod_cast s
  unfold boundary
  rw [f.diff a a,eq,f.flip bv a,f.flip cv a,eq,eq,left,right,f.flip cv bv]
  rcases sr with l|l <;> linarith

theorem Flow.matching (f : Flow w V)
    (lower : ∀ A ⊆ V, A.card % 2 = 1 → 1 ≤ boundary w V A) :
    Mate (fun x y => x ∈ V ∧ y ∈ V ∧ 0 < w x y) V := by
  apply marriage
  · rintro x y ⟨a,b,h⟩
    exact ⟨b,a,by rwa [f.sym y b x a]⟩
  intro D F p
  have sub (a) (i : a ∈ F) : a ⊆ V := (p.sub _ i).trans sdiff_subset
  have l (a) (i : a ∈ F) : 1 ≤ mass w a D := by
    apply (lower a (sub _ i) (p.odd _ i)).trans
    apply sum_le_sum
    intro x hx
    have ad : D ⊆ V \ a := by
      intro y hy
      exact mem_sdiff.mpr ⟨p.del hy,fun h => (mem_sdiff.mp (p.sub _ i h)).2 hy⟩
    rw [← sum_subset ad (f:=w x) (by
      intro y hy n
      obtain ⟨v,no⟩ := mem_sdiff.mp hy
      have u := sub _ i hx
      exact le_antisymm (le_of_not_gt (fun h => (p.closed _ i _ hx _ v
        ⟨u,v,h⟩).elim no n)) (f.nn _ u _ v))]
  have ss : F.biUnion id ⊆ V := by
    intro x hx
    obtain ⟨a,i,j⟩ := mem_biUnion.mp hx
    exact sub _ i j
  have ub := f.bound p.del (Subset.rfl : V ⊆ V) ss
  rw [f.total p.del,f.flip p.del ss] at ub
  unfold mass at ub
  rw [sum_biUnion (by intro a ha b hb ne; exact p.sep _ ha _ hb ne)] at ub
  have le := (sum_le_sum l).trans ub
  simpa using le


def weight (w : α → α → ℝ) (s : Finset α) (x y : α) :=
  if x ∈ s then if y ∈ s then 0 else w x y else 0

theorem boundary_eq (w : α → α → ℝ) (a : A ⊆ V) :
    boundary w V A = ∑ x ∈ V, ∑ y ∈ V, weight w A x y := by
  have d : V \ A = V.filter (fun y => y ∉ A) := by ext; simp
  unfold boundary mass weight
  rw [d]
  simp only [← ite_sum_zero, sum_ite_mem, inter_eq_right.mpr a]
  apply sum_congr rfl
  intro x _
  rw [sum_filter]
  simp

theorem Flow.submod (f : Flow w V) (a : A ⊆ V) (b : B ⊆ V) :
    boundary w V (A ∩ B) + boundary w V (A ∪ B) ≤
    boundary w V A + boundary w V B := by
  rw [boundary_eq w (inter_subset_left.trans a),boundary_eq w (union_subset a b),
    boundary_eq w a,boundary_eq w b,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro y hy
  have nn := f.nn x hx y hy
  by_cases i : x ∈ A <;> by_cases j : x ∈ B <;>
    by_cases k : y ∈ A <;> by_cases l : y ∈ B <;> simp [weight,i,j,k,l,nn]

theorem Flow.compl (f : Flow w V) (a : A ⊆ V) :
    boundary w V (V \ A) = boundary w V A := by
  unfold boundary
  rw [sdiff_sdiff_eq_self a,f.flip sdiff_subset a]

def Atom (w : α → α → ℝ) (V A : Finset α) :=
  A ⊆ V ∧ A.card % 2 = 1 ∧ ∀ B ⊆ V, B.card % 2 = 1 →
    boundary w V A ≤ boundary w V B ∧ (boundary w V B = boundary w V A → A.card ≤ B.card)

theorem atom_exists (w : α → α → ℝ) (a : A ⊆ V) (o : A.card % 2 = 1) :
    ∃ B, Atom w V B ∧ boundary w V B ≤ boundary w V A := by
  classical
  let U := V.powerset.filter (fun b => b.card%2=1)
  have av : A ∈ U := mem_filter.mpr ⟨mem_powerset.mpr a,o⟩
  obtain ⟨B,hb,m⟩ := U.exists_min_image (boundary w V) ⟨A,av⟩
  obtain ⟨C,hc,l⟩ := (U.filter (fun c => boundary w V c = boundary w V B)).exists_min_image card
    ⟨B,mem_filter.mpr ⟨hb,rfl⟩⟩
  obtain ⟨v,e⟩ := mem_filter.mp hc
  obtain ⟨s,p⟩ := mem_filter.mp v
  refine ⟨C,⟨mem_powerset.mp s,p,?_⟩,e.symm ▸ m A av⟩
  intro D d r
  have z : D ∈ U := mem_filter.mpr ⟨mem_powerset.mpr d,r⟩
  exact ⟨e.symm ▸ m D z,fun t => l D (mem_filter.mpr ⟨z,t.trans e⟩)⟩

theorem Atom.block (h : Atom w V A) (f : Flow w V)
    (b : B ⊆ V) (sz : B.card = A.card) (e : boundary w V B = boundary w V A)
    (touch : (A ∩ B).Nonempty) : A = B := by
  have a := h.1
  have o := h.2.1
  have sep (C D : Finset α) (c : C ⊆ V) (d : D ⊆ V) (p : C.card%2=1) (q : D.card%2=1)
      (l : boundary w V C + boundary w V D ≤ boundary w V A + boundary w V B) :
      A.card ≤ C.card := by
    obtain ⟨i,j⟩ := h.2.2 C c p
    have k := (h.2.2 D d q).1
    exact j (by linarith)
  have eq := card_union_add_card_inter A B
  by_cases t : (A ∩ B).card%2=1
  · have r := sep _ _ (inter_subset_left.trans a) (union_subset a b) t
      (by omega) (f.submod a b)
    have z : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left r
    exact eq_of_subset_of_card_le (inter_eq_left.mp z) sz.le
  have sub : V \ B ⊆ V := sdiff_subset
  have r := f.submod a sub
  rw [f.compl b,← f.compl (union_subset a sub),
    show A ∩ (V \ B) = A \ B by ext x; have u := @a x; have v := @b x; simp only [mem_sdiff,mem_union,mem_inter]; tauto,
    show V \ (A ∪ V \ B) = B \ A by ext x; have u := @a x; have v := @b x; simp only [mem_sdiff,mem_union,mem_inter]; tauto] at r
  have e1 := card_sdiff_add_card_inter A B
  have e2 := card_sdiff_add_card_inter B A
  rw [inter_comm] at e2
  have l := sep _ _ (sdiff_subset.trans a) (sdiff_subset.trans b) (by omega) (by omega) r
  have := card_pos.mpr touch
  omega

theorem color (f : Flow w V) (a : A ⊆ V) (odd : A.card % 2 = 1) (blue : α → Prop) [DecidablePred blue]
    (k : ℕ) (test : ∀ x ∈ A, ∀ y ∈ A, 0 < w x y → blue x ∨ blue y)
    (left : mass w (A.filter blue) (A.filter blue) = 2*k) :
    1 ≤ boundary w V A := by
  classical
  let B := A.filter blue
  let C := A.filter (fun x => ¬ blue x)
  apply f.bip a odd (show B ⊆ A from filter_subset _ _) (show C ⊆ A from filter_subset _ _)
    (by ext; simp [B,C]; tauto) (by simp [B,C,disjoint_left]; tauto) k (left)
  apply sum_eq_zero
  intro x hx
  apply sum_eq_zero
  intro y hy
  obtain ⟨i,l⟩ := mem_filter.mp hx
  obtain ⟨j,m⟩ := mem_filter.mp hy
  exact le_antisymm (le_of_not_gt fun h => (test x i y j h).elim l m) (f.nn _ (a i) _ (a j))

theorem fixed (h : Atom w V A) (f : Flow w V)
    (p : α → α) (inv : Function.Involutive p)
    (pres : ∀ x ∈ V, p x ∈ V)
    (auto : ∀ x ∈ V, ∀ y ∈ V, w (p x) (p y) = w x y)
    {z} (hz : z ∈ A) (fix : p z = z) : ∀ x ∈ A, p x ∈ A := by
  have sub : A.image p ⊆ V := by
    intro y i
    obtain ⟨x,j,rfl⟩ := mem_image.mp i
    exact pres _ (h.1 j)
  have eq : V \ A.image p = (V \ A).image p := by
    ext y
    simp only [mem_sdiff,mem_image]
    constructor
    · rintro ⟨i,j⟩
      exact ⟨p y,⟨pres _ i,fun k => j ⟨_,k,inv y⟩⟩,inv y⟩
    · rintro ⟨x,⟨i,j⟩,rfl⟩
      exact ⟨pres _ i,fun ⟨_,k,l⟩ => j (inv.injective l ▸ k)⟩
  have e : boundary w V (A.image p) = boundary w V A := by
    unfold boundary mass
    rw [eq,sum_image inv.injective.injOn]
    apply sum_congr rfl
    intro x i
    rw [sum_image inv.injective.injOn]
    exact sum_congr rfl fun y j => auto x (h.1 i) y (mem_sdiff.mp j).1
  have ab := h.block f sub (card_image_of_injective _ inv.injective) e
    ⟨z,mem_inter.mpr ⟨hz,mem_image.mpr ⟨z,hz,fix⟩⟩⟩
  intro x hx
  exact ab.symm ▸ (mem_image_of_mem p hx : p x ∈ A.image p)
end Splits
