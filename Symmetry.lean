import Layers
import Mathlib.GroupTheory.Perm.Basic
namespace Splits.Layers
open Finset
variable {X : Type} [DecidableEq X] {L : Layers X} {A : Finset (Bool × X)}

theorem pure (tr : L.Trans) (h : Atom L.w L.nodes A)
    (closed : (∀ x ∈ L.slice L.r, outer x ∈ A) ∨ (∀ x ∈ L.slice L.r, outer x ∉ A)) :
    1 ≤ boundary L.w L.nodes A := by
  have test (x) (hx : x ∈ A) (y) (hy : y ∈ A) (e : 0 < L.w x y) :
      x.1 = true ∨ y.1 = true := by
    rcases x with ⟨_|_,x⟩ <;> rcases y with ⟨_|_,y⟩ <;> simp_all only [w,lt_self_iff_false,
      Bool.false_eq_true,or_true,true_or]
  let B := A.filter (fun u => u.1 = true)
  have form (x) (i : x ∈ B) : ∃ a ∈ L.O, x = outer a := by
    obtain ⟨j,k⟩ := mem_filter.mp i
    rcases x with ⟨b,x⟩
    change b = true at k
    subst b
    exact ⟨x,L.os.mp (h.1 j),rfl⟩
  rcases closed with all|none
  · apply color (L.FlowOf tr) h.1 h.2.1 (fun x => x.1 = true) L.d test
    have sub : (L.slice L.r).image outer ⊆ B := by
      intro u i
      obtain ⟨x,j,rfl⟩ := mem_image.mp i
      exact mem_filter.mpr ⟨all _ j,rfl⟩
    unfold mass
    rw [← sum_subset sub (by
      intro x i n
      obtain ⟨a,v,rfl⟩ := form x i
      have ne : L.lev a ≠ L.r := fun e => n (mem_image_of_mem _ (mem_filter.mpr ⟨v,e⟩))
      apply sum_eq_zero
      intro y j
      obtain ⟨b,_,rfl⟩ := form y j
      simp [outer,w,ne])]
    rw [sum_image (by intro x _ y _ e; exact congrArg Prod.snd e)]
    have row (x) (i : x ∈ L.slice L.r) : ∑ y ∈ B, L.w (outer x) y = L.density L.r := by
      obtain ⟨v,t⟩ := mem_filter.mp i
      have sub' : (L.next x).image outer ⊆ B := by
        apply Subset.trans _ sub
        apply image_mono
        intro y j
        obtain ⟨u,e⟩ := L.step _ v _ j
        exact mem_filter.mpr ⟨u,by omega⟩
      rw [← sum_subset sub' (by
        intro y j n
        obtain ⟨b,_,rfl⟩ := form y j
        have nb : b ∉ L.next x := fun q => n (mem_image_of_mem _ q)
        simp [w,outer,arc,t,nb])]
      rw [sum_image (by intro a _ b _ e; exact congrArg Prod.snd e)]
      simp only [w,outer,if_pos t]
      rw [L.send v (Subset.rfl),t]
    rw [sum_congr rfl row,sum_const,nsmul_eq_mul]
    exact L.den (card_pos.mp (lt_of_lt_of_le (by have := L.pos; omega : 0 < 2*L.d)
      (L.sizes _ L.lt.le le_rfl)))
  · apply color (L.FlowOf tr) h.1 h.2.1 (fun x => x.1 = true) 0 test
    simp only [Nat.cast_zero,mul_zero]
    apply sum_eq_zero
    intro x i
    apply sum_eq_zero
    intro y j
    obtain ⟨vx,bx⟩ := mem_filter.mp i
    obtain ⟨vy,by'⟩ := mem_filter.mp j
    obtain ⟨a,v,rfl⟩ := form x (mem_filter.mpr ⟨vx,bx⟩)
    obtain ⟨b,_,rfl⟩ := form y (mem_filter.mpr ⟨vy,by'⟩)
    have ne : L.lev a ≠ L.r := fun e => none a (mem_filter.mpr ⟨v,e⟩) vx
    simp [w,outer,ne]

theorem twisted (tr : L.Trans) (h : Atom L.w L.nodes A) (bit : X → Prop)
    (same : ∀ x y, outer x ∈ A → inside y ∈ A → L.Link (outer x) (inside y) → (bit x ↔ bit y))
    (opp : ∀ x y, outer x ∈ A → outer y ∈ A → L.Link (outer x) (outer y) → (bit x ↔ ¬ bit y)) :
    1 ≤ boundary L.w L.nodes A := by
  classical
  let blue : Bool × X → Prop := fun u => (u.1 = true ↔ bit u.2)
  have f := L.FlowOf tr
  have split (u) (i : u ∈ A) (v) (j : v ∈ A) (e : 0 < L.w u v) :
      blue u ↔ ¬blue v := by
    have uv : L.Link u v := ⟨h.1 i,h.1 j,e⟩
    have vu : L.Link v u := ⟨h.1 j,h.1 i,by rw [f.sym _ (h.1 j) _ (h.1 i)]; exact e⟩
    rcases u with ⟨_|_,x⟩ <;> rcases v with ⟨_|_,y⟩ <;> simp [blue]
    · exact False.elim (lt_irrefl _ e)
    · exact not_congr (same y x j i vu).symm
    · exact same x y i j uv
    · exact opp x y i j uv
  apply color f h.1 h.2.1 blue 0
  · intro x i y j e
    have := split x i y j e
    tauto
  simp only [Nat.cast_zero,mul_zero]
  apply sum_eq_zero
  intro x i
  apply sum_eq_zero
  intro y j
  obtain ⟨a,b⟩ := mem_filter.mp i
  obtain ⟨c,d⟩ := mem_filter.mp j
  exact le_antisymm (le_of_not_gt fun e => (split _ a _ c e).mp b d) (f.nn _ (h.1 a) _ (h.1 c))

structure Bags (L : Layers X) (I : Type) [DecidableEq I] where
  bag : X → Finset I
  nested : ∀ x ∈ L.O, ∀ y ∈ L.next x, L.lev x < L.r → bag x ⊆ bag y
  dis : ∀ x ∈ L.O, ∀ y ∈ L.next x, L.lev x = L.r → Disjoint (bag x) (bag y)
  move : ∀ i j : I, ∃ p, L.Auto p ∧
    (∀ x ∈ L.O, (i ∈ bag x ↔ j ∈ bag x) → p x = x) ∧
    (∀ x ∈ L.O, ∀ z, z ∈ bag (p x) ↔ Equiv.swap i j z ∈ bag x)
  full : ∀ x ∈ L.slice L.r, ∀ y ∈ L.slice L.r,
    (bag x).card = (bag y).card ∧ (bag x = bag y → x = y)

variable {I : Type} [DecidableEq I]

theorem exists_cross (tr : L.Trans) (b : Bags L I) (h : Atom L.w L.nodes A)
    (x) (hx : x ∈ L.slice L.r) (ix : outer x ∈ A)
    (y) (hy : y ∈ L.slice L.r) (iy : outer y ∉ A) :
    ∃ i j : I, ∀ z ∈ A, ¬(i ∈ b.bag z.2 ↔ j ∈ b.bag z.2) := by
  classical
  let S := (L.slice L.r).filter fun z => outer z ∈ A
  obtain ⟨v,hv,min⟩ := S.exists_min_image (fun z => (b.bag z \ b.bag y).card)
    ⟨x,mem_filter.mpr ⟨hx,ix⟩⟩
  obtain ⟨av,u⟩ := mem_filter.mp hv
  obtain ⟨eq,inj⟩ := b.full v av y hy
  have ne : b.bag v ≠ b.bag y := fun e => iy ((inj e) ▸ u)
  obtain ⟨i,hi,ni⟩ := not_subset.mp (show ¬b.bag v ⊆ b.bag y from fun s =>
    ne (eq_of_subset_of_card_le s eq.ge))
  obtain ⟨j,hj,nj⟩ := not_subset.mp (show ¬b.bag y ⊆ b.bag v from fun s =>
    ne (eq_of_subset_of_card_le s eq.le).symm)
  obtain ⟨p,a,fix,act⟩ := b.move i j
  refine ⟨i,j,?_⟩
  intro z hz sep
  have iv := (mem_filter.mp av).1
  have pv : p v ∈ L.slice L.r :=
    mem_filter.mpr ⟨a.keep _ iv,(a.level _ iv).trans (mem_filter.mp av).2⟩
  have lt : b.bag (p v) \ b.bag y ⊂ b.bag v \ b.bag y := by
    constructor
    · intro k l
      obtain ⟨r,n⟩ := mem_sdiff.mp l
      rw [act v iv] at r
      have ki : k ≠ i := by rintro rfl; simp [nj] at r
      have kj : k ≠ j := by rintro rfl; contradiction
      rw [Equiv.swap_apply_of_ne_of_ne ki kj] at r
      exact mem_sdiff.mpr ⟨r,n⟩
    · intro l
      have r := (mem_sdiff.mp (l (mem_sdiff.mpr ⟨hi,ni⟩))).1
      rw [act v iv,Equiv.swap_apply_left] at r
      contradiction
  have m := card_lt_card lt
  have := min (p v) (mem_filter.mpr ⟨pv,by
    have zi := L.node (h.1 hz)
    exact fixed h (L.FlowOf tr) (lift p) (by rintro ⟨_,w⟩; simp [lift,a.inv w])
      a.nodes a.weight hz (by simp [lift,fix _ zi sep]) _ u⟩)
  omega

theorem paired (tr : L.Trans) (b : Bags L I) : Mate L.Link L.nodes := by
  apply (L.FlowOf tr).matching
  intro U u o
  obtain ⟨A,h,le⟩ := atom_exists L.w u o
  refine le_trans ?_ le
  by_cases cl : (∀ x ∈ L.slice L.r, outer x ∈ A) ∨ (∀ x ∈ L.slice L.r, outer x ∉ A)
  · exact pure tr h cl
  push_neg at cl
  obtain ⟨⟨y,hy,iy⟩,x,hx,ix⟩ := cl
  obtain ⟨i,j,sep⟩ := exists_cross tr b h x hx ix y hy iy
  apply twisted tr h (fun z => i ∈ b.bag z)
  · intro x y a c e
    have h1 : ¬(i ∈ b.bag x ↔ j ∈ b.bag x) := sep _ a
    have h2 : ¬(i ∈ b.bag y ↔ j ∈ b.bag y) := sep _ c
    rcases L.cross_link e with rfl|⟨l,n,_⟩
    · rfl
    have s := b.nested _ (L.os.mp e.1) _ n l
    have s1 := @s i
    have s2 := @s j
    tauto
  · intro x y a c e
    have h1 : ¬(i ∈ b.bag x ↔ j ∈ b.bag x) := sep _ a
    have h2 : ¬(i ∈ b.bag y ↔ j ∈ b.bag y) := sep _ c
    obtain ⟨l,n,_⟩ := L.top_link e
    have d := disjoint_left.mp (b.dis _ (L.os.mp e.1) _ n l)
    have s1 := @d i
    have s2 := @d j
    tauto

end Splits.Layers
