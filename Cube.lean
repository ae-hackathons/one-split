import Paths
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Range
open Finset
namespace Splits
open Finset
variable {I : Type} [DecidableEq I] {a b : Finset I}

theorem transport (e : a.card = b.card) :
    ∃ p : I → I, Function.Involutive p ∧ a.image p = b := by
  classical
  let u := a \ b
  let v := b \ a
  have eq : u.card = v.card := by
    have x := card_sdiff_add_card_inter a b
    have y := card_sdiff_add_card_inter b a
    rw [inter_comm] at y
    unfold u v
    omega
  let f := equivOfCardEq eq
  let p := fun x => if h : x ∈ u then (f ⟨x,h⟩).val
    else if j : x ∈ v then (f.symm ⟨x,j⟩).val else x
  have dis : Disjoint u v := by simp [u,v,disjoint_left]; tauto
  have fw (x : u) : p x.val = (f x).val := by simp [p,x.property]
  have bw (y : v) : p y.val = (f.symm y).val := by
    simp [p,disjoint_left.mp dis.symm y.property,y.property]
  have inv : Function.Involutive p := by
    intro x
    by_cases h : x ∈ u
    · rw [fw ⟨x,h⟩,bw,Equiv.symm_apply_apply]
    by_cases j : x ∈ v
    · rw [bw ⟨x,j⟩,fw,Equiv.apply_symm_apply]
    simp [p,h,j]
  refine ⟨p,inv,eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ inv.injective,e])⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  by_cases h : y ∈ u
  · rw [fw ⟨y,h⟩]
    exact (mem_sdiff.mp (f ⟨y,h⟩).property).1
  have j : y ∉ v := fun i => (mem_sdiff.mp i).2 hy
  have k : y ∈ b := by_contra fun n => h (mem_sdiff.mpr ⟨hy,n⟩)
  simpa [p,h,j]

theorem chooseMono {i j n : ℕ} (le : i ≤ j) (hi : j ≤ n/2) :
    n.choose i ≤ n.choose j := by
  induction j,le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

variable [Fintype I]
abbrev num (I : Type) [Fintype I] := Fintype.card I
abbrev mid (I : Type) [Fintype I] := num I / 2
def rankSet (I : Type) [Fintype I] (i : ℕ) := univ.powersetCard i (α:=I)
omit [DecidableEq I] in @[simp] theorem memRank {s : Finset I} {i} : s ∈ rankSet I i ↔ s.card = i := by
  simp [rankSet]
@[simp] theorem sizeRank (I : Type) [Fintype I] (i) :
    (rankSet I i).card = (num I).choose i := by simp [rankSet,num]

structure Config (I : Type) [Fintype I] where
  l : ℕ
  d : ℕ
  pos : 0 < d
  lt : l < mid I
  lo : (num I).choose l ≤ 2*d
  hi : 2*d ≤ (num I).choose (l+1)

abbrev Slot (I : Type) := Finset I × ℕ
def realSlot (s : Finset I) : Slot I := (s,0)
def pad (i : ℕ) : Slot I := (∅,i+1)
namespace Config
variable (c : Config I)
def slots : Finset (Slot I) :=
  (univ.filter (fun s : Finset I => c.l ≤ s.card ∧ s.card ≤ mid I)).image realSlot ∪
  (range (2*c.d - (num I).choose c.l)).image pad
def lev (x : Slot I) := max c.l x.1.card
theorem desc {x : Slot I} : x ∈ c.slots ↔
    (x.2 = 0 ∧ c.l ≤ x.1.card ∧ x.1.card ≤ mid I) ∨
    (x.1 = ∅ ∧ 0 < x.2 ∧ x.2 ≤ 2*c.d - (num I).choose c.l) := by
  rcases x with ⟨s,j⟩
  cases j <;> simp [slots,realSlot,pad,eq_comm,and_comm,and_left_comm,and_assoc,Nat.succ_le_iff]
theorem real {s : Finset I} : realSlot s ∈ c.slots ↔ c.l ≤ s.card ∧ s.card ≤ mid I := by
  simp [desc,realSlot]
theorem bounds {x} (h : x ∈ c.slots) : c.l ≤ c.lev x ∧ c.lev x ≤ mid I := by
  have := c.lt
  unfold lev
  rcases c.desc.mp h with ⟨_,_,_⟩|⟨e,_⟩
  · omega
  rw [e,card_empty]; omega
theorem high {x} (h : x ∈ c.slots) (l : c.l < c.lev x) :
    x = realSlot x.1 ∧ x.1.card = c.lev x := by
  unfold lev at *
  rcases c.desc.mp h with ⟨e,_,_⟩|⟨e,_⟩
  · exact ⟨Prod.ext rfl e,by omega⟩
  rw [e,card_empty] at l; omega

theorem topSize {i} (l : c.l < i) (h : i ≤ mid I) :
    (c.slots.filter (fun x => c.lev x = i)).card = (num I).choose i := by
  have e : c.slots.filter (fun x => c.lev x = i) = (rankSet I i).image realSlot := by
    ext x
    constructor
    · intro m
      obtain ⟨a,b⟩ := mem_filter.mp m
      obtain ⟨r,s⟩ := c.high a (by omega)
      exact mem_image.mpr ⟨_,memRank.mpr (s.trans b),r.symm⟩
    · intro m
      obtain ⟨s,a,rfl⟩ := mem_image.mp m
      have := memRank.mp a
      exact mem_filter.mpr ⟨c.real.mpr (by omega),by simp [lev,realSlot,this,l.le]⟩
  rw [e,card_image_of_injective _ (by intro a b h; exact congrArg Prod.fst h),sizeRank]

theorem bottomSize :
    (c.slots.filter (fun x => c.lev x = c.l)).card = 2*c.d := by
  let D := range (2*c.d - (num I).choose c.l)
  have e : c.slots.filter (fun x => c.lev x = c.l) =
      (rankSet I c.l).image realSlot ∪ D.image pad := by
    ext x
    constructor
    · intro m
      obtain ⟨a,b⟩ := mem_filter.mp m
      unfold lev at b
      rcases c.desc.mp a with ⟨j,k,_⟩|⟨j,k,t⟩
      · exact mem_union_left _ (mem_image.mpr ⟨x.1,memRank.mpr (by omega),Prod.ext rfl j.symm⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨x.2-1,mem_range.mpr (by omega),
          Prod.ext j.symm (by simp [pad];omega)⟩)
    · intro m
      rcases mem_union.mp m with r|r
      · obtain ⟨s,a,rfl⟩ := mem_image.mp r
        have := memRank.mp a
        have := c.lt
        exact mem_filter.mpr ⟨c.real.mpr (by omega),by simp_all [lev,realSlot]⟩
      · obtain ⟨i,a,rfl⟩ := mem_image.mp r
        exact mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ a),by simp [lev,pad]⟩
  have dis : Disjoint ((rankSet I c.l).image realSlot) (D.image pad) := by
    simp [realSlot,pad,disjoint_left]
  rw [e,card_union_of_disjoint dis,card_image_of_injective _
    (by intro a b h; exact congrArg Prod.fst h),card_image_of_injective _
    (by intro a b h; exact Nat.succ.inj (congrArg Prod.snd h)),sizeRank]
  unfold D
  rw [card_range]
  have := c.lo
  omega

def follow (x : Slot I) := c.slots.filter (fun y =>
  c.lev y = min (c.lev x + 1) (mid I) ∧
  (if c.lev x = mid I then Disjoint x.1 y.1 else x.1 ⊆ y.1))

theorem live {x} (hx : x ∈ c.slots) : (c.follow x).Nonempty := by
  have ⟨l,h⟩ := c.bounds hx
  have u := c.lt
  by_cases e : c.lev x = mid I
  · have s := (c.high hx (by omega)).2
    have hi : mid I ≤ (univ \ x.1).card := by
      rw [card_sdiff (subset_univ _),card_univ]
      change mid I ≤ num I - _
      unfold mid at *
      omega
    obtain ⟨y,_,v,r⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) hi
    have d : Disjoint x.1 y := disjoint_left.mpr fun _ i j => (mem_sdiff.mp (v j)).2 i
    refine ⟨realSlot y,mem_filter.mpr ⟨c.real.mpr (by omega),?_,?_⟩⟩
    · simp [lev,realSlot,r,u.le,show x.1.card = mid I by omega]
    · rw [if_pos e]; exact d
  · have a : x.1.card ≤ c.lev x + 1 := by unfold lev; omega
    have b : c.lev x + 1 ≤ (univ : Finset I).card := by
      rw [card_univ]; unfold mid num at *; omega
    obtain ⟨y,v,_,r⟩ := exists_subsuperset_card_eq (subset_univ _) a b
    refine ⟨realSlot y,mem_filter.mpr ⟨c.real.mpr (by omega),?_,?_⟩⟩
    · change max c.l y.card = _
      omega
    · rw [if_neg e]; exact v

def net : Layers (Slot I) where
  O := c.slots
  l := c.l
  r := mid I
  d := c.d
  pos := c.pos
  lev := c.lev
  next := c.follow
  lt := c.lt
  bounds _ h := c.bounds h
  sizes i l h := by
    rcases l.eq_or_lt with e|e
    · rw [← e,c.bottomSize]
    rw [c.topSize e h]
    exact c.hi.trans (chooseMono e h)
  base := c.bottomSize
  live _ h := c.live h
  step _ _ _ h := ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  back x h e y n := by
    obtain ⟨_,r,d⟩ := mem_filter.mp n
    rw [if_pos e] at d
    refine mem_filter.mpr ⟨h,by omega,?_⟩
    rw [if_pos (by omega : c.lev y = mid I)]
    exact d.symm

def rename (p : I → I) (x : Slot I) : Slot I := (x.1.image p,x.2)

theorem automorphism (p : I → I) (inv : Function.Involutive p) :
    c.net.Auto (rename p) := by
  have keep (x) (h : x ∈ c.slots) : rename p x ∈ c.slots := by
    simpa only [desc,rename,card_image_of_injective _ inv.injective,image_eq_empty] using
      (c.desc.mp h)
  have level (x) : c.lev (rename p x) = c.lev x := by simp [lev,rename,
    card_image_of_injective _ inv.injective]
  refine ⟨?_,keep,fun x _ => level x,?_⟩
  · rintro ⟨s,i⟩
    simp [rename,image_image,inv.comp_self]
  intro x _ y hy
  obtain ⟨v,e,t⟩ := mem_filter.mp hy
  apply mem_filter.mpr
  rw [level x,level y]
  refine ⟨keep y v,e,?_⟩
  split_ifs at t ⊢
  · apply disjoint_left.mpr
    intro z a b
    obtain ⟨i,l,rfl⟩ := mem_image.mp a
    obtain ⟨j,m,k⟩ := mem_image.mp b
    exact disjoint_left.mp t l (inv.injective k ▸ m)
  · exact image_mono (f:=p) t

theorem transitive : c.net.Trans := by
  intro x hx y hy e
  obtain ⟨i,a⟩ := mem_filter.mp hx
  obtain ⟨j,b⟩ := mem_filter.mp hy
  obtain ⟨ex,s⟩ := c.high i a
  obtain ⟨ey,t⟩ := c.high j b
  obtain ⟨p,inv,hp⟩ := transport (s.trans (e.trans t.symm))
  exact ⟨_,c.automorphism p inv,Prod.ext hp
    ((congrArg Prod.snd ex).trans (congrArg Prod.snd ey).symm)⟩

def masks : c.net.Bags I where
  bag := Prod.fst
  nested x _ y h l := by
    have t := (mem_filter.mp h).2.2
    change c.lev x < mid I at l
    rw [if_neg (ne_of_lt l)] at t
    exact t
  dis x _ y h e := by
    have t := (mem_filter.mp h).2.2
    change c.lev x = mid I at e
    rw [if_pos e] at t
    exact t
  move i j := by
    let p := Equiv.swap i j
    have inv : Function.Involutive p := by intro z; simp [p]
    have iff (s : Finset I) (z) : z ∈ s.image p ↔ p z ∈ s := by
      exact ⟨fun h => by obtain ⟨x,h,rfl⟩ := mem_image.mp h; rwa [inv x],
        fun h => mem_image.mpr ⟨_,h,inv z⟩⟩
    refine ⟨_,c.automorphism p inv,?_,fun x _ => iff x.1⟩
    intro x _ e
    refine Prod.ext ?_ rfl
    ext z
    change z ∈ x.1.image p ↔ z ∈ x.1
    rw [iff]; unfold p; rw [Equiv.swap_apply_def]
    split_ifs with a b
    · subst z; exact e.symm
    · subst z; exact e
    · rfl
  full x i y j := by
    obtain ⟨u,v⟩ := mem_filter.mp i
    obtain ⟨l,r⟩ := mem_filter.mp j
    change c.lev x = mid I at v
    change c.lev y = mid I at r
    obtain ⟨ex,s⟩ := c.high u (v.symm ▸ c.lt)
    obtain ⟨ey,t⟩ := c.high l (r.symm ▸ c.lt)
    exact ⟨s.trans (v.trans (r.symm.trans t.symm)),fun h =>
      ex.trans ((congrArg realSlot h).trans ey.symm)⟩

theorem existsPaths : ∃ p, c.net.Good p := by
  obtain ⟨p,a⟩ := Layers.paired c.transitive c.masks
  exact ⟨p,a,c.transitive⟩
end Config
end Splits
