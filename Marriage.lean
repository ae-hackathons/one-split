import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Splits
open Finset
variable {α : Type} [DecidableEq α] {R : α → α → Prop}
  {V D A B : Finset α} {F : Finset (Finset α)}

def Mate (R : α → α → Prop) (V : Finset α) :=
  ∃ p : α → α, ∀ x ∈ V, p x ∈ V ∧ R x (p x) ∧ p (p x) = x

omit [DecidableEq α] in theorem Mate.empty : Mate R ∅ := ⟨id,by simp⟩

theorem Mate.join (a : Mate R A) (b : Mate R B) (d : Disjoint A B) :
    Mate R (A ∪ B) := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,g⟩ := b
  refine ⟨fun x => if x ∈ A then p x else q x,?_⟩
  intro x hx
  by_cases l : x ∈ A
  · obtain ⟨i,j,k⟩ := h x l
    simp only [if_pos l,if_pos i]
    exact ⟨mem_union_left _ i,j,k⟩
  · obtain ⟨i,j,k⟩ := g x ((mem_union.mp hx).resolve_left l)
    simp only [if_neg l,if_neg (disjoint_left.mp d.symm i)]
    exact ⟨mem_union_right _ i,j,k⟩

structure Pack (R : α → α → Prop) (V D : Finset α) (F : Finset (Finset α)) : Prop where
  del : D ⊆ V
  sub : ∀ a ∈ F, a ⊆ V \ D
  odd : ∀ a ∈ F, a.card % 2 = 1
  sep : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint a b
  closed : ∀ a ∈ F, ∀ x ∈ a, ∀ y ∈ V, R x y → y ∈ a ∨ y ∈ D

def OK (R : α → α → Prop) (V : Finset α) :=
  ∀ D F, Pack R V D F → F.card ≤ D.card

theorem Pack.ne (h : Pack R V D F) (ha : A ∈ F) : A.Nonempty := by
  have := h.odd A ha
  exact card_pos.mp (by omega)

theorem Pack.reduce (h : Pack R V D F) {G : Finset (Finset α)} (sub : G ⊆ F)
    {E : Finset α} (ed : E ⊆ D)
    (edge : ∀ a ∈ G, ∀ x ∈ a, ∀ y ∈ D, R x y → y ∈ E) :
    Pack R V E G where
  del := ed.trans h.del
  sub a ha x hx := by
    obtain ⟨v,d⟩ := mem_sdiff.mp (h.sub a (sub ha) hx)
    exact mem_sdiff.mpr ⟨v,fun i => d (ed i)⟩
  odd a ha := h.odd a (sub ha)
  sep a ha b hb := h.sep a (sub ha) b (sub hb)
  closed a ha x hx y hy r := (h.closed a (sub ha) x hx y hy r).imp_right
    (fun d => edge a ha x hx y d r)

theorem Pack.select (h : Pack R V D F) (ok : OK R V) (eq : F.card = D.card) :
    ∃ f : F → α, Function.Injective f ∧ (∀ a, f a ∈ D ∧ ∃ x ∈ a.val, R x (f a)) ∧
      univ.image f = D := by
  classical
  let t : F → Finset α := fun a => D.filter (fun y => ∃ x ∈ a.val, R x y)
  have hall (s : Finset F) : s.card ≤ (s.biUnion t).card := by
    rw [← card_image_of_injective s (Subtype.val_injective : Function.Injective (fun i : F => i.val))]
    apply ok
    apply h.reduce
    · exact fun a ha => by obtain ⟨i,_,rfl⟩ := mem_image.mp ha; exact i.property
    · intro y hy
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
      exact (mem_filter.mp hi).1
    · intro a ha x hx y hy r
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hy,x,hx,r⟩⟩
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  refine ⟨f,inj,fun a => mem_filter.mp (mem a),?_⟩
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp (mem a)).1
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,eq]

def Tight (R : α → α → Prop) (V D : Finset α) (F : Finset (Finset α)) :=
  Pack R V D F ∧ F.card = D.card ∧
    ∀ E G, Pack R V E G → G.card = E.card → E.card ≤ D.card

theorem best (R : α → α → Prop) (V : Finset α) : ∃ D F, Tight R V D F := by
  classical
  let u := V.powerset.filter (fun d => ∃ f, Pack R V d f ∧ f.card = d.card)
  have ne : u.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨by simp,∅,?_,rfl⟩⟩
    constructor <;> simp
  obtain ⟨D,h,m⟩ := exists_max_image u card ne
  obtain ⟨F,p,e⟩ := (mem_filter.mp h).2
  exact ⟨D,F,p,e,fun E G a b => m E (mem_filter.mpr ⟨mem_powerset.mpr a.del,G,a,b⟩)⟩

theorem Pack.combine (p : Pack R V D F) {E W : Finset α} {G : Finset (Finset α)}
    (q : Pack R W E G) (sub : W ⊆ V) (wd : Disjoint W D)
    (apart : ∀ a ∈ F, Disjoint a W)
    (closed : ∀ x ∈ W, ∀ y ∈ V, R x y → y ∈ W ∨ y ∈ D) :
    Pack R V (D ∪ E) (F ∪ G) ∧ Disjoint F G := by
  have dis (a) (ha : a ∈ F) (b) (hb : b ∈ G) : Disjoint a b :=
    disjoint_left.mpr (fun _ hx hy =>
      disjoint_left.mp (apart a ha) hx (mem_sdiff.mp (q.sub _ hb hy)).1)
  constructor
  · refine ⟨union_subset p.del (q.del.trans sub),?_,?_,?_,?_⟩
    · intro a ha x hx
      rcases mem_union.mp ha with h|h
      · obtain ⟨v,d⟩ := mem_sdiff.mp (p.sub _ h hx)
        exact mem_sdiff.mpr ⟨v,fun he => (mem_union.mp he).elim d
          (fun l => disjoint_left.mp (apart a h) hx (q.del l))⟩
      · obtain ⟨v,d⟩ := mem_sdiff.mp (q.sub _ h hx)
        -- The inner region must avoid the old deletions.
        exact mem_sdiff.mpr ⟨sub v,fun he => (mem_union.mp he).elim
          (disjoint_left.mp wd v) d⟩
    · intro a ha
      exact (mem_union.mp ha).elim (p.odd a) (q.odd a)
    · intro a ha b hb n
      rcases mem_union.mp ha with h|h <;> rcases mem_union.mp hb with g|g
      · exact p.sep _ h _ g n
      · exact dis a h b g
      · exact (dis b g a h).symm
      · exact q.sep _ h _ g n
    · intro a ha x hx y hy r
      rcases mem_union.mp ha with h|h
      · exact (p.closed _ h _ hx _ hy r).imp_right (mem_union_left _)
      · rcases closed x (mem_sdiff.mp (q.sub _ h hx)).1 y hy r with l|l
        · exact (q.closed _ h _ hx _ l r).imp_right (mem_union_right _)
        · exact Or.inr (mem_union_left _ l)
  · apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨x,hx⟩ := q.ne hb
    exact disjoint_left.mp (dis _ ha _ hb) hx hx

theorem Tight.full (h : Tight R V D F) (ok : OK R V) (sym : Symmetric R) :
    ∀ x ∈ V, x ∈ D ∨ ∃ a ∈ F, x ∈ a := by
  classical
  let W := V \ (D ∪ F.biUnion id)
  have sub : W ⊆ V := sdiff_subset
  have wd : Disjoint W D := disjoint_left.mpr (fun _ hx hy =>
    (mem_sdiff.mp hx).2 (mem_union_left _ hy))
  have apart (a) (ha : a ∈ F) : Disjoint a W :=
    disjoint_left.mpr (fun _ hx hy =>
      (mem_sdiff.mp hy).2 (mem_union_right _ (mem_biUnion.mpr ⟨a,ha,hx⟩)))
  have closed : ∀ x ∈ W, ∀ y ∈ V, R x y → y ∈ W ∨ y ∈ D := by
    intro x hx y hy r
    by_cases d : y ∈ D
    · exact Or.inr d
    left
    refine mem_sdiff.mpr ⟨hy,fun he => ?_⟩
    obtain ⟨a,ha,ya⟩ := mem_biUnion.mp ((mem_union.mp he).resolve_left d)
    exact (h.1.closed _ ha _ ya _ (sub hx) (sym r)).elim
      (fun ax => disjoint_left.mp (apart _ ha) ax hx) (disjoint_left.mp wd hx)
  intro x hx
  by_contra! no
  have xw : x ∈ W := by simp [W,hx,no.1]; exact no.2
  let E : Finset α := if W.card % 2 = 1 then ∅ else {x}
  have es : E ⊆ W := by unfold E; split <;> simp [xw]
  have le : E.card ≤ 1 := by unfold E; split <;> simp
  have inner : Pack R W E {W \ E} := by
    refine ⟨es,by simp,?_,by simp,?_⟩
    · simp only [mem_singleton,forall_eq,card_sdiff es]
      have := card_pos.mpr (show W.Nonempty from ⟨x,xw⟩)
      unfold E
      split <;> simp only [card_empty,card_singleton] <;> omega
    · simp only [mem_singleton,forall_eq]
      intro a _ y hy _
      by_cases l : y ∈ E
      · exact Or.inr l
      exact Or.inl (mem_sdiff.mpr ⟨hy,l⟩)
  obtain ⟨p,d⟩ := h.1.combine inner sub wd apart closed
  have eq := card_union_of_disjoint d
  rw [card_singleton,h.2.1] at eq
  have eq2 := card_union_of_disjoint (Disjoint.mono_right es wd.symm)
  have l := ok _ _ p
  have := h.2.2 _ _ p (by omega)
  omega

theorem Pack.plus (p : Pack R V D F) (sym : Symmetric R)
    (even : V.card % 2 = 0) (gap : D.card = F.card + 1) :
    ∃ G, Pack R V D G ∧ G.card = D.card := by
  let W := V \ (D ∪ F.biUnion id)
  have wd : Disjoint W D := disjoint_left.mpr (fun _ hx hy =>
    (mem_sdiff.mp hx).2 (mem_union_left _ hy))
  have apart (a) (ha : a ∈ F) : Disjoint a W :=
    disjoint_left.mpr (fun _ hx hy =>
      (mem_sdiff.mp hy).2 (mem_union_right _ (mem_biUnion.mpr ⟨a,ha,hx⟩)))
  have closed : ∀ x ∈ W, ∀ y ∈ V, R x y → y ∈ W ∨ y ∈ D := by
    intro x hx y hy r
    by_cases d : y ∈ D
    · exact Or.inr d
    left
    refine mem_sdiff.mpr ⟨hy,fun he => ?_⟩
    obtain ⟨a,ha,ya⟩ := mem_biUnion.mp ((mem_union.mp he).resolve_left d)
    exact (p.closed _ ha _ ya _ (mem_sdiff.mp hx).1 (sym r)).elim
      (fun ax => disjoint_left.mp (apart _ ha) ax hx) (disjoint_left.mp wd hx)
  have ds : Disjoint D (F.biUnion id) := by
    apply disjoint_left.mpr
    intro x h i
    obtain ⟨a,ha,l⟩ := mem_biUnion.mp i
    exact (mem_sdiff.mp (p.sub _ ha l)).2 h
  have sub : D ∪ F.biUnion id ⊆ V := by
    apply union_subset p.del
    intro x i
    obtain ⟨a,ha,l⟩ := mem_biUnion.mp i
    exact (mem_sdiff.mp (p.sub _ ha l)).1
  have parity (G : Finset (Finset α)) (s : G ⊆ F) :
      (G.biUnion id).card % 2 = G.card % 2 := by
    induction G using Finset.induction_on with
    | empty => simp
    | @insert a G n ih =>
      have dis : Disjoint a (G.biUnion id) := by
        apply disjoint_left.mpr
        intro x h i
        obtain ⟨b,hb,l⟩ := mem_biUnion.mp i
        exact disjoint_left.mp (p.sep _ (s (mem_insert_self a G)) _
          (s (mem_insert_of_mem hb)) (by rintro rfl; contradiction)) h l
      rw [biUnion_insert,id_eq,card_union_of_disjoint dis,card_insert_of_not_mem n]
      specialize ih ((subset_insert _ _).trans s)
      have := p.odd _ (s (mem_insert_self a G))
      omega
  have odd : W.card % 2 = 1 := by
    unfold W
    rw [card_sdiff sub]
    have := card_le_card sub
    have := parity F Subset.rfl
    have := card_union_of_disjoint ds
    omega
  have q : Pack R W ∅ {W} := by
    refine ⟨by simp,by simp,by simpa,by simp,?_⟩
    simp only [mem_singleton,forall_eq]
    exact fun _ _ _ i _ => Or.inl i
  obtain ⟨m,d⟩ := p.combine q sdiff_subset wd apart closed
  rw [union_empty] at m
  exact ⟨_,m,by rw [card_union_of_disjoint d,card_singleton,gap]⟩

theorem Tight.inner (sym : Symmetric R) (even : V.card % 2 = 0) (h : Tight R V D F) (ok : OK R V) (ha : A ∈ F) {x} (hx : x ∈ A) :
    OK R (A.erase x) := by
  intro E G q
  have xd : x ∉ D := (mem_sdiff.mp (h.1.sub _ ha hx)).2
  have p : Pack R V (insert x D) (F.erase A) := by
    refine ⟨insert_subset (mem_sdiff.mp (h.1.sub _ ha hx)).1 h.1.del,?_,
      fun a i => h.1.odd a (mem_of_mem_erase i),
      fun a i b j => h.1.sep a (mem_of_mem_erase i) b (mem_of_mem_erase j),?_⟩
    · intro a i y hy
      obtain ⟨n,l⟩ := mem_erase.mp i
      obtain ⟨v,d⟩ := mem_sdiff.mp (h.1.sub _ l hy)
      exact mem_sdiff.mpr ⟨v,fun he => (mem_insert.mp he).elim
        (fun eq => disjoint_left.mp (h.1.sep _ l _ ha n) hy (eq.symm ▸ hx)) d⟩
    · intro a i u hu v hv r
      exact (h.1.closed _ (mem_of_mem_erase i) _ hu _ hv r).imp_right (mem_insert_of_mem)
  have sub : A.erase x ⊆ V := fun _ i =>
    (mem_sdiff.mp (h.1.sub _ ha (mem_of_mem_erase i))).1
  have wd : Disjoint (A.erase x) (insert x D) := by
    apply disjoint_left.mpr
    intro y hy l
    exact (mem_insert.mp l).elim (mem_erase.mp hy).1
      (mem_sdiff.mp (h.1.sub _ ha (mem_of_mem_erase hy))).2
  obtain ⟨m,d⟩ := p.combine q sub wd
    (fun b hb => Disjoint.mono_right (erase_subset _ _)
      (h.1.sep _ (mem_erase.mp hb).2 _ ha (mem_erase.mp hb).1)) (by
      intro a i y hy r
      by_cases e : y = x
      · exact Or.inr (mem_insert.mpr (.inl e))
      exact (h.1.closed _ ha _ (mem_of_mem_erase i) _ hy r).imp
        (fun a => mem_erase.mpr ⟨e,a⟩) mem_insert_of_mem)
  have e1 := card_union_of_disjoint d
  rw [card_erase_of_mem ha,h.2.1] at e1
  have e2 := card_union_of_disjoint (Disjoint.mono_right q.del wd.symm)
  rw [card_insert_of_not_mem xd] at e2
  have l := ok _ _ m
  have v := card_pos.mpr (show F.Nonempty from ⟨A,ha⟩)
  have := h.2.1
  by_contra! big
  have large : ∃ J, Pack R V (insert x D ∪ E) J ∧ J.card = (insert x D ∪ E).card := by
    by_cases l : (F.erase A ∪ G).card = (insert x D ∪ E).card
    · exact ⟨_,m,l⟩
    exact m.plus sym even (by omega)
  obtain ⟨J,j,je⟩ := large
  have := h.2.2 _ _ j je
  omega

theorem assemble {ι : Type} [DecidableEq ι] (s : Finset ι) (t : ι → Finset α)
    (p : ∀ i, Mate R (t i)) (sep : ∀ i j, i ≠ j → Disjoint (t i) (t j)) :
    Mate R (s.biUnion t) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Mate.empty (R:=R))
  | @insert i s hi ih =>
    rw [biUnion_insert]
    apply (p i).join ih
    apply disjoint_left.mpr
    intro a ha h
    obtain ⟨j,hj,l⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (sep i j (by rintro rfl; contradiction)) ha l

theorem marriage (sym : Symmetric R) (ok : OK R V) : Mate R V := by
  classical
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    have even : V.card % 2 = 0 := by
      by_contra ne
      have c : Pack R V ∅ {V} := by
        refine ⟨by simp,by simp,by simp; omega,by simp,?_⟩
        simp only [mem_singleton,forall_eq]
        exact fun _ _ _ i _ => Or.inl i
      have := ok _ _ c
      simp at this
    obtain ⟨D,F,h⟩ := best R V
    obtain ⟨f,inj,mem,onto⟩ := h.1.select ok h.2.1
    let t := fun a : F => insert (f a) a.val
    have dis (a : F) : f a ∉ a.val :=
      fun l => (mem_sdiff.mp (h.1.sub _ a.property l)).2 (mem a).1
    have all (a : F) : Mate R (t a) := by
      obtain ⟨x,hx,r⟩ := (mem a).2
      have lt : a.val.erase x ⊂ V := by
        have ss : a.val ⊆ V := fun _ i => (mem_sdiff.mp (h.1.sub _ a.property i)).1
        exact ⟨(erase_subset _ _).trans ss,fun z => (erase_ssubset hx).2 (ss.trans z)⟩
      have m := ih _ lt (h.inner sym even ok a.property hx)
      have ne : f a ≠ x := by intro he; exact dis a (he.symm ▸ hx)
      have pair : Mate R {f a,x} := by
        refine ⟨fun y => if y = x then f a else x,?_⟩
        intro y hy
        rcases mem_insert.mp hy with rfl|e
        · simp [ne,sym r]
        · obtain rfl := mem_singleton.mp e
          simp [ne,r]
      have e : t a = {f a,x} ∪ a.val.erase x := by
        ext y; simp [t]; by_cases k : y=x <;> simp [k,hx]
      rw [e]
      apply pair.join m
      apply disjoint_left.mpr
      intro y hy l
      rcases mem_insert.mp hy with rfl|e
      · exact dis a (mem_of_mem_erase l)
      exact (mem_erase.mp l).1 (mem_singleton.mp e)
    have sep (a b : F) (ab : a ≠ b) : Disjoint (t a) (t b) := by
      apply disjoint_left.mpr
      intro x i j
      rcases mem_insert.mp i with rfl|l <;> rcases mem_insert.mp j with e|u
      · exact ab (inj e)
      · exact (mem_sdiff.mp (h.1.sub _ b.property u)).2 (mem a).1
      · exact (mem_sdiff.mp (h.1.sub _ a.property l)).2 (e.symm ▸ (mem b).1)
      · exact disjoint_left.mp (h.1.sep _ a.property _ b.property
          (fun e => ab (Subtype.ext e))) l u
    have cov : V = univ.biUnion t := by
      ext x
      constructor
      · intro hx
        rcases h.full ok sym x hx with d|⟨a,i,j⟩
        · rw [← onto] at d
          obtain ⟨a,_,rfl⟩ := mem_image.mp d
          exact mem_biUnion.mpr ⟨a,mem_univ _,mem_insert_self _ _⟩
        · exact mem_biUnion.mpr ⟨⟨a,i⟩,mem_univ _,mem_insert_of_mem j⟩
      · intro hx
        obtain ⟨a,_,i⟩ := mem_biUnion.mp hx
        rcases mem_insert.mp i with rfl|l
        · exact h.1.del (mem a).1
        exact (mem_sdiff.mp (h.1.sub _ a.property l)).1
    rw [cov]
    exact assemble _ _ all sep

end Splits
