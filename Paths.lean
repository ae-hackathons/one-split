import Symmetry

namespace Splits.Layers
open Finset
variable {X : Type} [DecidableEq X] {L : Layers X}

abbrev Partner (X : Type) := Bool × X → Bool × X
structure Good (L : Layers X) (p : Partner X) : Prop where
  m : ∀ u ∈ L.nodes, p u ∈ L.nodes ∧ L.Link u (p u) ∧ p (p u) = u
  tr : L.Trans

variable {p : Partner X}

def free (p : Partner X) (x : X) := p (outer x) ≠ inside x

theorem Good.rev (g : L.Good p) {u} (h : u ∈ L.nodes) :
    L.Link (p u) u := by
  have e := (g.m u h).2.2
  have i := (g.m _ (g.m u h).1).2.1
  rwa [e] at i

theorem Good.baseFree (g : L.Good p) {x} (h : x ∈ L.slice L.l) : free p x := by
  obtain ⟨i,j⟩ := mem_filter.mp h
  intro e
  have a := (g.m _ (L.os.mpr i)).1
  rw [e,L.ins] at a
  have := (mem_filter.mp a).2
  omega

def advance (p : Partner X) (x : X) := (p (outer x)).2

theorem Good.step (g : L.Good p) {x} (i : x ∈ L.O) (a : free p x) (l : L.lev x < L.r) :
    p (outer x) = inside (advance p x) ∧ advance p x ∈ L.next x ∧
    advance p x ∈ L.slice (L.lev x + 1) ∧ free p (advance p x) := by
  obtain ⟨_,e,inv⟩ := g.m _ (L.os.mpr i)
  generalize eq : p (outer x) = v at e inv
  obtain ⟨_|_,y⟩ := v
  · change p (outer x) = inside y at eq
    rcases L.cross_link e with rfl|⟨_,n,t⟩
    · exact False.elim (a eq)
    have ne : y ≠ x := by intro r; subst y; omega
    have f : free p y := by
      intro he
      have b := (g.m _ (L.os.mpr (L.step x i y n).1)).2.2
      rw [he] at b
      change p (inside y) = outer x at inv
      rw [inv] at b
      exact ne (congrArg Prod.snd b.symm)
    have r : advance p x = y := by rw [advance,eq]; rfl
    rw [r]
    exact ⟨rfl,n,mem_filter.mpr ⟨(L.step x i y n).1,t⟩,f⟩
  · have := (L.top_link e).1
    omega

theorem Good.prev (g : L.Good p) {y} (i : y ∈ L.inner) (a : free p y) :
    ∃ x ∈ L.O, free p x ∧ L.lev y = L.lev x+1 ∧ advance p x = y := by
  have e := g.rev (L.ins.mpr i)
  have inv := (g.m _ (L.ins.mpr i)).2.2
  generalize eq : p (inside y) = v at e inv
  obtain ⟨_|_,x⟩ := v
  · exact False.elim (lt_irrefl _ e.2.2)
  · change p (outer x) = inside y at inv
    rcases L.cross_link e with rfl|⟨l,n,t⟩
    · exact False.elim (a inv)
    refine ⟨x,L.os.mp e.1,?_,t,by rw [advance,inv]; rfl⟩
    intro z
    have xy : y=x := congrArg Prod.snd (inv.symm.trans z)
    subst y
    omega

theorem Good.endPair (g : L.Good p) {x} (i : x ∈ L.slice L.r) (a : free p x) :
    p (outer x) = outer (advance p x) ∧ advance p x ∈ L.next x ∧
    advance p x ∈ L.slice L.r ∧ free p (advance p x) ∧ advance p (advance p x) = x := by
  obtain ⟨j,t⟩ := mem_filter.mp i
  obtain ⟨_,e,inv⟩ := g.m _ (L.os.mpr j)
  generalize eq : p (outer x) = v at e inv
  obtain ⟨_|_,y⟩ := v
  · rcases L.cross_link e with rfl|⟨l,_,_⟩
    · exact False.elim (a eq)
    omega
  · obtain ⟨_,n,u⟩ := L.top_link e
    change p (outer x) = outer y at eq
    change p (outer y) = outer x at inv
    have r : advance p x = y := by rw [advance,eq]; rfl
    rw [r]
    exact ⟨rfl,n,mem_filter.mpr ⟨(L.step _ j _ n).1,u⟩,
      by unfold free; rw [inv]; simp [outer,inside],
      by rw [advance,inv]; rfl⟩

abbrev Seeds (L : Layers X) := ↥(L.slice L.l)

def route (L : Layers X) (p : Partner X) (z : L.Seeds) : ℕ → X
  | 0 => z.val
  | i+1 => if L.l ≤ i then advance p (route L p z i) else z.val

omit [DecidableEq X] in theorem start (z : L.Seeds) (p) : L.route p z L.l = z.val := by
  have e (j) (h : j ≤ L.l) : L.route p z j = z.val := by
    cases j with
    | zero => rfl
    | succ i => rw [route,if_neg (by omega)]
  exact e _ le_rfl

theorem Good.spec (g : L.Good p) (i) (lo : L.l ≤ i) (hi : i ≤ L.r) :
    (∀ z, L.route p z i ∈ L.slice i ∧ free p (L.route p z i)) ∧
    Function.Injective (fun z => L.route p z i) ∧
    (∀ x ∈ L.slice i, free p x → ∃ z, L.route p z i = x) := by
  induction i,lo using Nat.le_induction with
  | base =>
    simp only [start]
    exact ⟨fun z => ⟨z.property,g.baseFree z.property⟩,
      Subtype.val_injective,fun x hx _ => ⟨⟨x,hx⟩,rfl⟩⟩
  | succ i l ih =>
    obtain ⟨spec,inj,cov⟩ := ih (by omega)
    have step (z) := g.step (mem_filter.mp (spec z).1).1 (spec z).2
      (show L.lev (L.route p z i) < L.r by rw [(mem_filter.mp (spec z).1).2]; omega)
    simp only [route,if_pos l]
    refine ⟨?_,?_,?_⟩
    · intro z
      have h := (step z).2.2
      rw [(mem_filter.mp (spec z).1).2] at h
      exact h
    · intro x y h
      apply inj
      have eq := (step x).1.trans ((congrArg inside h).trans (step y).1.symm)
      have e := congrArg p eq
      rw [(g.m _ (L.os.mpr (mem_filter.mp (spec x).1).1)).2.2,
        (g.m _ (L.os.mpr (mem_filter.mp (spec y).1).1)).2.2] at e
      exact congrArg Prod.snd e
    · intro y hy f
      obtain ⟨a,b⟩ := mem_filter.mp hy
      obtain ⟨x,hx,u,e,r⟩ := g.prev (mem_filter.mpr ⟨a,by omega⟩) f
      obtain ⟨z,rfl⟩ := cov x (mem_filter.mpr ⟨hx,by omega⟩) u
      exact ⟨z,r⟩

theorem Good.edge (g : L.Good p) (i) (lo : L.l ≤ i) (hi : i < L.r) (z) :
    L.route p z (i+1) ∈ L.next (L.route p z i) := by
  obtain ⟨m,f⟩ := (g.spec i lo hi.le).1 z
  obtain ⟨x,e⟩ := mem_filter.mp m
  rw [route,if_pos lo]
  exact (g.step x f (by omega)).2.1

theorem Good.partner (g : L.Good p) :
    ∃ flip : L.Seeds → L.Seeds, Function.Involutive flip ∧
      ∀ z, L.route p (flip z) L.r ∈ L.next (L.route p z L.r) := by
  obtain ⟨spec,inj,cov⟩ := g.spec L.r L.lt.le le_rfl
  have ep (z) := g.endPair (spec z).1 (spec z).2
  have aux (z) := cov _ (ep z).2.2.1 (ep z).2.2.2.1
  choose flip he using aux
  refine ⟨flip,?_,fun z => by rw [he]; exact (ep z).2.1⟩
  intro z
  apply inj
  simp only [he,(ep z).2.2.2.2]

end Splits.Layers
