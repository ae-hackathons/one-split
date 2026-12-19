import Stumps
namespace Splits
open Finset
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]
noncomputable section

def before (f : I → ℝ) (x y : I) := f x < f y ∨
    f x = f y ∧ Fintype.equivFin I x < Fintype.equivFin I y

def rank (f : I → ℝ) (x : I) : ℝ := ((univ.filter fun y => before f y x).card : ℝ)

omit [DecidableEq I] in
theorem increase {f : I → ℝ} {x y} (h : before f x y) : rank f x < rank f y := by
  apply Nat.cast_lt.mpr
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨a,b⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨a,?_⟩
    rcases b with l|⟨l,p⟩ <;> rcases h with r|⟨r,q⟩
    · exact Or.inl (lt_trans l r)
    · exact Or.inl (l.trans_eq r)
    · exact Or.inl (l.trans_lt r)
    · exact Or.inr ⟨l.trans r,lt_trans p q⟩
  intro e
  have a := (mem_filter.mp (e (mem_filter.mpr ⟨mem_univ x,h⟩))).2
  simp [before] at a

omit [DecidableEq I] in
theorem ranked (f : I → ℝ) : Function.Injective (rank f) := by
  intro x y h
  rcases lt_trichotomy (f x) (f y) with l|l|l
  · exact absurd h (ne_of_lt (increase (Or.inl l)))
  · rcases lt_trichotomy (Fintype.equivFin I x) (Fintype.equivFin I y) with r|r|r
    · exact absurd h (ne_of_lt (increase (Or.inr ⟨l,r⟩)))
    · exact (Fintype.equivFin I).injective r
    exact absurd h.symm (ne_of_lt (increase (Or.inr ⟨l.symm,r⟩)))
  exact absurd h.symm (ne_of_lt (increase (Or.inl l)))


theorem exactColumns (m : 2 ≤ num I) (a : I) (d : ℕ) :
    IsGreatest {n | ∃ X : Fin d → I → ℝ, (∀ j, Function.Injective (X j)) ∧
      partitions (univ.image X) a = n} (bound (num I) d) := by
  have max := stump_exact m a d
  have ub (X : Fin d → I → ℝ) : partitions (univ.image X) a ≤ bound (num I) d :=
    max.2 ⟨_,card_image_le.trans (by simp),rfl⟩
  constructor
  · obtain ⟨P,b,e⟩ := max.1
    have l : Fintype.card ↥P ≤ d := by simpa using b
    let j := fun x : ↥P => Fin.castLE l (Fintype.equivFin ↥P x)
    have inj : Function.Injective j := by
      intro x y eq
      exact (Fintype.equivFin ↥P).injective (Fin.ext (congrArg (@Fin.val d) eq))
    let Y := Function.extend j Subtype.val (fun _ _ => (0:ℝ))
    let X := fun i => rank (Y i)
    refine ⟨X,fun _ => ranked _,le_antisymm (ub X) ?_⟩
    rw [← e]
    apply card_le_card
    intro s hs
    obtain ⟨c,g⟩ := mem_filter.mp hs
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp c
    obtain ⟨u,f,hf,t⟩ := side.mp h
    have q : rank f ∈ univ.image X := by
      refine mem_image.mpr ⟨j ⟨f,hf⟩,mem_univ _,?_⟩
      unfold X Y
      rw [inj.extend_apply]
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,side.mpr ⟨u,_,q,?_⟩⟩,g⟩
    exact t.imp (fun p x hx y hy => increase (Or.inl (p x hx y hy)))
      (fun p x hx y hy => increase (Or.inl (p x hx y hy)))
  rintro n ⟨X,_,rfl⟩
  exact ub X

#print axioms exactColumns
#print axioms threshold
end
end Splits
