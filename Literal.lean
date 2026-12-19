import Indexed
/- Audit the statement against Definition 6 and Theorem 7 of arXiv:2210.10781.
   Work with distinct actual rows, real thresholds, and unordered pairs of blocks.
   No restriction on ties within a feature, no choice of polarities in the count. -/
namespace Splits.Audit
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}

def left (X : I → Fin d → ℝ) (j : Fin d) (t : ℝ) :=
  univ.filter fun x => X x j ≤ t

def pairs (X : I → Fin d → ℝ) : Finset (Finset (Finset I)) :=
  univ.filter fun p => ∃ (j : Fin d) (t : ℝ),
    (left X j t).Nonempty ∧ (left X j t)ᶜ.Nonempty ∧ p = {left X j t,(left X j t)ᶜ}

def cols (X : I → Fin d → ℝ) := univ.image fun j => fun x => X x j

theorem memCuts {X : I → Fin d → ℝ} {s : Finset I} :
    s ∈ cuts (cols X) ↔ s.Nonempty ∧ sᶜ.Nonempty ∧
      ∃ (j : Fin d) (t : ℝ), s = left X j t ∨ sᶜ = left X j t := by
  have low (u : Finset I) (hu : u.Nonempty) (j : Fin d) :
      Low (fun x => X x j) u ↔ ∃ t, u = left X j t := by
    rw [threshold hu]
    simp only [left,Finset.ext_iff,mem_filter,mem_univ,true_and]
  have high (j : Fin d) : High (fun x => X x j) s ↔ Low (fun x => X x j) sᶜ := by
    simp only [High,Low,mem_compl,not_not]
    exact ⟨fun h x hx y hy => h y hy x hx, fun h x hx y hy => h y hy x hx⟩
  constructor
  · intro h
    obtain ⟨i,hi,hs⟩ := mem_biUnion.mp h
    obtain ⟨l,r⟩ := mem_Icc.mp hi
    obtain ⟨c,f,hf,o⟩ := side.mp hs
    obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    have a : s.Nonempty := card_pos.mp (by omega)
    have b : sᶜ.Nonempty := card_pos.mp (by rw [card_compl]; unfold num at *; omega)
    refine ⟨a,b,j,?_⟩
    rcases o with z|z
    · obtain ⟨t,e⟩ := (low _ a j).mp z
      exact ⟨t,Or.inl e⟩
    obtain ⟨t,e⟩ := (low _ b j).mp ((high j).mp z)
    exact ⟨t,Or.inr e⟩
  rintro ⟨a,b,j,t,o⟩
  have v := card_pos.mpr b
  rw [card_compl] at v
  refine mem_biUnion.mpr ⟨s.card,mem_Icc.mpr ⟨card_pos.mpr a,by unfold num; omega⟩,
    side.mpr ⟨rfl,_,mem_image_of_mem (fun j x => X x j) (mem_univ j),?_⟩⟩
  exact o.imp (fun e => (low _ a j).mpr ⟨t,e⟩)
    (fun e => (high j).mpr ((low _ b j).mpr ⟨t,e⟩))

theorem agreement (X : I → Fin d → ℝ) (a : I) :
    partitions (cols X) a = (pairs X).card := by
  apply card_bij (fun s _ => ({s,sᶜ} : Finset (Finset I)))
  · intro s h
    obtain ⟨l,r,j,t,o⟩ := memCuts.mp (mem_filter.mp h).1
    refine mem_filter.mpr ⟨mem_univ _,j,t,?_⟩
    rcases o with e|e
    · rw [← e]; exact ⟨l,r,rfl⟩
    rw [← e,compl_compl]
    exact ⟨r,l,pair_comm _ _⟩
  · intro s h t g e
    have i : s ∈ ({t,tᶜ} : Finset (Finset I)) := e ▸ mem_insert_self _ _
    rcases mem_insert.mp i with q|q
    · exact q
    have m := (mem_filter.mp h).2
    rw [mem_singleton.mp q] at m
    exact (mem_compl.mp m (mem_filter.mp g).2).elim
  intro p hp
  obtain ⟨j,t,l,r,rfl⟩ := (mem_filter.mp hp).2
  by_cases h : a ∈ left X j t
  · exact ⟨_,mem_filter.mpr ⟨memCuts.mpr ⟨l,r,j,t,Or.inl rfl⟩,h⟩,rfl⟩
  refine ⟨(left X j t)ᶜ,mem_filter.mpr ⟨memCuts.mpr ⟨r,by simpa,j,t,Or.inr (compl_compl _)⟩,
    mem_compl.mpr h⟩,?_⟩
  rw [compl_compl,pair_comm]

theorem exactPairs (m : 2 ≤ num I) (d : ℕ) (hd : 0 < d) :
    IsGreatest {n | ∃ X : I → Fin d → ℝ, Function.Injective X ∧ (pairs X).card = n}
      (bound (num I) d) := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I from lt_of_lt_of_le (by decide) m)
  constructor
  · obtain ⟨Y,inj,e⟩ := (exactColumns m a d).1
    refine ⟨fun i j => Y j i,fun x y h => inj ⟨0,hd⟩ (congrFun h _),?_⟩
    rw [← agreement _ a]
    exact e
  rintro n ⟨X,_,rfl⟩
  rw [← agreement _ a]
  exact (stump_exact m a d).2 ⟨cols X,card_image_le.trans (by simp),rfl⟩
#print axioms exactPairs

-- Avoid natural-division rounding. Include the one-example case.
theorem twiceExact (m d : ℕ) (hm : 0 < m) (hd : 0 < d) :
    IsGreatest {n | ∃ X : Fin m → Fin d → ℝ, Function.Injective X ∧
      2 * (pairs X).card = n}
      (∑ i ∈ Icc 1 (m-1), min (2*d) (m.choose i)) := by
  have sz : num (Fin m) = m := Fintype.card_fin m
  by_cases small : m = 1
  · subst m
    have empty (X : Fin 1 → Fin d → ℝ) : (pairs X).card = 0 := by
      rw [← agreement X 0]
      simp [partitions,cuts,sz]
    constructor
    · exact ⟨fun _ _ => 0,fun _ _ _ => Subsingleton.elim _ _,by simp [empty]⟩
    rintro n ⟨X,_,rfl⟩
    simp [empty]
  have h : 2 ≤ num (Fin m) := by omega
  obtain ⟨P,_,eq⟩ := attained h d
  have u := count P ⟨0,hm⟩
  rw [sum_congr rfl (fun i hi =>
    eq i (le_trans (mem_Icc.mp hi).2 (Nat.sub_le _ _))),sz] at u
  have z : 2 * bound (num (Fin m)) d = ∑ i ∈ Icc 1 (m-1), min (2*d) (m.choose i) := by
    rw [sz,bound,← u]; omega
  have e := exactPairs h d hd
  rw [← z]
  constructor
  · obtain ⟨X,i,j⟩ := e.1
    exact ⟨X,i,by rw [j]⟩
  rintro n ⟨X,i,rfl⟩
  exact Nat.mul_le_mul_left 2 (e.2 ⟨X,i,rfl⟩)
#print axioms twiceExact
end
end Splits.Audit
