import Mathlib.Order.Interval.Finset.Nat
import Chains
import Mathlib.Data.Real.Basic
open Finset
namespace Splits
set_option linter.unusedSectionVars false
variable {I : Type} [DecidableEq I] [Fintype I]
noncomputable section
open scoped Classical

def Low (f : I → ℝ) (s : Finset I) := ∀ x ∈ s, ∀ y ∉ s, f x < f y
def High (f : I → ℝ) (s : Finset I) := ∀ x ∈ s, ∀ y ∉ s, f y < f x

theorem threshold {f : I → ℝ} {s : Finset I} (h : s.Nonempty) :
    Low f s ↔ ∃ t : ℝ, ∀ x, x ∈ s ↔ f x ≤ t := by
  constructor
  · intro l
    obtain ⟨x,hx,e⟩ := exists_max_image s f h
    exact ⟨f x,fun y => ⟨e y,fun q => by_contra fun n => not_le_of_gt (l x hx y n) q⟩⟩
  rintro ⟨t,e⟩ x hx y hy
  exact lt_of_le_of_lt ((e x).mp hx) (lt_of_not_ge (mt (e y).mpr hy))

def marks (a : Half I) (x : I) := (range (mid I+1)).filter fun j => x ∈ a j
def score (f : Feature I) (x : I) : ℝ := ((marks f.2 x).card : ℝ) - (marks f.1 x).card

theorem nestUp {a : Half I} (h : Chain a) {i j} (l : i ≤ j) (u : j ≤ mid I) :
    a i ⊆ a j := by
  induction j, l using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.2 j u)

theorem separate {a b : Half I} (ha : Chain a) (hb : Chain b)
    (dis : Disjoint (a (mid I)) (b (mid I))) {i} (hi : i ≤ mid I)
    {x y} (hx : x ∈ a i) (hy : y ∉ a i) :
    (marks a y).card < (marks a x).card ∧ (marks b x).card = 0 := by
  constructor
  · apply card_lt_card
    constructor
    · intro j hj
      obtain ⟨r,m⟩ := mem_filter.mp hj
      have l : i ≤ j := le_of_not_gt fun t => hy (nestUp ha t.le hi m)
      exact mem_filter.mpr ⟨r,nestUp ha l (Nat.le_of_lt_succ (mem_range.mp r)) hx⟩
    exact fun r => hy (mem_filter.mp (r (mem_filter.mpr ⟨mem_range.mpr (by omega),hx⟩))).2
  apply card_eq_zero.mpr
  rw [← not_nonempty_iff_eq_empty]
  rintro ⟨j,hj⟩
  obtain ⟨r,m⟩ := mem_filter.mp hj
  exact disjoint_left.mp dis (nestUp ha hi le_rfl hx)
    (nestUp hb (Nat.le_of_lt_succ (mem_range.mp r)) le_rfl m)

theorem scored {f : Feature I} (h : Legal f) {i} (hi : i ≤ mid I) :
    Low (score f) (f.1 i) ∧ High (score f) (f.2 i) := by
  constructor
  · intro x hx y hy
    obtain ⟨l,e⟩ := separate h.1 h.2.1 h.2.2 hi hx hy
    unfold score
    rw [e]
    exact lt_of_lt_of_le (sub_lt_sub_left (Nat.cast_lt.mpr l) _) (sub_le_sub_right (Nat.cast_le.mpr (Nat.zero_le _)) _)
  intro x hx y hy
  obtain ⟨l,e⟩ := separate h.2.1 h.1 h.2.2.symm hi hx hy
  unfold score
  rw [e]
  exact lt_of_le_of_lt (sub_le_sub_left (Nat.cast_le.mpr (Nat.zero_le _)) _) (sub_lt_sub_right (Nat.cast_lt.mpr l) _)

def sides (P : Finset (I → ℝ)) (i : ℕ) :=
  (rankSet I i).filter fun s => ∃ f ∈ P, Low f s ∨ High f s

theorem side {P : Finset (I → ℝ)} {s : Finset I} {i} :
    s ∈ sides P i ↔ s.card = i ∧ ∃ f ∈ P, Low f s ∨ High f s := by
  simp only [sides,mem_filter,memRank]

theorem uniqueLow (f : I → ℝ) (i : ℕ) : ((rankSet I i).filter (Low f)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ca,l⟩ := mem_filter.mp ha
  obtain ⟨cb,r⟩ := mem_filter.mp hb
  have e := (memRank.mp ca).trans (memRank.mp cb).symm
  by_contra ne
  obtain ⟨x,hx,nx⟩ := not_subset.mp fun s => ne (eq_of_subset_of_card_le s e.ge)
  obtain ⟨y,hy,ny⟩ := not_subset.mp fun s => ne (eq_of_subset_of_card_le s e.le).symm
  exact lt_asymm (l x hx y ny) (r y hy x nx)

theorem upper (P : Finset (I → ℝ)) {d} (h : P.card ≤ d) (i : ℕ) :
    (sides P i).card ≤ min (2*d) ((num I).choose i) := by
  refine le_min ?_ (by rw [← sizeRank]; exact card_le_card (filter_subset _ _))
  let T := fun f : I → ℝ => ((rankSet I i).filter (Low f)) ∪
    ((rankSet I i).filter (Low (-f)))
  have sub : sides P i ⊆ P.biUnion T := by
    intro s hs
    obtain ⟨c,f,hf,r⟩ := side.mp hs
    refine mem_biUnion.mpr ⟨f,hf,mem_union.mpr ?_⟩
    rcases r with l|l
    · exact Or.inl (mem_filter.mpr ⟨memRank.mpr c,l⟩)
    exact Or.inr (mem_filter.mpr ⟨memRank.mpr c,fun x hx y hy => neg_lt_neg (l x hx y hy)⟩)
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _f ∈ P, 2 := sum_le_sum fun f _ =>
      (card_union_le _ _).trans (Nat.add_le_add (uniqueLow f i) (uniqueLow (-f) i))
    _ ≤ 2*d := by simpa [mul_comm] using Nat.mul_le_mul_right 2 h

theorem flipSide {P : Finset (I → ℝ)} {i} {s} (hs : s ∈ sides P i) :
    sᶜ ∈ sides P (num I-i) := by
  obtain ⟨c,f,hf,r⟩ := side.mp hs
  refine side.mpr ⟨by rw [card_compl,c],f,hf,?_⟩
  simp only [High,Low,mem_compl,not_not]
  exact r.elim (fun l => Or.inr fun x hx y hy => l y hy x hx)
    (fun l => Or.inl fun x hx y hy => l y hy x hx)

theorem attained (m : 2 ≤ num I) (d : ℕ) :
    ∃ P : Finset (I → ℝ), P.card ≤ d ∧
      ∀ i ≤ num I, (sides P i).card = min (2*d) ((num I).choose i) := by
  obtain ⟨F,b,h,e⟩ := allSizes m d
  let P := F.image score
  have p : P.card ≤ d := card_image_le.trans b
  have l (i) (hi : i ≤ mid I) : min (2*d) ((num I).choose i) ≤ (sides P i).card := by
    rw [← e i hi]
    apply card_le_card
    intro s hs
    refine side.mpr ⟨memRank.mp (hits_sub h hi hs),?_⟩
    rcases mem_union.mp hs with q|q <;> obtain ⟨f,hf,rfl⟩ := mem_image.mp q
    · exact ⟨_,mem_image_of_mem score hf,Or.inl (scored (h f hf) hi).1⟩
    exact ⟨_,mem_image_of_mem score hf,Or.inr (scored (h f hf) hi).2⟩
  refine ⟨P,p,fun i hi => le_antisymm (upper P p i) ?_⟩
  by_cases a : i ≤ mid I
  · exact l i a
  rw [← Nat.choose_symm hi]
  apply (l _ (show num I-i ≤ mid I by unfold mid at *; omega)).trans
  apply card_le_card_of_injOn (fun s => sᶜ)
  · intro s hs
    simpa [Nat.sub_sub_self hi] using flipSide hs
  exact fun _ _ _ _ eq => compl_injective eq

def cuts (P : Finset (I → ℝ)) := (Icc 1 (num I-1)).biUnion (sides P)
def partitions (P : Finset (I → ℝ)) (a : I) := ((cuts P).filter (a ∈ ·)).card

theorem count (P : Finset (I → ℝ)) (a : I) :
    2 * partitions P a = ∑ i ∈ Icc 1 (num I-1), (sides P i).card := by
  have closed (s) (hs : s ∈ cuts P) : sᶜ ∈ cuts P := by
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hs
    obtain ⟨x,y⟩ := mem_Icc.mp hi
    exact mem_biUnion.mpr ⟨_,mem_Icc.mpr (by omega),flipSide h⟩
  have eq : partitions P a = ((cuts P).filter (fun s => a ∉ s)).card := by
    apply card_bij (fun s _ => sᶜ)
    · intro s hs
      obtain ⟨l,r⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨closed s l,by simpa using r⟩
    · exact fun _ _ _ _ e => compl_injective e
    intro s hs
    obtain ⟨l,r⟩ := mem_filter.mp hs
    exact ⟨_,mem_filter.mpr ⟨closed s l,mem_compl.mpr r⟩,compl_compl s⟩
  rw [two_mul,eq]
  conv_lhs => lhs; rw [← eq]
  unfold partitions
  rw [filter_card_add_filter_neg_card_eq_card, cuts,card_biUnion]
  intro i _ j _ n
  exact disjoint_left.mpr fun s l r => n ((side.mp l).1.symm.trans (side.mp r).1)

def bound (m d : ℕ) := (∑ i ∈ Icc 1 (m-1), min (2*d) (m.choose i))/2

theorem stump_exact (m : 2 ≤ num I) (a : I) (d : ℕ) :
    IsGreatest {n | ∃ P : Finset (I → ℝ), P.card ≤ d ∧ partitions P a = n}
      (bound (num I) d) := by
  constructor
  · obtain ⟨P,h,e⟩ := attained m d
    refine ⟨P,h,?_⟩
    have c := count P a
    rw [sum_congr (s₂ := Icc 1 (num I-1)) rfl (fun i hi =>
      e i (le_trans (mem_Icc.mp hi).2 (Nat.sub_le _ _)))] at c
    unfold bound
    omega
  rintro n ⟨P,h,rfl⟩
  have c := (count P a).le.trans (sum_le_sum (s := Icc 1 (num I-1)) fun i _ => upper P h i)
  unfold bound
  omega

example : bound 8 5 = 33 := by decide
#print axioms stump_exact
end
end Splits
