import Cube
namespace Splits
open Finset
variable {I : Type} [DecidableEq I] [Fintype I]
def grow (a : Finset I) := (univ \ a).image (fun i => insert i a)
def shrink (a : Finset I) := a.image (fun i => a.erase i)

theorem grow_size (a : Finset I) : (grow a).card = num I - a.card := by
  rw [grow,card_image_of_injOn,card_sdiff (subset_univ _),card_univ]
  intro i h j _ e
  change insert i a = insert j a at e
  have m : i ∈ insert j a := e ▸ mem_insert_self i a
  exact (mem_insert.mp m).resolve_right (mem_sdiff.mp h).2

theorem neighbor {a b : Finset I} (h : b ∈ grow a) :
    a ⊆ b ∧ b.card = a.card + 1 ∧ a ∈ shrink b := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have n := (mem_sdiff.mp hi).2
  exact ⟨subset_insert _ _,card_insert_of_not_mem n,mem_image.mpr
    ⟨i,mem_insert_self _ _,erase_insert n⟩⟩

theorem injection {i : ℕ} (lo : i < mid I) :
    ∃ h : ↥(rankSet I i) → Finset I, Function.Injective h ∧
      ∀ x, h x ∈ grow x.val := by
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun x : ↥(rankSet I i) => grow x.val)).mp
  intro s
  let Y := s.image (fun x => x.val)
  let T := s.biUnion (fun x => grow x.val)
  have e1 : Y.card = s.card := card_image_of_injective _ Subtype.val_injective
  have e2 (a) (ha : a ∈ Y) : a.card = i := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact memRank.mp x.property
  have e3 (a) (ha : a ∈ Y) : grow a ⊆ T := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact fun _ h => mem_biUnion.mpr ⟨_,hx,h⟩
  have e4 (b) (hb : b ∈ T) : b.card = i+1 := by
    obtain ⟨x,_,h⟩ := mem_biUnion.mp hb
    rw [(neighbor h).2.1,memRank.mp x.property]
  let g (a b : Finset I) := if b ∈ grow a then 1 else (0:ℕ)
  have row (a) (ha : a ∈ Y) : ∑ b ∈ T, g a b = num I - i := by
    simp [g,sum_ite_mem,inter_eq_right.mpr (e3 a ha),grow_size,e2 a ha]
  have col (b) (hb : b ∈ T) : ∑ a ∈ Y, g a b ≤ i+1 := by
    have sub : Y.filter (fun a => b ∈ grow a) ⊆ shrink b := fun a ha =>
      (neighbor (mem_filter.mp ha).2).2.2
    have e := (card_le_card sub).trans (show (shrink b).card ≤ b.card from card_image_le)
    rw [e4 _ hb] at e
    simpa only [g,← sum_filter,sum_const_zero,sum_const,smul_eq_mul,mul_one] using e
  have b := sum_le_sum col
  rw [sum_comm,sum_congr rfl row,sum_const,sum_const,smul_eq_mul,smul_eq_mul,e1] at b
  have l : i+1 ≤ num I - i := by unfold mid at lo; omega
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left s.card l).trans b) (by omega)

theorem downStep {i} (lo : i < mid I) :
    ∃ f : Finset I → Finset I,
      (∀ s : Finset I, s.card = i+1 → f s ⊆ s ∧ (f s).card = i) ∧
      ∀ t : Finset I, t.card = i → ∃ s : Finset I, s.card = i+1 ∧ f s = t := by
  classical
  obtain ⟨h,inj,g⟩ := injection lo
  have ex (s : Finset I) : ∃ a : Finset I,
      (s.card = i+1 → a ⊆ s ∧ a.card = i) ∧ ∀ t, h t = s → a = t.val := by
    by_cases e : ∃ t, h t = s
    · obtain ⟨t,rfl⟩ := e
      exact ⟨t.val,fun _ => ⟨(neighbor (g t)).1,memRank.mp t.property⟩,fun u he =>
        congrArg Subtype.val (inj he).symm⟩
    push_neg at e
    by_cases c : s.card = i+1
    · obtain ⟨a,_,l,r⟩ := exists_subsuperset_card_eq (empty_subset s) (by simp : (∅ : Finset I).card ≤ i) (by omega)
      exact ⟨a,fun _ => ⟨l,r⟩,fun t z => False.elim (e t z)⟩
    exact ⟨∅,fun u => False.elim (c u),fun t z => False.elim (e t z)⟩
  choose f p q using ex
  refine ⟨f,p,?_⟩
  intro a ha
  let t : ↥(rankSet I i) := ⟨a,memRank.mpr ha⟩
  exact ⟨h t,by rw [(neighbor (g t)).2.1,memRank.mp t.property],q _ t rfl⟩

theorem downFamily (l : ℕ) (lo : l ≤ mid I) :
    ∃ g : ℕ → Finset I → Finset I,
      (∀ s, g l s = s) ∧
      (∀ i ≤ l, ∀ s : Finset I, s.card = l → (g i s).card = i) ∧
      (∀ i < l, ∀ s : Finset I, s.card = l → g i s ⊆ g (i+1) s) ∧
      ∀ i ≤ l, ∀ a : Finset I, a.card = i → ∃ s : Finset I, s.card = l ∧ g i s = a := by
  induction l with
  | zero =>
    refine ⟨fun _ s => s,fun _ => rfl,?_,by simp,?_⟩
    · intro i hi s h; change s.card = i; omega
    · exact fun i hi a e => ⟨a,by omega,rfl⟩
  | succ l ih =>
    obtain ⟨g,id,c,n,cov⟩ := ih (by omega)
    obtain ⟨f,r,u⟩ := downStep (show l < mid I by omega)
    refine ⟨fun i s => if i = l+1 then s else g i (f s),by simp,?_,?_,?_⟩
    · intro i hi s h; dsimp only
      split
      · omega
      exact c _ (by omega) _ (r _ h).2
    · intro i hi s h; dsimp only
      rw [if_neg (by omega : i ≠ l+1)]
      by_cases e : i=l
      · subst i; rw [if_pos rfl,id]; exact (r _ h).1
      rw [if_neg (by omega : i+1 ≠ l+1)]
      exact n _ (by omega) _ (r _ h).2
    · intro i hi a h
      by_cases e : i=l+1
      · exact ⟨a,by omega,by simp [e]⟩
      obtain ⟨s,hc,he⟩ := cov i (by omega) a h
      obtain ⟨t,ht,te⟩ := u s hc
      exact ⟨t,ht,by simp [e,te,he]⟩

end Splits
