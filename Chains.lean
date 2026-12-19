import Down
open Finset
namespace Splits
variable {I : Type} [DecidableEq I] [Fintype I]

abbrev Half (I : Type) := ℕ → Finset I
abbrev Feature (I : Type) := Half I × Half I

def Chain (s : Half I) := (∀ i ≤ mid I, (s i).card = i) ∧
  ∀ i < mid I, s i ⊆ s (i+1)
def Legal (f : Feature I) := Chain f.1 ∧ Chain f.2 ∧ Disjoint (f.1 (mid I)) (f.2 (mid I))

def hits (F : Finset (Feature I)) (i : ℕ) :=
  F.image (fun f => f.1 i) ∪ F.image (fun f => f.2 i)

theorem hits_sub {F : Finset (Feature I)} (h : ∀ f ∈ F, Legal f) {i} (hi : i ≤ mid I) :
    hits F i ⊆ rankSet I i := by
  intro s hs
  rcases mem_union.mp hs with l|l <;> obtain ⟨f,hf,rfl⟩ := mem_image.mp l
  · exact memRank.mpr ((h _ hf).1.1 _ hi)
  · exact memRank.mpr ((h _ hf).2.1.1 _ hi)

theorem hits_bound {F : Finset (Feature I)} (h : ∀ f ∈ F, Legal f) {i} (hi : i ≤ mid I) :
    (hits F i).card ≤ min (2*F.card) ((num I).choose i) := by
  refine le_min ?_ (by simpa using card_le_card (hits_sub h hi))
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem halve {Z : Type} [Fintype Z] [DecidableEq Z] (flip : Z → Z)
    (inv : Function.Involutive flip) (ne : ∀ z, flip z ≠ z) :
    ∃ T : Finset Z, 2*T.card = Fintype.card Z ∧ ∀ z, z ∈ T ∨ flip z ∈ T := by
  let f := Fintype.equivFin Z
  let T := univ.filter (fun z => f z < f (flip z))
  have cov (z) : z ∈ T ∨ flip z ∈ T := by
    simpa [T,inv z] using lt_or_gt_of_ne (f.injective.ne (ne z).symm)
  refine ⟨T,?_,cov⟩
  have e : T ∪ T.image flip = univ := by
    ext z
    simp only [mem_union,mem_univ,iff_true]
    exact (cov z).imp_right fun h => mem_image.mpr ⟨_,h,inv z⟩
  have dis : Disjoint T (T.image flip) := by
    apply disjoint_left.mpr
    intro z l h
    obtain ⟨y,q,rfl⟩ := mem_image.mp h
    simp only [T,mem_filter,inv y] at l q
    exact not_lt_of_ge q.2.le l.2
  rw [← card_univ,← e,card_union_of_disjoint dis,card_image_of_injective _ inv.injective,two_mul]

namespace Config
open Layers
variable (c : Config I)

theorem strands :
    ∃ f : c.net.Seeds → Half I, ∃ flip : c.net.Seeds → c.net.Seeds,
      Function.Involutive flip ∧
      (∀ z, Legal (f z, f (flip z))) ∧
      (∀ i ≤ c.l, ∀ s : Finset I, s.card = i → ∃ z, f z i = s) ∧
      (∀ i, c.l < i → i ≤ mid I → Function.Injective (fun z => f z i)) := by
  classical
  obtain ⟨p,g⟩ := c.existsPaths
  obtain ⟨flip,inv,link⟩ := g.partner
  let a := fun (z : c.net.Seeds) i => c.net.route p z i
  have spec (z) (i) (lo : c.l ≤ i) (hi : i ≤ mid I) :
      a z i ∈ c.slots ∧ c.lev (a z i) = i := mem_filter.mp ((g.spec i lo hi).1 z).1
  have high' (z) (i) (lo : c.l < i) (hi : i ≤ mid I) :
      a z i = realSlot (a z i).1 ∧ (a z i).1.card = i := by
    obtain ⟨v,t⟩ := spec z i lo.le hi
    obtain ⟨u,w⟩ := c.high v (by omega)
    exact ⟨u,w.trans t⟩
  have lt := c.lt
  have start' (z : c.net.Seeds) : a z c.l = z.val := start z p
  have nest (z) (i) (lo : c.l ≤ i) (hi : i < mid I) : (a z i).1 ⊆ (a z (i+1)).1 := by
    obtain ⟨v,t⟩ := spec z i lo hi.le
    exact c.masks.nested _ v _ (g.edge i lo hi z) (show c.lev _ < mid I by omega)
  have ex (z : c.net.Seeds) :
      ∃ b : Finset I, (a z c.l).1 ⊆ b ∧ b ⊆ (a z (c.l+1)).1 ∧ b.card = c.l := by
    have eq := (high' z (c.l+1) (by omega) lt).2
    have h := (spec z c.l le_rfl lt.le).2
    unfold lev at h
    exact exists_subsuperset_card_eq (nest z c.l le_rfl lt) (by omega) (by omega)
  choose b sb bs cb using ex
  obtain ⟨down,id,card,sub,cov⟩ := downFamily c.l lt.le
  let f := fun z i => if i ≤ c.l then down i (b z) else (a z i).1
  have chain (z) : Chain (f z) := by
    constructor
    · intro i hi
      dsimp only [f]
      split
      · exact card _ (by omega) _ (cb z)
      exact (high' z i (by omega) hi).2
    intro i hi
    dsimp only [f]
    by_cases e : i=c.l
    · subst i; simpa [id] using bs z
    split_ifs
    · exact sub i (by omega) _ (cb z)
    · omega
    · omega
    · exact nest z i (by omega) hi
  refine ⟨f,flip,inv,fun z => ⟨chain _,chain _,?_⟩,?_,?_⟩
  · simp only [f,if_neg (not_le.mpr lt)]
    obtain ⟨v,t⟩ := spec z (mid I) lt.le le_rfl
    exact c.masks.dis _ v _ (link z) t
  · intro i l s h
    obtain ⟨x,u,e⟩ := cov _ l s h
    have base : realSlot x ∈ c.net.slice c.net.l := mem_filter.mpr
      ⟨c.real.mpr (by omega),by change max c.l x.card = c.l; omega⟩
    let z : c.net.Seeds := ⟨_,base⟩
    have m := sb z
    rw [start'] at m
    have bx : x = b z := eq_of_subset_of_card_le m (by rw [cb,u])
    exact ⟨z,by simp [f,l,← bx,e]⟩
  · intro i l h x y r
    simp only [f,if_neg (not_le.mpr l)] at r
    exact (g.spec i l.le h).2.1 ((high' x i l h).1.trans
      ((congrArg realSlot r).trans (high' y i l h).1.symm))

theorem reach :
    ∃ F : Finset (Feature I), F.card ≤ c.d ∧ (∀ f ∈ F, Legal f) ∧
      ∀ i ≤ mid I, min (2*c.d) ((num I).choose i) ≤ (hits F i).card := by
  classical
  obtain ⟨f,flip,inv,v,cov,inj⟩ := c.strands
  have ne (z) : flip z ≠ z := by
    intro e
    have d := (v z).2.2
    rw [e] at d
    have hh := (v z).1.1 (mid I) le_rfl
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (f z (mid I)).card by
      rw [hh]; exact Nat.zero_lt_of_lt c.lt)
    exact disjoint_left.mp d hx hx
  obtain ⟨T,t,rep⟩ := halve flip inv ne
  have n : Fintype.card c.net.Seeds = 2*c.d := by
    unfold Seeds
    rw [Fintype.card_coe]
    exact c.bottomSize
  let F := T.image (fun z => (f z,f (flip z)))
  have m (z) (i) : f z i ∈ hits F i := by
    rcases rep z with r|r
    · exact mem_union_left _ (mem_image.mpr ⟨_,mem_image_of_mem (fun t => (f t,f (flip t))) r,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,mem_image_of_mem (fun t => (f t,f (flip t))) r,
        by simp [inv z]⟩)
  refine ⟨F,card_image_le.trans (by omega),?_,?_⟩
  · intro a ha
    obtain ⟨z,_,rfl⟩ := mem_image.mp ha
    exact v z
  intro i hi
  by_cases l : i ≤ c.l
  · have sub : rankSet I i ⊆ hits F i := by
      intro s h
      obtain ⟨z,rfl⟩ := cov i l s (memRank.mp h)
      exact m z i
    exact (min_le_right _ _).trans (by simpa using card_le_card sub)
  have sub : univ.image (fun z => f z i) ⊆ hits F i := by
    intro s h
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact m z i
  have b := card_le_card sub
  rw [card_image_of_injective _ (inj i (by omega) hi),card_univ,n] at b
  exact (min_le_left _ _).trans b
end Config

theorem small {d : ℕ} (p : 0 < d) (u : 2*d ≤ (num I).choose (mid I)) :
    ∃ F : Finset (Feature I), F.card ≤ d ∧ (∀ f ∈ F, Legal f) ∧
      ∀ i ≤ mid I, min (2*d) ((num I).choose i) ≤ (hits F i).card := by
  have ex : ∃ i, 2*d ≤ (num I).choose i := ⟨_,u⟩
  let j := Nat.find ex
  have l : j ≤ mid I := Nat.find_min' ex u
  have hi : 2*d ≤ (num I).choose j := Nat.find_spec ex
  have z : j ≠ 0 := by intro e; rw [e,Nat.choose_zero_right] at hi; omega
  have lo : (num I).choose (j-1) ≤ 2*d := le_of_not_ge (Nat.find_min ex (show j-1 < j by omega))
  let c : Config I := ⟨j-1,d,p,by omega,lo,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)]⟩
  exact c.reach

theorem extra (s : Finset I) (h : s.card = mid I) :
    ∃ f : Feature I, Legal f ∧ f.1 (mid I) = s := by
  have hi : mid I ≤ (univ \ s).card := by
    rw [card_sdiff (subset_univ _),card_univ,h]
    unfold mid num; omega
  obtain ⟨t,_,sub,e⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) hi
  obtain ⟨g,id,c,m,_⟩ := downFamily (mid I) (le_refl (mid I))
  have ch (u : Finset I) (hu : u.card = mid I) : Chain (fun i => g i u) :=
    ⟨fun i hi => c i hi u hu,fun i hi => m i hi u hu⟩
  refine ⟨(fun i => g i s,fun i => g i t),⟨ch s h,ch t e,?_⟩,id s⟩
  simp only [id]
  exact disjoint_left.mpr fun _ i j => (mem_sdiff.mp (sub j)).2 i

theorem strict {i n : ℕ} (h : i < n/2) : n.choose i < n.choose (i+1) := by
  have p := Nat.choose_pos (by omega : i ≤ n)
  have r : n.choose i * (i+1) < n.choose i * (n-i) :=
    Nat.mul_lt_mul_of_pos_left (by omega) p
  rw [← Nat.choose_succ_right_eq] at r
  exact lt_of_not_ge fun l => (not_le_of_gt r) (Nat.mul_le_mul_right _ l)

theorem allSizes (m : 2 ≤ num I) (d : ℕ) :
    ∃ F : Finset (Feature I), F.card ≤ d ∧ (∀ f ∈ F, Legal f) ∧
      ∀ i ≤ mid I, (hits F i).card = min (2*d) ((num I).choose i) := by
  classical
  suffices ∃ F : Finset (Feature I), F.card ≤ d ∧ (∀ f ∈ F, Legal f) ∧
      ∀ i ≤ mid I, min (2*d) ((num I).choose i) ≤ (hits F i).card by
    obtain ⟨F,b,h,a⟩ := this
    exact ⟨F,b,h,fun i hi => le_antisymm ((hits_bound h hi).trans
      (min_le_min (Nat.mul_le_mul_left _ b) le_rfl)) (a i hi)⟩
  by_cases z : d=0
  · exact ⟨∅,by simp,by simp,by simp [z]⟩
  by_cases b : 2*d ≤ (num I).choose (mid I)
  · exact small (by omega) b
  let N := (num I).choose (mid I)
  have n2 : 2 ≤ N := by
    have := chooseMono (show 1 ≤ mid I by unfold mid; omega) (le_refl (mid I))
    simpa [N] using m.trans (by simpa using this : num I ≤ (num I).choose (mid I))
  have big : N < 2*d := lt_of_not_ge b
  obtain ⟨F,h,v,e⟩ := small (show 0 < N/2 by omega)
    (show 2*(N/2) ≤ (num I).choose (mid I) by change 2*(N/2) ≤ N; omega)
  let H := hits F (mid I)
  have sub := hits_sub v (le_refl (mid I))
  have miss : ((rankSet I (mid I)) \ H).card ≤ 1 := by
    rw [card_sdiff sub,sizeRank]
    have l : min (2*(N/2)) N ≤ H.card := e _ le_rfl
    change N - H.card ≤ 1
    omega
  by_cases eq : H = rankSet I (mid I)
  · refine ⟨F,by omega,v,?_⟩
    intro i hi
    rcases hi.eq_or_lt with rfl|l
    · apply (min_le_right _ _).trans
      change N ≤ H.card
      rw [eq,sizeRank]
    have r := (strict l).trans_le (chooseMono (Nat.succ_le_of_lt l) (le_refl (mid I)))
    change (num I).choose i < N at r
    exact le_trans (by omega) (e i l.le)
  obtain ⟨s,hs,ns⟩ := not_subset.mp (show ¬ rankSet I (mid I) ⊆ H from fun q =>
    eq (Subset.antisymm sub q))
  obtain ⟨f,l,r⟩ := extra s (memRank.mp hs)
  refine ⟨insert f F,(card_insert_le _ _).trans (by omega),?_,?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl|g
    · exact l
    exact v _ g
  intro i hi
  have inc : hits F i ⊆ hits (insert f F) i :=
    union_subset_union (image_mono _ (subset_insert _ _)) (image_mono _ (subset_insert _ _))
  rcases hi.eq_or_lt with rfl|lt
  · have cover : rankSet I (mid I) ⊆ hits (insert f F) (mid I) := by
      intro a ha
      by_cases ha' : a ∈ H
      · exact inc ha'
      have es := card_le_one.mp miss _ (mem_sdiff.mpr ⟨ha,ha'⟩) _ (mem_sdiff.mpr ⟨hs,ns⟩)
      exact mem_union_left _ (mem_image.mpr ⟨f,mem_insert_self _ _,r.trans es.symm⟩)
    exact (min_le_right _ _).trans (by simpa using card_le_card cover)
  have a : (num I).choose i < N :=
    (strict lt).trans_le (chooseMono (Nat.succ_le_of_lt lt) (le_refl (mid I)))
  exact le_trans (by omega) ((e i lt.le).trans (card_le_card inc))

#print axioms allSizes
end Splits
