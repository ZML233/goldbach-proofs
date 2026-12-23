import Mathlib
open Finset
namespace BalancedCuts

-- Signed readings and three-cut balancing use the argument of JZ08.
abbrev Block := Finset ℕ
abbrev Family := Finset Block
abbrev Signal := ℕ → ℝ

def read (D U : Block) (w : Signal) := ∑ x ∈ D, if x ∈ U then -w x else w x

variable {D U V : Block} {H F : Family} {x : ℕ}

lemma read_add (D U : Block) (w v : Signal) :
    read D U (w+v) = read D U w + read D U v := by
  unfold read
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply]
  split <;> ring

lemma read_sub (D U : Block) (w v : Signal) :
    read D U (w-v) = read D U w - read D U v := by
  unfold read
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  split <;> ring

def unitAt (i : ℕ) (t : ℝ) : Signal := fun j => if j = i then t else 0

lemma pulse (hx : x ∈ D) (U : Block) (c : ℝ) :
    read D U (unitAt x c) = if x ∈ U then -c else c := by
  unfold read
  rw [sum_eq_single_of_mem x hx]
  · simp [unitAt]
  · intro j _ ne
    simp [unitAt,ne]

lemma read_eq (D U : Block) (v : Signal) :
    read D U v = (∑ i ∈ D, v i) - 2 * ∑ i ∈ D, if i ∈ U then v i else 0 := by
  unfold read
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split <;> ring

def Cross (D U V : Block) :=
  (D ∩ U ∩ V).Nonempty ∧ ((D ∩ U) \ V).Nonempty ∧
  ((D ∩ V) \ U).Nonempty ∧ (D \ (U ∪ V)).Nonempty

def Split (D U : Block) := (D ∩ U).Nonempty ∧ (D \ U).Nonempty
def Opp (x y : ℕ) (U : Block) := (y ∈ U ↔ x ∉ U)

lemma zero_iff (m : Signal) : read D U m = 0 ↔ 2 * (∑ x ∈ D ∩ U, m x) = ∑ x ∈ D, m x := by
  rw [read_eq,sum_ite_mem,sub_eq_zero,eq_comm]

lemma read_scale (D U : Block) (m : Signal) (c : ℝ) :
    read D U (fun i => c * m i) = c * read D U m := by
  unfold read
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by split <;> ring

end BalancedCuts

open Finset
namespace BalancedCuts
variable {D U V : Block} {H F : Family} {x : ℕ}

lemma oppositePair (hx : x ∈ D) (p : Split D U) (h : Cross D U V ∨ D ∩ U = D \ V) :
    ∃ y ∈ D, Opp x y U ∧ Opp x y V := by
  rcases h with ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,d,hd⟩ | h
  · simp only [mem_sdiff,mem_inter,mem_union,not_or] at ha hb hc hd
    by_cases u : x ∈ U <;> by_cases v : x ∈ V
    · exact ⟨d,hd.1,by simp [Opp,u,hd.2.1],by simp [Opp,v,hd.2.2]⟩
    · exact ⟨c,hc.1.1,by simp [Opp,u,hc.2],by simp [Opp,v,hc.1.2]⟩
    · exact ⟨b,hb.1.1,by simp [Opp,u,hb.1.2],by simp [Opp,v,hb.2]⟩
    · exact ⟨a,ha.1.1,by simp [Opp,u,ha.1.2],by simp [Opp,v,ha.2]⟩
  · have eq (a) (ha : a ∈ D) : a ∈ U ↔ a ∉ V := by
      have f : a ∈ D ∩ U ↔ a ∈ D \ V := by rw [h]
      simpa [ha] using f
    obtain ⟨⟨a,ha⟩,b,hb⟩ := p
    obtain ⟨ad,au⟩ := mem_inter.mp ha
    obtain ⟨bd,bu⟩ := mem_sdiff.mp hb
    by_cases t : x ∈ U
    · exact ⟨b,bd,by simp [Opp,t,bu],by unfold Opp;have := eq x hx;have := eq b bd; tauto⟩
    exact ⟨a,ad,by simp [Opp,t,au],by unfold Opp;have := eq x hx;have := eq a ad; tauto⟩

lemma oppositeSmall (hx : x ∈ D) (n : F.card ≤ 2) (p : ∀ U ∈ F, Split D U)
    (q : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → Cross D U V ∨ D ∩ U = D \ V) :
    ∃ y ∈ D, ∀ U ∈ F, Opp x y U := by
  have a : F.card = 0 ∨ F.card = 1 ∨ F.card = 2 := by omega
  rcases a with a|a|a
  · exact ⟨x,hx,by simp [card_eq_zero.mp a]⟩
  · obtain ⟨U,rfl⟩ := card_eq_one.mp a
    obtain ⟨⟨a,ha⟩,b,hb⟩ := p U (by simp)
    by_cases t : x ∈ U
    · exact ⟨b,(mem_sdiff.mp hb).1,by simp [Opp,t,(mem_sdiff.mp hb).2]⟩
    · exact ⟨a,(mem_inter.mp ha).1,by simp [Opp,t,(mem_inter.mp ha).2]⟩
  · obtain ⟨U,V,h,rfl⟩ := card_eq_two.mp a
    obtain ⟨y,hy,a,b⟩ := oppositePair hx (p U (by simp)) (q U (by simp) V (by simp) h)
    exact ⟨y,hy,by simp [a,b]⟩

def Mass (D : Block) (F : Family) :=
  ∃ m : Signal, (∀ x ∈ D, 0 < m x) ∧ ∀ U ∈ F, read D U m = 0

lemma combine (p : ∀ x ∈ D, ∃ m : Signal, 0 < m x ∧ (∀ i ∈ D, 0 ≤ m i) ∧
    ∀ U ∈ F, read D U m = 0) : Mass D F := by
  choose! m h using p
  refine ⟨fun i => ∑ x ∈ D, m x i,?_,?_⟩
  · exact fun i hi => sum_pos' (fun x hx => (h x hx).2.1 i hi) ⟨i,hi,(h i hi).1⟩
  intro U hU
  have e : read D U (fun i => ∑ x ∈ D, m x i) = ∑ x ∈ D, read D U (m x) := by
    unfold read
    rw [sum_comm (s:=D) (t:=D) (f:=fun x i => if i ∈ U then -m x i else m x i)]
    exact sum_congr rfl fun i _ => by by_cases a : i ∈ U <;> simp [a]
  exact e.trans (sum_eq_zero fun x hx => (h x hx).2.2 _ hU)

lemma twoMass (hx : x ∈ D) {y : ℕ} (hy : y ∈ D) (a : ∀ U ∈ F, Opp x y U) :
    ∃ m : Signal, 0 < m x ∧ (∀ i ∈ D, 0 ≤ m i) ∧ ∀ U ∈ F, read D U m = 0 := by
  refine ⟨unitAt x 1 + unitAt y 1,?_,?_,?_⟩
  · simp only [Pi.add_apply,unitAt,ite_true]
    split <;> norm_num
  · exact fun i _ => add_nonneg (ite_nonneg zero_le_one le_rfl) (ite_nonneg zero_le_one le_rfl)
  · intro U hU
    rw [read_add,pulse hx,pulse hy]
    simp only [show y ∈ U ↔ x ∉ U from a U hU]
    by_cases t : x ∈ U <;> norm_num [t]

lemma threeMass (n : F.card ≤ 3) (p : ∀ U ∈ F, Split D U)
    (q : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → Cross D U V ∨ D ∩ U = D \ V) :
    Mass D F := by
  refine combine fun x hx => ?_
  by_cases op : ∃ y ∈ D, ∀ U ∈ F, Opp x y U
  · obtain ⟨y,hy,t⟩ := op
    exact twoMass hx hy t
  have s : F.card = 3 := by
    by_contra hn
    exact op (oppositeSmall hx (by omega) p q)
  have get (U) (hu : U ∈ F) :
      ∃ y ∈ D, (y ∈ U ↔ x ∈ U) ∧ ∀ V ∈ F, U ≠ V → Opp x y V := by
    obtain ⟨y,hy,h⟩ := oppositeSmall (F:=F.erase U) hx
      (by rw [card_erase_of_mem hu,s])
      (fun _ hv => p _ (mem_of_mem_erase hv))
      (fun _ hv _ ht => q _ (mem_of_mem_erase hv) _ (mem_of_mem_erase ht))
    refine ⟨y,hy,?_,fun V hv e => h V (mem_erase.mpr ⟨e.symm,hv⟩)⟩
    by_contra hn
    apply op
    refine ⟨y,hy,fun V hv => ?_⟩
    by_cases e : V = U
    · subst V;unfold Opp;tauto
    exact h V (mem_erase.mpr ⟨e,hv⟩)
  obtain ⟨A,B,C,ab,ac,bc,rfl⟩ := card_eq_three.mp s
  have ha : A ∈ ({A,B,C} : Family) := by simp
  have hb : B ∈ ({A,B,C} : Family) := by simp
  have hc : C ∈ ({A,B,C} : Family) := by simp
  obtain ⟨a,ad,ae,g⟩ := get _ ha
  obtain ⟨b,bd,be,j⟩ := get _ hb
  obtain ⟨c,cd,ce,k⟩ := get _ hc
  refine ⟨unitAt x 1 + unitAt a 1 + unitAt b 1 + unitAt c 1,?_,?_,?_⟩
  · simp only [Pi.add_apply,unitAt,ite_true]
    split_ifs <;> norm_num
  · have pos (t i : ℕ) : 0 ≤ unitAt t 1 i := ite_nonneg zero_le_one le_rfl
    exact fun i _ => add_nonneg (add_nonneg (add_nonneg (pos _ _) (pos _ _)) (pos _ _)) (pos _ _)
  intro U hU
  rw [read_add,read_add,read_add,pulse hx,pulse ad,pulse bd,pulse cd]
  simp only [mem_insert,mem_singleton] at hU
  rcases hU with rfl|rfl|rfl
  · simp only [ae,show b ∈ U ↔ x ∉ U from j _ ha ab.symm,show c ∈ U ↔ x ∉ U from k _ ha ac.symm]
    by_cases t : x ∈ U <;> norm_num [t]
  · simp only [be,show a ∈ U ↔ x ∉ U from g _ hb ab,show c ∈ U ↔ x ∉ U from k _ hb bc.symm]
    by_cases t : x ∈ U <;> norm_num [t]
  · simp only [ce,show a ∈ U ↔ x ∉ U from g _ hc ac,show b ∈ U ↔ x ∉ U from j _ hc bc]
    by_cases t : x ∈ U <;> norm_num [t]
end BalancedCuts

open Finset
namespace BalancedCuts
variable {D U V : Block} {H F : Family} {x : ℕ}

end BalancedCuts

open Finset
namespace BalancedCuts
variable {D U V : Block} {H F : Family} {x : ℕ}
end BalancedCuts

open Finset
namespace BalancedCuts
variable {D W U V : Block} {H F A : Family} {x y : ℕ}

def Clique (D : Block) (A : Family) :=
  ∀ U ∈ A, ∀ V ∈ A, U ≠ V → Cross D U V

lemma symmCross (h : Cross D U V) : Cross D V U := by
  refine ⟨?_,h.2.2.1,h.2.1,?_⟩
  · rw [inter_assoc,inter_comm V,← inter_assoc]
    exact h.1
  · rw [union_comm]
    exact h.2.2.2

lemma topCross (A : Family) (D : Block) :
    ∃ K ⊆ A, Clique D K ∧ ∀ U ∈ A, U ∉ K → ∃ V ∈ K, ¬ Cross D U V := by
  classical
  obtain ⟨K,hk,c⟩ := (A.powerset.filter (Clique D)).exists_max_image card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Clique]⟩⟩
  obtain ⟨s,k⟩ := mem_filter.mp hk
  refine ⟨K,mem_powerset.mp s,k,?_⟩
  intro U hu n
  by_contra! r
  apply Nat.not_succ_le_self K.card
  rw [Nat.succ_eq_add_one,← card_insert_of_notMem n]
  apply c
  refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hu (mem_powerset.mp s)),?_⟩
  intro a ha b hb ab
  rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
  · exact (ab rfl).elim
  · exact r b hb'
  · exact symmCross (r a ha')
  · exact k a ha' b hb' ab

lemma restrictRead (m : Signal) (same : ∀ i ∈ W, i ∈ U ↔ i ∈ V) :
    read W U m = read W V m := by
  exact sum_congr rfl fun i hi => by simp only [same i hi]

lemma flipRead (m : Signal) (opp : ∀ i ∈ W, i ∈ U ↔ i ∉ V) :
    read W U m = -read W V m := by
  unfold read
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  by_cases v : i ∈ V <;> simp [opp i hi,v]

lemma smallClique {K : Family} (s : K ⊆ H) (wd : W ⊆ D)
    (c : Clique W K) (h : ∀ G ∈ H.powersetCard 4, ∃ U ∈ G, ∃ V ∈ G, U ≠ V ∧ ¬ Cross D U V) :
    K.card ≤ 3 := by
  by_contra! n
  obtain ⟨G,g,siz⟩ := exists_subset_card_eq (show 4 ≤ K.card by omega)
  obtain ⟨U,u,V,v,ne,fail⟩ := h G (mem_powersetCard.mpr ⟨g.trans s,siz⟩)
  apply fail
  rcases c U (g u) V (g v) ne with ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩,l,hl⟩
  refine ⟨⟨i,?_⟩,⟨j,?_⟩,⟨k,?_⟩,l,?_⟩ <;>
    simp only [mem_inter,mem_sdiff] at * <;> grind
end BalancedCuts

open Finset
namespace BalancedCuts
variable {D W U V : Block} {H F A : Family} {x y : ℕ}

def side (D : Block) (x : ℕ) (U : Block) := if x ∈ U then U else D \ U

def peel (F : Family) (W : Block) := W.filter fun z =>
  ∀ A ∈ F, ∀ B ∈ F, A ∩ W ⊆ B ∩ W → z ∈ B → z ∈ A

lemma peel_sub (F : Family) (W : Block) : peel F W ⊆ W := filter_subset _ _

lemma stop (F : Family) (D : Block) (k : ℕ) :
    let W := (peel F)^[k] D
    W ⊆ D ∧ (peel F W = W ∨ W.card + k ≤ D.card) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply]
    refine ⟨Subset.rfl,?_⟩
    exact Or.inr (by omega)
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    dsimp only at ih ⊢
    refine ⟨(peel_sub _ _).trans ih.1,?_⟩
    rcases ih.2 with g|g
    · rw [g,g]
      exact Or.inl rfl
    · by_cases eq : peel F ((peel F)^[k] D) = (peel F)^[k] D
      · rw [eq,eq]; exact Or.inl rfl
      right
      have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨peel_sub _ _,eq⟩)
      omega

lemma stopLast (F : Family) (D : Block) :
    let W := (peel F)^[D.card] D
    W ⊆ D ∧ peel F W = W := by
  obtain ⟨s,h⟩ := stop F D D.card
  refine ⟨s,?_⟩
  rcases h with h|e
  · exact h
  have := card_eq_zero.mp (show ((peel F)^[D.card] D).card = 0 by omega)
  rw [this]; simp [peel]

lemma memPeel (fix : peel F W = W)
    (a : U ∈ F) (b : V ∈ F) (i : x ∈ W)
    (p : ∀ j ∈ W, j ∈ U → j ∈ V) : x ∈ V → x ∈ U := by
  have h := mem_filter.mp (show x ∈ peel F W by rwa [fix])
  exact h.2 U a V b (fun j hj => by simp only [mem_inter] at *; exact ⟨p j hj.2 hj.1,hj.2⟩)

lemma sideMem (hi : y ∈ D) :
    y ∈ side D x U ↔ (y ∈ U ↔ x ∈ U) := by
  by_cases hx : x ∈ U <;> simp [hx,side,hi]

lemma sideClass (wd : W ⊆ D) (fix : peel (A.image (side D x)) W = W)
    (a : U ∈ A) (b : V ∈ A) (ix : x ∈ W) (iy : y ∈ W)
    (u : x ∈ U ↔ y ∉ U) (v : x ∈ V ↔ y ∉ V)
    (h : ¬ Cross W U V) :
    (∀ i ∈ W, i ∈ U ↔ i ∈ V) ∨ (∀ i ∈ W, i ∈ U ↔ i ∉ V) := by
  have incl : (∀ i ∈ W, i ∈ side D x U → i ∈ side D x V) ∨
              (∀ i ∈ W, i ∈ side D x V → i ∈ side D x U) := by
    by_contra! z
    obtain ⟨⟨i,hi,p,q⟩,⟨j,hj,r,s⟩⟩ := z
    rw [sideMem (wd hi)] at p q
    rw [sideMem (wd hj)] at r s
    apply h
    unfold Cross
    simp only [Finset.Nonempty,mem_inter,mem_sdiff,mem_union]
    grind
  have eq (i) (hi : i ∈ W) : i ∈ side D x U ↔ i ∈ side D x V := by
    rcases incl with h|h
    · exact ⟨h i hi,memPeel fix (mem_image_of_mem _ a) (mem_image_of_mem _ b) hi h⟩
    · exact ⟨memPeel fix (mem_image_of_mem _ b) (mem_image_of_mem _ a) hi h,h i hi⟩
  by_cases e : x ∈ U ↔ x ∈ V
  · left; intro i hi; have t := eq i hi; rw [sideMem (wd hi),sideMem (wd hi)] at t; tauto
  · right; intro i hi; have t := eq i hi; rw [sideMem (wd hi),sideMem (wd hi)] at t; tauto
end BalancedCuts

open Finset
namespace BalancedCuts
variable {D W U V : Block} {H F A : Family} {x y : ℕ}

def Good (D : Block) (w : Signal) :=
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card

lemma keepPos {m : Signal} (pos : ∀ i ∈ D, 0 ≤ m i)
    (h : ∀ U ∈ F, read D U m = 0) (n : ℕ) :
    (D.filter fun i => 0 < m i) ⊆ (peel F)^[n] D := by
  induction n with
  | zero => exact filter_subset _ _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    refine mem_filter.mpr ⟨ih hi,?_⟩
    intro A ha B hb sub ib
    by_contra na
    obtain ⟨hid,hp⟩ := mem_filter.mp hi
    have p := h A ha
    have q := h B hb
    rw [read_eq] at p q
    have e : (∑ j ∈ D, if j ∈ A then m j else 0) <
        ∑ j ∈ D, if j ∈ B then m j else 0 := by
      refine sum_lt_sum ?_ ⟨i,hid,by simp [ib,na,hp]⟩
      intro j hj
      rcases (pos j hj).eq_or_lt with z|z
      · simp [← z]
      by_cases t : j ∈ A
      · have b := (mem_inter.mp (sub (mem_inter.mpr ⟨t,ih (mem_filter.mpr ⟨hj,z⟩)⟩))).1
        simp [t,b]
      · simp only [if_neg t]; split <;> linarith
    linarith

lemma makesMass {w v : Signal}
    (hx : x ∈ D) (hy : y ∈ D)
    (tot : (∑ i ∈ D, w i) = ∑ i ∈ D, v i)
    (diff : (D.filter fun i => w i ≠ v i) = {x,y})
    (sep : x ∈ U ↔ y ∉ U)
    (val : read D U w ^ 2 = read D U v ^ 2) :
    read D (side D x U) (w+v) = 0 := by
  let B := side D x U
  have xb : x ∈ B := (sideMem hx).mpr Iff.rfl
  have yb : y ∉ B := by unfold B; rw [sideMem hy]; tauto
  have same : read D B w ^ 2 = read D B v ^ 2 := by
    by_cases e : x ∈ U
    · simpa [B,side,e] using val
    have opp : ∀ i ∈ D, i ∈ B ↔ i ∉ U := by intro i hi; simp [B,side,e,hi]
    rw [flipRead w opp,flipRead v opp,neg_sq,neg_sq,val]
  have ne : read D B w ≠ read D B v := by
    intro bad
    have h : w x ≠ v x :=
      (mem_filter.mp (show x ∈ D.filter fun i => w i ≠ v i by simp [diff])).2
    apply h
    rw [read_eq,read_eq,tot,sum_ite_mem,sum_ite_mem] at bad
    have xx := mem_inter.mpr ⟨hx,xb⟩
    have g : ∑ i ∈ (D ∩ B).erase x, w i = ∑ i ∈ (D ∩ B).erase x, v i := by
      refine sum_congr rfl ?_
      intro i hi
      obtain ⟨ne,ii⟩ := mem_erase.mp hi
      obtain ⟨id,ib⟩ := mem_inter.mp ii
      by_contra e
      have : i ∈ D.filter (fun i => w i ≠ v i) := mem_filter.mpr ⟨id,e⟩
      simp only [diff,mem_insert,ne,mem_singleton,false_or] at this
      exact yb (this ▸ ib)
    linarith [sum_erase_add _ w xx,sum_erase_add _ v xx]
  rw [read_add]
  exact add_eq_zero_iff_eq_neg.mpr ((sq_eq_sq_iff_eq_or_eq_neg.mp same).resolve_left ne)
end BalancedCuts

open Finset
namespace BalancedCuts
variable {D W U V : Block} {H F A : Family} {x y : ℕ}

def extBy (W : Block) (m : Signal) : Signal := fun i => if i ∈ W then m i else 0

lemma readExt (s : W ⊆ D) (U : Block) (m : Signal) :
    read D U (extBy W m) = read W U m := by
  unfold read
  rw [← sum_subset s (f:=fun i => if i ∈ U then -extBy W m i else extBy W m i)
      (by intro i _ hi; simp [extBy,hi])]
  exact sum_congr rfl fun i hi => by simp [extBy,hi]

lemma goodExt (s : W ⊆ D) (n : 3 ≤ W.card) (w : Signal) (pos : ∀ i ∈ W, 0 < w i) :
    Good D (extBy W w) := by
  constructor
  · intro i _
    unfold extBy
    split
    next hi => exact (pos i hi).le
    exact le_rfl
  · refine n.trans (card_le_card ?_)
    intro i hi
    exact mem_filter.mpr ⟨s hi,by simpa [extBy,hi] using pos i hi⟩

lemma makePair (s : W ⊆ D) (n : 3 ≤ W.card)
    (a : x ∈ W) (b : y ∈ W) (ne : x ≠ y)
    (bal : Mass W (H.filter fun U => x ∈ U ↔ y ∉ U)) :
    ∃ w v : Signal, Good D w ∧ Good D v ∧ (∑ i ∈ D, w i) = ∑ i ∈ D, v i ∧
      (D.filter fun i => w i ≠ v i) = {x,y} ∧
      ∀ U ∈ H, read D U w ^ 2 = read D U v ^ 2 := by
  obtain ⟨m,pos,bm⟩ := bal
  let d := unitAt x 1 - unitAt y 1
  let g := fun i => |d i| / m i
  obtain ⟨j,hj,hg⟩ := W.exists_max_image g ⟨x,a⟩
  let u := fun i => (g j + 1) * m i
  have h (i) (hi : i ∈ W) : |d i| < u i :=
    (div_lt_iff₀ (pos i hi)).mp ((hg i hi).trans_lt (lt_add_one _))
  have pt (i) (hi : i ∈ W) : 0 < (u+d) i ∧ 0 < (u-d) i := by
    simp only [Pi.add_apply,Pi.sub_apply]
    constructor <;> linarith [(abs_lt.mp (h i hi)).1,(abs_lt.mp (h i hi)).2]
  refine ⟨extBy W (u+d),extBy W (u-d),goodExt s n _ (fun i hi => (pt i hi).1),
    goodExt s n _ (fun i hi => (pt i hi).2),?_,?_,?_⟩
  · have t : read D ∅ (extBy W (u+d)) = read D ∅ (extBy W (u-d)) := by
      rw [readExt s,readExt s,read_add,read_sub _ _ u d,show read W ∅ d = 0 by
        simp [d,read_sub,pulse a,pulse b]]
      ring
    simpa [read] using t
  · ext i
    rw [mem_filter,mem_insert,mem_singleton]
    simp only [extBy,Pi.add_apply,Pi.sub_apply,d,unitAt]
    by_cases p : i = x
    · subst i
      simp [a,s a,ne] <;> linarith
    by_cases q : i = y
    · subst i
      simp [b,s b,p] <;> linarith
    simp [p,q]
  · intro U hu
    rw [readExt s,readExt s,read_add,read_sub _ _ u d]
    by_cases sep : x ∈ U ↔ y ∉ U
    · have h0 := bm U (mem_filter.mpr ⟨hu,sep⟩)
      rw [show read W U u = 0 from (read_scale _ _ _ _).trans (by rw [h0,mul_zero])]
      ring
    · have e : x ∈ U ↔ y ∈ U := by tauto
      rw [show read W U d = 0 by simp only [d,read_sub,pulse a,pulse b,e,sub_self]]
      ring
end BalancedCuts

open Finset
namespace BalancedCuts
variable {D W U V : Block} {H F A : Family} {x y : ℕ}

lemma keepXY (p : ∀ U ∈ A, x ∈ U ↔ y ∉ U)
    (a : x ∈ D) (b : y ∈ D) (n : ℕ) :
    x ∈ (peel (A.image (side D x)))^[n] D ∧
    y ∈ (peel (A.image (side D x)))^[n] D := by
  induction n with
  | zero => exact ⟨a,b⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · refine mem_filter.mpr ⟨ih.1,?_⟩
      intro U hu V hv _ _
      obtain ⟨Z,_,rfl⟩ := mem_image.mp hu
      exact (sideMem a).mpr Iff.rfl
    · refine mem_filter.mpr ⟨ih.2,?_⟩
      intro U hu V hv _ e
      obtain ⟨Z,hz,rfl⟩ := mem_image.mp hv
      have eq := (sideMem b).mp e
      have := p Z hz
      tauto

lemma supportMass (s : W ⊆ D)
    (fix : peel (A.image (side D x)) W = W)
    (a : x ∈ W) (b : y ∈ W)
    (seps : ∀ U ∈ A, x ∈ U ↔ y ∉ U) (sub : A ⊆ H)
    (h : ∀ G ∈ H.powersetCard 4, ∃ U ∈ G, ∃ V ∈ G, U ≠ V ∧ ¬ Cross D U V) :
    Mass W A := by
  obtain ⟨K,k,c,mx⟩ := topCross A W
  have p (U) (hu : U ∈ K) : Split W U := by
    have t := seps U (k hu)
    by_cases l : x ∈ U
    · exact ⟨⟨x,mem_inter.mpr ⟨a,l⟩⟩,y,mem_sdiff.mpr ⟨b,t.mp l⟩⟩
    · exact ⟨⟨y,mem_inter.mpr ⟨b,by tauto⟩⟩,x,mem_sdiff.mpr ⟨a,l⟩⟩
  obtain ⟨m,pos,bal⟩ := threeMass (smallClique (k.trans sub) s c h) p
    (fun U u V v e => Or.inl (c U u V v e))
  refine ⟨m,pos,?_⟩
  intro U hu
  by_cases l : U ∈ K
  · exact bal U l
  obtain ⟨V,hv,q⟩ := mx U hu l
  rcases sideClass s fix hu (k hv) a b (seps U hu) (seps V (k hv)) q with e|e
  · rw [restrictRead m e,bal V hv]
  · rw [flipRead m e,bal V hv,neg_zero]
end BalancedCuts
open Finset BalancedCuts in
theorem Conjectures.TriangleLogSaving.Jr02 : (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let crossOn := fun S U V : Finset ℕ =>
  (S ∩ U ∩ V).Nonempty ∧ ((S ∩ U) \ V).Nonempty ∧
  ((S ∩ V) \ U).Nonempty ∧ (S \ (U ∪ V)).Nonempty
∀ D : Finset ℕ, ∀ H : Finset (Finset ℕ), H ⊆ D.powerset →
  (∀ G ∈ H.powersetCard 4, ∃ U ∈ G, ∃ V ∈ G, U ≠ V ∧ ¬ crossOn D U V) →
  ∀ E ∈ H, ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
  let F := ((H.erase E).filter fun U => x ∈ U ↔ y ∉ U).image
    (fun U => if x ∈ U then U else D \ U)
  let step := fun W : Finset ℕ => W.filter fun z =>
    ∀ A ∈ F, ∀ B ∈ F, A ∩ W ⊆ B ∩ W → z ∈ B → z ∈ A
  ((step^[D.card]) D = {x,y} ↔
    ¬ ∃ w v : ℕ → ℝ, good D w ∧ good D v ∧ (∑ i ∈ D, w i) = ∑ i ∈ D, v i ∧
      (D.filter fun i => w i ≠ v i) = {x,y} ∧
      ∀ U ∈ H.erase E, sq D U w = sq D U v)) := by
  classical
  intro good sq cross D H _ lim E _ x hx y hy ne F step
  let A := (H.erase E).filter fun U => x ∈ U ↔ y ∉ U
  let W := (peel (A.image (side D x)))^[D.card] D
  have sep (U) (h : U ∈ A) : x ∈ U ↔ y ∉ U := (mem_filter.mp h).2
  constructor
  · intro eq bad
    obtain ⟨w,v,hw,hv,t,e,z⟩ := bad
    have p (U) (h : U ∈ A.image (side D x)) : read D U (w+v) = 0 := by
      obtain ⟨Z,k,rfl⟩ := mem_image.mp h
      exact makesMass hx hy t e (sep Z k) (z Z (mem_filter.mp k).1)
    have sub := keepPos (fun i hi => show 0 ≤ (w+v) i from add_nonneg (hw.1 i hi) (hv.1 i hi)) p D.card
    change W = _ at eq
    have a : (D.filter fun i => 0 < w i) ⊆ W := by
      intro i hi
      obtain ⟨h,g⟩ := mem_filter.mp hi
      exact sub (mem_filter.mpr ⟨h,add_pos_of_pos_of_nonneg g (hv.1 i h)⟩)
    have tiny := card_le_card a
    rw [eq,card_pair ne] at tiny
    exact (by decide : ¬ 3 ≤ 2) (hw.2.trans tiny)
  · intro safe
    change W = _
    by_contra bad
    obtain ⟨s,f⟩ := stopLast (A.image (side D x)) D
    obtain ⟨a,b⟩ := keepXY sep hx hy D.card
    have t : ({x,y} : Block) ⊆ W := insert_subset a (singleton_subset_iff.mpr b)
    have n := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨t,Ne.symm bad⟩)
    rw [card_pair ne] at n
    have m := supportMass s f a b sep (show A ⊆ H from fun i hi =>
      mem_of_mem_erase (mem_filter.mp hi).1) lim
    exact safe (makePair s n a b ne m)
