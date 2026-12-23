import Mathlib
open Finset
namespace BalancedCuts

-- The small-family balancing proof follows JZ08.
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

def Full (D : Block) (F : Family) :=
  ∀ d : Signal, (∀ U ∈ F, read D U d = 0) → ∀ x ∈ D, d x = 0

def Split (D U : Block) := (D ∩ U).Nonempty ∧ (D \ U).Nonempty
def Opp (x y : ℕ) (U : Block) := (y ∈ U ↔ x ∉ U)

lemma zero_iff (m : Signal) : read D U m = 0 ↔ 2 * (∑ x ∈ D ∩ U, m x) = ∑ x ∈ D, m x := by
  rw [read_eq,sum_ite_mem,sub_eq_zero,eq_comm]

lemma read_scale (D U : Block) (m : Signal) (c : ℝ) :
    read D U (fun i => c * m i) = c * read D U m := by
  unfold read
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by split <;> ring

lemma perturb {m : Signal} (pos : ∀ x ∈ D, 0 < m x)
    (bal : ∀ U ∈ F, read D U m = 0)
    (safe : ∀ w v : Signal, (∀ x ∈ D, 0 < w x ∧ 0 < v x) →
      (∀ U ∈ H, read D U w ^ 2 = read D U v ^ 2) → ∀ x ∈ D, w x = v x) :
    Full D (H \ F) := by
  intro d hd x hx
  let g := fun i => |d i| / m i
  obtain ⟨j,hj,hg⟩ := D.exists_max_image g ⟨x,hx⟩
  let u := fun i => (g j + 1) * m i
  have hu (i) (hi : i ∈ D) : |d i| < u i :=
    (div_lt_iff₀ (pos i hi)).mp ((hg i hi).trans_lt (lt_add_one _))
  have e := safe (u+d) (u-d) (fun i hi => by
    simp only [Pi.add_apply,Pi.sub_apply]
    constructor <;> linarith [(abs_lt.mp (hu i hi)).1,(abs_lt.mp (hu i hi)).2]) (by
      intro U hU
      rw [read_add,read_sub]
      by_cases p : U ∈ F
      · rw [show read D U u = 0 by exact (read_scale _ _ m (g j + 1)).trans (by rw [bal U p,mul_zero])]
        ring
      · rw [hd U (mem_sdiff.mpr ⟨hU,p⟩)]
        ring) x hx
  simp only [Pi.add_apply,Pi.sub_apply] at e
  linarith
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

section geometry
variable {m : Signal}
def Half (D : Block) (m : Signal) (A : Block) :=
  A ⊆ D ∧ 2 * (∑ x ∈ A, m x) = ∑ x ∈ D, m x

lemma halves (e : read D U m = 0) : Half D m (D ∩ U) ∧ Half D m (D \ U) := by
  have h := (zero_iff m).mp e
  refine ⟨⟨inter_subset_left,h⟩,sdiff_subset,?_⟩
  have g := sum_sdiff (f:=m) (show D ∩ U ⊆ D from inter_subset_left)
  rw [sdiff_inter_self_left] at g
  linarith

lemma meets (pos : ∀ x ∈ D, 0 < m x) (a : Half D m U) (b : Half D m V)
    (h : U ≠ D \ V) : ∃ x ∈ U, x ∈ V := by
  by_contra! bad
  have h1 : U ⊆ D \ V := fun x hx => mem_sdiff.mpr ⟨a.1 hx,bad x hx⟩
  have h2 : U ⊂ D \ V := ⟨h1,fun z => h (Subset.antisymm h1 z)⟩
  obtain ⟨x,hx,hn⟩ := (ssubset_iff_of_subset h1).mp h2
  have ht : 0 < ∑ y ∈ (D \ V) \ U, m y := sum_pos
    (fun y hy => pos y (mem_sdiff.mp (mem_sdiff.mp hy).1).1) ⟨x,mem_sdiff.mpr ⟨hx,hn⟩⟩
  linarith only [ht,sum_sdiff (f:=m) h1,sum_sdiff (f:=m) b.1,a.2,b.2]

lemma classify (pos : ∀ x ∈ D, 0 < m x) (hu : read D U m = 0) (hv : read D V m = 0) :
    Cross D U V ∨ D ∩ U = D ∩ V ∨ D ∩ U = D \ V := by
  by_cases e : D ∩ U = D ∩ V
  · exact Or.inr (Or.inl e)
  by_cases g : D ∩ U = D \ V
  · exact Or.inr (Or.inr g)
  obtain ⟨u,w⟩ := halves hu
  obtain ⟨v,t⟩ := halves hv
  have r (A : Block) : D \ (D ∩ A) = D \ A := by ext;simp
  have s (A : Block) : D \ (D \ A) = D ∩ A := by ext;simp
  obtain ⟨a,p,q⟩ := meets pos u v (by rw [r]; exact g)
  obtain ⟨b,i,j⟩ := meets pos u t (by rw [s]; exact e)
  obtain ⟨c,k,l⟩ := meets pos v w (by rw [s]; exact Ne.symm e)
  obtain ⟨d,y,z⟩ := meets pos w t (by
    rw [s]
    intro a
    have := congrArg (fun X => D \ X) a
    exact g (by simpa only [s,r] using this))
  exact Or.inl ⟨⟨a,mem_inter.mpr ⟨p,(mem_inter.mp q).2⟩⟩,
    ⟨b,mem_sdiff.mpr ⟨i,(mem_sdiff.mp j).2⟩⟩,⟨c,mem_sdiff.mpr ⟨k,(mem_sdiff.mp l).2⟩⟩,
    d,mem_sdiff.mpr ⟨(mem_sdiff.mp y).1,fun o => (mem_union.mp o).elim
      (mem_sdiff.mp y).2 (mem_sdiff.mp z).2⟩⟩

lemma split_of (ne : D.Nonempty) (pos : ∀ x ∈ D, 0 < m x) (u : read D U m = 0) :
    Split D U := by
  have p (A : Block) (h : Half D m A) : A.Nonempty := by
    by_contra! t
    have a := h.2
    rw [t,sum_empty,mul_zero] at a
    exact (sum_pos pos ne).ne a
  exact ⟨p _ (halves u).1,p _ (halves u).2⟩
end geometry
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

end BalancedCuts
open Finset
namespace BalancedCuts
variable {D W U V : Block} {H F A : Family} {x y : ℕ}
def Good (D : Block) (w : Signal) :=
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card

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

end BalancedCuts
open Finset
namespace BalancedCuts
variable {D W U V : Block} {H F A : Family} {x y : ℕ}

variable {K P : Family} {p : Block → Block}

lemma capFamily (sub : A ⊆ H)
    (links : ∀ U ∈ H, p U ∈ P ∧ U ⊆ p U)
    (roots : ∀ U ∈ P, p U = U)
    (sep : ∀ U ∈ H \ P, ∀ V ∈ H \ P, U ≠ V → p U = p V → Disjoint U V)
    (few : ∀ G ∈ P.powersetCard 4, ∃ U ∈ G, ∃ V ∈ G, U ≠ V ∧ Disjoint U V)
    (ints : ∀ U ∈ A, ∀ V ∈ A, U ≠ V → (U ∩ V).Nonempty) :
    A.card ≤ 6 ∧ ∀ K ⊆ A, Clique W K → K.card ≤ 3 := by
  have small : (A.image p).card ≤ 3 := by
    by_contra! h
    obtain ⟨G,g,n⟩ := exists_subset_card_eq (show 4 ≤ (A.image p).card by omega)
    have t : A.image p ⊆ P := by
      intro U hu
      obtain ⟨V,hv,rfl⟩ := mem_image.mp hu
      exact (links V (sub hv)).1
    obtain ⟨_,u,_,v,ne,d⟩ := few G (mem_powersetCard.mpr ⟨g.trans t,n⟩)
    obtain ⟨U,hu,rfl⟩ := mem_image.mp (g u)
    obtain ⟨V,hv,rfl⟩ := mem_image.mp (g v)
    obtain ⟨i,hi⟩ := ints U hu V hv (fun e => ne (congrArg p e))
    exact disjoint_left.mp d ((links U (sub hu)).2 (mem_inter.mp hi).1)
      ((links V (sub hv)).2 (mem_inter.mp hi).2)
  have same (U) (u : U ∈ A) (V) (v : V ∈ A)
      (ne : U ≠ V) (e : p U = p V) : U ∈ P ∨ V ∈ P := by
    by_contra! z
    have d := sep U (mem_sdiff.mpr ⟨sub u,z.1⟩) V (mem_sdiff.mpr ⟨sub v,z.2⟩) ne e
    obtain ⟨i,hi⟩ := ints U u V v ne
    exact disjoint_left.mp d (mem_inter.mp hi).1 (mem_inter.mp hi).2
  constructor
  · have r : A ∩ P ⊆ A.image p := by
      intro U hu
      obtain ⟨u,v⟩ := mem_inter.mp hu
      exact mem_image.mpr ⟨U,u,roots U v⟩
    have q : (A \ P).card = ((A \ P).image p).card := by
      symm
      apply card_image_of_injOn
      intro U hu V hv e
      obtain ⟨u,y⟩ := mem_sdiff.mp hu
      obtain ⟨v,z⟩ := mem_sdiff.mp hv
      by_contra ne
      exact (same U u V v ne e).elim y z
    have t := card_le_card (image_mono (f:=p) (show A \ P ⊆ A from sdiff_subset))
    have w := card_le_card r
    have h := card_inter_add_card_sdiff A P
    omega
  · intro K k c
    have inj : Set.InjOn p K := by
      intro U hu V hv e
      by_contra ne
      have cr := c U hu V hv ne
      rcases same U (k hu) V (k hv) ne e with a|a
      · obtain ⟨i,hi⟩ := cr.2.2.1
        obtain ⟨yi,no⟩ := mem_sdiff.mp hi
        exact no (by rw [← roots U a,e]; exact (links V (sub (k hv))).2 (mem_inter.mp yi).2)
      · obtain ⟨i,hi⟩ := cr.2.1
        obtain ⟨yi,no⟩ := mem_sdiff.mp hi
        exact no (by rw [← roots V a,← e]; exact (links U (sub (k hu))).2 (mem_inter.mp yi).2)
    rw [← card_image_of_injOn inj]
    exact (card_le_card (image_mono p k)).trans small
end BalancedCuts

open Finset
namespace BalancedCuts
variable {D W U V : Block} {H F A : Family} {x y : ℕ}

lemma moveRead (s : W ⊆ D) {g : Block → Block} (m : Signal)
    (a : g U = U ∨ g U = D \ U) :
    read W (g U) m = 0 ↔ read W U m = 0 := by
  rcases a with e|e
  · rw [e]
  · rw [flipRead (U:=g U) (V:=U) m (fun i hi => by simp [e,s hi]),neg_eq_zero]

lemma moveMass (s : W ⊆ D) {K : Family} (k : K ⊆ A)
    {f g : Block → Block}
    (fk : ∀ U ∈ A, f U ∈ K)
    (gg : ∀ U ∈ A, g U = U ∨ g U = D \ U)
    (eq : ∀ i ∈ W, ∀ U ∈ A, i ∈ g U ↔ i ∈ g (f U)) (h : Mass W K) :
    Mass W A := by
  obtain ⟨m,p,q⟩ := h
  refine ⟨m,p,fun U hu => (moveRead s m (gg U hu)).mp ?_⟩
  rw [restrictRead m (fun i hi => eq i hi U hu)]
  exact (moveRead s m (gg _ (k (fk U hu)))).mpr (q _ (fk U hu))

lemma agreeRep
    (nn : W.Nonempty) (mass : Mass W A)
    (nc : ∀ U ∈ A, ∀ V ∈ A, ¬ W ⊆ U ∪ V) :
    (∀ U ∈ A, ∀ V ∈ A, U ≠ V → (U ∩ V).Nonempty) ∧
    (∀ U ∈ A, ∀ V ∈ A, ¬ Cross W U V → W ∩ U = W ∩ V) ∧
    (∀ U ∈ A, Split W U) := by
  obtain ⟨m,pos,bal⟩ := mass
  have ne (U) (u : U ∈ A) (V) (v : V ∈ A) : W ∩ U ≠ W \ V := by
    intro h
    apply nc U u V v
    intro i hi
    refine mem_union.mpr ?_
    by_cases b : i ∈ V
    · exact Or.inr b
    exact Or.inl (mem_inter.mp (show i ∈ W ∩ U by rw [h]; exact mem_sdiff.mpr ⟨hi,b⟩)).2
  refine ⟨?_,?_,fun U u => split_of nn pos (bal U u)⟩
  · intro U u V v _
    obtain ⟨i,j,l⟩ := meets pos (halves (bal U u)).1 (halves (bal V v)).1
      (by simpa using ne U u V v)
    exact ⟨i,mem_inter.mpr ⟨(mem_inter.mp j).2,(mem_inter.mp l).2⟩⟩
  · exact fun U u V v e => ((classify pos (bal U u) (bal V v)).resolve_left e).resolve_right (ne U u V v)

lemma projectTo {K : Family} (mx : ∀ U ∈ A, U ∉ K → ∃ V ∈ K, ¬ Cross W U V)
    (k : K ⊆ A)
    (eq : ∀ U ∈ A, ∀ V ∈ A, ¬ Cross W U V → W ∩ U = W ∩ V) :
    ∃ f : Block → Block, (∀ U ∈ A, f U ∈ K) ∧ (∀ U ∈ K, f U = U) ∧
      ∀ i ∈ W, ∀ U ∈ A, i ∈ U ↔ i ∈ f U := by
  have p (U) (u : U ∈ A) :
      ∃ V ∈ K, (U ∈ K → V = U) ∧ W ∩ U = W ∩ V := by
    by_cases v : U ∈ K
    · exact ⟨U,v,fun _ => rfl,rfl⟩
    obtain ⟨V,hv,e⟩ := mx U u v
    exact ⟨V,hv,fun a => (v a).elim,eq U u V (k hv) e⟩
  choose! f hf using p
  refine ⟨f,fun U u => (hf U u).1,fun U u => (hf U (k u)).2.1 u,?_⟩
  intro i hi U hu
  simpa [hi] using congrArg (fun X : Block => i ∈ X) (hf U hu).2.2
end BalancedCuts

open Finset BalancedCuts in
theorem Conjectures.TriangleLogSaving.Jr01 : (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
let full := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ d : ℕ → ℝ, (∀ U ∈ H,
    (∑ x ∈ D, if x ∈ U then -d x else d x) = 0) → ∀ x ∈ D, d x = 0
let crossOn := fun S U V : Finset ℕ =>
  (S ∩ U ∩ V).Nonempty ∧ ((S ∩ U) \ V).Nonempty ∧
  ((S ∩ V) \ U).Nonempty ∧ (S \ (U ∪ V)).Nonempty
∀ D : Finset ℕ, 3 ≤ D.card → ∀ H P : Finset (Finset ℕ), H.Nonempty → H ⊆ D.powerset → P ⊆ H →
  ∀ p : Finset ℕ → Finset ℕ, (∀ U ∈ H, p U ∈ P ∧ U ⊆ p U) →
  (∀ U ∈ P, p U = U) →
  (∀ U ∈ H \ P, ∀ V ∈ H \ P, U ≠ V → p U = p V → Disjoint U V) →
  (∀ G ∈ P.powersetCard 4, ∃ U ∈ G, ∃ V ∈ G, U ≠ V ∧ Disjoint U V) →
  (robust D H ↔
    (∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
      (∃ U ∈ P, ∃ V ∈ P, (D.filter fun x => 0 < w x ∨ 0 < v x) ⊆ U ∪ V) →
      (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ x ∈ D, w x = v x) ∧
    ∀ E ∈ H, ∀ A ∈ (H.erase E).powerset, A.card ≤ 6 →
      (∀ U ∈ A, ∀ V ∈ A, U ≠ V → (U ∩ V).Nonempty) →
      ∀ K ∈ A.powerset, K.card ≤ 3 →
      ∀ f g : Finset ℕ → Finset ℕ, (∀ U ∈ A, f U ∈ K) → (∀ U ∈ K, f U = U) →
      (∀ U ∈ A, g U = U ∨ g U = D \ U) →
      let W := D.filter fun x => ∀ U ∈ A, (x ∈ g U ↔ x ∈ g (f U))
      3 ≤ W.card → (∀ U ∈ K, (W ∩ U).Nonempty ∧ (W \ U).Nonempty) →
      (∀ U ∈ K, ∀ V ∈ K, U ≠ V → crossOn W U V) →
      full W (H.erase E \ A))) := by
  classical
  intro good sq robust full cross D _ H P _ _ _ p links roots sep few
  constructor
  · intro safe
    refine ⟨fun E he w v a b _ => safe E he w v a b,?_⟩
    intro E he A _ _ _ K ka n f g fk _ gg W m splits clique
    have s : W ⊆ D := filter_subset _ _
    have b := moveMass (W:=W) s (mem_powerset.mp ka) fk gg
      (fun i hi => (mem_filter.mp hi).2)
      (threeMass n (D:=W) splits (fun U u V v ne => Or.inl (clique U u V v ne)))
    obtain ⟨z,pos,bal⟩ := b
    refine perturb (H:=H.erase E) pos bal ?_
    intro w v t a i hi
    have eq := safe E he _ _ (goodExt s m w (fun j hj => (t j hj).1))
        (goodExt s m v (fun j hj => (t j hj).2)) (by
      intro U hu
      change read D U (extBy W w) ^ 2 = read D U (extBy W v) ^ 2
      rw [readExt s,readExt s]
      exact a U hu) i (s hi)
    simpa [extBy,hi] using eq
  · rintro ⟨localP,h⟩ E he w v a b e
    let S := D.filter fun i => 0 < w i ∨ 0 < v i
    by_cases loc : ∃ U ∈ P, ∃ V ∈ P, S ⊆ U ∪ V
    · exact localP E he w v a b loc e
    have sd : S ⊆ D := filter_subset _ _
    have sz : 3 ≤ S.card := by
      refine a.2.trans (card_le_card ?_)
      intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,Or.inl (mem_filter.mp hi).2⟩
    have out (i) (hi : i ∈ D) (z : i ∉ S) : w i = 0 ∧ v i = 0 := by
      have no : ¬(0 < w i ∨ 0 < v i) := fun t => z (mem_filter.mpr ⟨hi,t⟩)
      exact ⟨le_antisymm (not_lt.mp (not_or.mp no).1) (a.1 i hi),
        le_antisymm (not_lt.mp (not_or.mp no).2) (b.1 i hi)⟩
    let A := (H.erase E).filter fun U => read D U (w+v) = 0
    have sub : A ⊆ H := fun i hi => mem_of_mem_erase (mem_filter.mp hi).1
    have mass : Mass S A := by
      refine ⟨w+v,?_,?_⟩
      · intro i hi
        obtain ⟨h,t⟩ := mem_filter.mp hi
        rcases t with t|t
        · exact add_pos_of_pos_of_nonneg t (b.1 i h)
        · exact add_pos_of_nonneg_of_pos (a.1 i h) t
      · intro U hu
        refine Eq.trans ?_ (show read D U (w+v) = 0 from (mem_filter.mp hu).2)
        exact sum_subset sd fun i hi z => by simp [(out i hi z).1,(out i hi z).2]
    have notCovered (U) (u : U ∈ A) (V) (r : V ∈ A) : ¬ S ⊆ U ∪ V := by
      have t := links U (sub u)
      have q := links V (sub r)
      exact fun k => loc ⟨_,t.1,_,q.1,k.trans (union_subset_union t.2 q.2)⟩
    obtain ⟨ints,eq,spl⟩ := agreeRep (card_pos.mp (by omega : 0 < S.card)) mass notCovered
    obtain ⟨m,small⟩ := capFamily (W:=S) sub links roots sep few ints
    obtain ⟨K,k,c,mx⟩ := topCross A S
    obtain ⟨f,fk,ff,ag⟩ := projectTo mx k eq
    let W := D.filter fun i => ∀ U ∈ A, i ∈ U ↔ i ∈ f U
    have ss : S ⊆ W := fun i hi => mem_filter.mpr ⟨sd hi,ag i hi⟩
    have wd : W ⊆ D := filter_subset _ _
    have z : Full W (H.erase E \ A) := by
      refine h E he A (mem_powerset.mpr (filter_subset _ _)) m ints K
        (mem_powerset.mpr k) (small K k c) f id fk ff (fun _ _ => Or.inl rfl)
        (sz.trans (card_le_card ss)) ?_ ?_
      · intro U hu
        change Split W U
        obtain ⟨⟨i,t⟩,j,r⟩ := spl U (k hu)
        exact ⟨⟨i,inter_subset_inter_right ss t⟩,j,sdiff_subset_sdiff ss Subset.rfl r⟩
      · intro U hu V hv ne
        change Cross W U V
        obtain ⟨⟨i,t⟩,⟨j,r⟩,⟨l,q⟩,x,u⟩ := c U hu V hv ne
        refine ⟨⟨i,?_⟩,⟨j,?_⟩,⟨l,?_⟩,x,?_⟩ <;>
          simp only [mem_inter,mem_sdiff] at t r q u ⊢ <;> grind
    have zero : ∀ U ∈ H.erase E \ A, read W U (w-v) = 0 := by
      intro U hu
      obtain ⟨u,r⟩ := mem_sdiff.mp hu
      have g : read D U (w+v) ≠ 0 := fun t => r (mem_filter.mpr ⟨u,t⟩)
      rw [read_add] at g
      have t : read D U w = read D U v := (sq_eq_sq_iff_eq_or_eq_neg.mp
        (show read D U w ^ 2 = read D U v ^ 2 from e U u)).resolve_right
          (fun h => g (add_eq_zero_iff_eq_neg.mpr h))
      refine Eq.trans ?_ (show read D U (w-v) = 0 by rw [read_sub,t,sub_self])
      apply sum_subset wd
      intro i hi ni
      obtain ⟨aa,bb⟩ := out i hi (fun x => ni (ss x))
      simp [aa,bb]
    intro i hi
    by_cases y : i ∈ W
    · exact sub_eq_zero.mp (z (w-v) zero i y)
    obtain ⟨aa,bb⟩ := out i hi (fun x => y (ss x))
    exact aa.trans bb.symm
