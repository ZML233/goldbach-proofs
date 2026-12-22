import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

open Finset

open scoped Classical
private abbrev Rw7 := Finset ℕ
private abbrev Fa7 := Finset Rw7
private def sGood (D : Rw7) (w : ℕ → ℝ) :=
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
private def sDot (D U : Rw7) (w : ℕ → ℝ) := ∑ x ∈ D, if x ∈ U then -w x else w x
private def sRecover (D : Rw7) (H : Fa7) :=
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, sGood D w → sGood D v →
    (D.filter fun x => 0 < w x ∨ 0 < v x).card ≤ 6 →
    (∀ U ∈ H.erase E, sDot D U w ^ 2 = sDot D U v ^ 2) → ∀ i ∈ D, w i = v i
private def sCriterion (D : Rw7) (B K : Fa7) :=
  ∀ A ∈ D.powersetCard 3, ∀ C ∈ D.powersetCard 3, Disjoint A C →
    let W := A ∪ C
    let edges := (A ×ˢ C).image fun z => ({z.1,z.2} : Rw7)
    ((B.image fun U => U ∩ W).erase ∅ = edges) →
    ∀ x ∈ W, 2 ≤ (K.filter fun U => (U ∩ W).card = 1 ∧ x ∉ U).card

variable {D W T U V E A C : Rw7} {B K H P Q R : Fa7} {x y z : ℕ} {w v m d : ℕ → ℝ}

private lemma sDotSum (D U : Rw7) (w : ℕ → ℝ) :
    sDot D U w = (∑ x ∈ D, w x) - 2 * ∑ x ∈ D ∩ U, w x := by
  have he : D ∩ U = D.filter (fun x => x ∈ U) := by ext; simp
  unfold sDot
  rw [he,sum_filter,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split <;> ring

private lemma sRestrict (h : W ⊆ D) (f : ℕ → ℝ)
    (z : ∀ i ∈ D, i ∉ W → f i = 0) : (∑ i ∈ D, f i) = ∑ i ∈ W, f i :=
  (sum_subset h z).symm

private lemma sDotW (h : W ⊆ D) (f : ℕ → ℝ)
    (z : ∀ i ∈ D, i ∉ W → f i = 0) (U : Rw7) : sDot D U f = sDot W U f := by
  unfold sDot
  exact sRestrict h _ (fun i hi hn => by simp [z i hi hn])

private lemma sPair {S : Rw7} (h : S.card = 2) (i : ℕ) (hi : i ∈ S) :
    ∃ j ∈ S, i ≠ j ∧ S = {i,j} := by
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (S.erase i).card = 1 by rw [card_erase_of_mem hi,h])
  have t := mem_erase.mp (show j ∈ S.erase i by rw [hj]; simp)
  exact ⟨j,t.2,t.1.symm,by rw [← hj,insert_erase hi]⟩

private lemma sUnique {F : Fa7} (bd : F.card ≤ 1) (u : U ∈ F) (v : V ∈ F) : U = V :=
  card_le_one.mp bd U u V v

private lemma sEraseOne (hk : K ⊆ H) (ne : H.Nonempty) (bd : K.card ≤ 1) :
    ∃ E ∈ H, ∀ U ∈ H.erase E, U ∉ K := by
  by_cases ok : K.Nonempty
  · obtain ⟨e,he⟩ := ok
    exact ⟨e,hk he,fun _ hu h => (mem_erase.mp hu).1 (sUnique bd h he)⟩
  obtain ⟨e,he⟩ := ne
  exact ⟨e,he,fun u _ hu => ok ⟨u,hu⟩⟩

-- If the singleton tests all point to the same vertex after an erasure,
-- give that vertex half the mass and perturb along the bipartition.
private lemma sForward (ne : B.Nonempty) (parent : ∀ U ∈ K, U.card = 2 ∧ ∃ V ∈ B, U ⊆ V)
    (rr : sRecover D (B ∪ K)) : sCriterion D B K := by
  intro A hA C hC dis W edges trace x hx
  obtain ⟨ad,ca⟩ := mem_powersetCard.mp hA
  obtain ⟨cd,cc⟩ := mem_powersetCard.mp hC
  have wd : W ⊆ D := union_subset ad cd
  have cw : W.card = 6 := by rw [show W = A ∪ C from rfl,card_union_of_disjoint dis,ca,cc]
  by_contra! bd
  obtain ⟨E,he,off⟩ := sEraseOne (H := B ∪ K)
    (fun _ h => mem_union_right _ (mem_filter.mp h).1)
    (ne.mono subset_union_left) (Nat.le_of_lt_succ bd)
  let f (Y : Rw7) (i : ℕ) : ℝ :=
    if i ∈ W then (if i = x then 8 else 0) + 1 + (if i ∈ Y then 2 else 0) else 0
  have pos (Y : Rw7) (i : ℕ) (hi : i ∈ W) : 0 < f Y i := by
    unfold f
    rw [ite_eq_left hi]
    split_ifs <;> norm_num
  have g (Y : Rw7) : sGood D (f Y) := by
    constructor
    · intro i _
      by_cases wi : i ∈ W
      · exact (pos Y i wi).le
      simp [f,wi]
    have s : W ⊆ D.filter (fun i => 0 < f Y i) :=
      fun i h => mem_filter.mpr ⟨wd h,pos Y i h⟩
    exact le_trans (by rw [cw]; decide) (card_le_card s)
  have s : (D.filter fun i => 0 < f A i ∨ 0 < f C i).card ≤ 6 := by
    rw [← cw]
    apply card_le_card
    intro i hi
    by_contra h
    simp [f,h] at hi
  have mass (Y : Rw7) (sy : Y ⊆ W) (cy : Y.card = 3) : (∑ i ∈ W, f Y i) = 20 := by
    have eq : W.filter (fun i => i ∈ Y) = Y := by
      ext i
      exact mem_filter.trans ⟨And.right,fun h => ⟨sy h,h⟩⟩
    have e : (∑ i ∈ W, f Y i) =
        ∑ i ∈ W, ((if i = x then (8:ℝ) else 0) + 1 + (if i ∈ Y then 2 else 0)) :=
      sum_congr rfl fun i h => by simp only [f,ite_eq_left h]
    rw [e,sum_add_distrib,sum_add_distrib,← sum_filter (p := fun i => i ∈ Y),eq]
    norm_num [hx,cw,cy]
  have dot (Y : Rw7) (sy : Y ⊆ W) (cy : Y.card = 3) (U : Rw7) :
      sDot D U (f Y) = 20 - 2 * ∑ i ∈ U ∩ W, f Y i := by
    rw [sDotW wd _ (fun i _ h => by simp [f,h]),sDotSum,mass Y sy cy,inter_comm]
  have rows (U : Rw7) (hu : U ∈ B) (h : (U ∩ W).Nonempty) : U ∩ W ∈ edges := by
    rw [← trace]
    exact mem_erase.mpr ⟨h.ne_empty,mem_image_of_mem _ hu⟩
  have shape (U : Rw7) (hu : U ∈ (B ∪ K).erase E) (h : (U ∩ W).Nonempty) :
      U ∩ W = {x} ∨ U ∩ W ∈ edges := by
    rcases mem_union.mp (mem_erase.mp hu).2 with u|u
    · exact Or.inr (rows U u h)
    obtain ⟨cu,V,hv,sub⟩ := parent U u
    by_cases one : (U ∩ W).card = 1
    · have xu : x ∈ U := by
        by_contra n
        exact off U hu (mem_filter.mpr ⟨u,one,n⟩)
      exact Or.inl (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨xu,hx⟩)) (by simp [one])).symm
    have le : U ∩ W ⊆ V ∩ W := inter_subset_inter_right sub
    have e := rows V hv (h.mono le)
    have sz : (V ∩ W).card ≤ 2 := by
      obtain ⟨⟨a,c⟩,_,eq⟩ := mem_image.mp e
      rw [← eq]
      exact card_le_two
    have p := card_pos.mpr h
    rw [eq_of_subset_of_card_le le (by omega)]
    exact Or.inr e
  have both (U : Rw7) (hu : U ∈ (B ∪ K).erase E) : sDot D U (f A) ^ 2 = sDot D U (f C) ^ 2 := by
    rw [dot A subset_union_left ca,dot C subset_union_right cc]
    by_cases h : (U ∩ W).Nonempty
    · rcases shape U hu h with e|e
      · rw [e,sum_singleton,sum_singleton]
        rcases mem_union.mp hx with a|c
        · norm_num [f,hx,a,Finset.disjoint_left.mp dis a]
        norm_num [f,hx,c,Finset.disjoint_right.mp dis c]
      obtain ⟨⟨a,c⟩,hac,eq⟩ := mem_image.mp e
      obtain ⟨ha,hc⟩ := mem_product.mp hac
      have nc := Finset.disjoint_left.mp dis ha
      have na := Finset.disjoint_right.mp dis hc
      have n : a ≠ c := by rintro rfl; contradiction
      have wa : a ∈ W := mem_union_left _ ha
      have wc : c ∈ W := mem_union_right _ hc
      rw [← eq]
      simp only [sum_insert,mem_singleton,n,not_false_eq_true,sum_singleton,f,wa,wc,ha,hc,
        nc,na,ite_true,ite_false]
      ring
    rw [not_nonempty_iff_eq_empty.mp h]
    simp
  have same := rr E he (f A) (f C) (g A) (g C) s both x (wd hx)
  rcases mem_union.mp hx with a|c
  · norm_num [f,hx,a,Finset.disjoint_left.mp dis a] at same
  norm_num [f,hx,c,Finset.disjoint_right.mp dis c] at same

private def sThree (W : Rw7) (H : Fa7) :=
  ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card
private abbrev sExposed (T : Rw7) (H : Fa7) (x : ℕ) :=
  ∃ U ∈ H, T ∩ U = {x} ∨ T \ U = {x}
private def sFour (W : Rw7) (H : Fa7) :=
  ∀ T ⊆ W, T.card = 4 → 3 ≤ (T.filter (sExposed T H)).card
private structure Part7 (W : Rw7) (P : Fa7) : Prop where
  cover : ∀ x ∈ W, ∃ U ∈ P, x ∈ U
  uniq : ∀ {U V : Rw7}, U ∈ P → V ∈ P → ∀ {x : ℕ}, x ∈ U → x ∈ V → U = V

private structure S7 where
  W : Rw7
  T : Rw7
  B : Fa7
  K : Fa7
  E : Rw7
  m : ℕ → ℝ
  d : ℕ → ℝ
  lo : 3 ≤ W.card
  hi : W.card ≤ 6
  sub : T ⊆ W
  act : T.Nonempty
  pos : ∀ x ∈ W, 0 < m x
  nz : ∀ x ∈ T, d x ≠ 0
  tot : (∑ x ∈ T, d x) = 0
  lin : ∀ U ∈ B, ∀ V ∈ B, U ≠ V → (U ∩ V).card ≤ 1
  parent : ∀ U ∈ K, U.card = 2 ∧ ∃ V ∈ B, U ⊆ V
  mat : ∀ V ∈ B, ∀ U ∈ K, U ⊆ V → ∀ A ∈ K, A ⊆ V → ∀ x ∈ U, x ∈ A → U = A
  test : sThree W (B ∪ K)
  four : sFour W ((B ∪ K).erase E)
  crit : sCriterion W B K
  read : ∀ U ∈ (B ∪ K).erase E, (∑ x ∈ T ∩ U, d x) = 0 ∨
    2 * (∑ x ∈ W ∩ U, m x) = ∑ x ∈ W, m x

private structure Grid7 (s : S7) (P Q R : Fa7) : Prop where
  first : Part7 s.W P
  second : Part7 s.W Q
  third : Part7 s.W R
  all : s.B = P ∪ Q ∪ R
  pq : Disjoint P Q
  pr : Disjoint P R
  qr : Disjoint Q R
  pe : s.E ∉ P
  qe : s.E ∉ Q

private lemma Grid7.swap {s : S7} (g : Grid7 s P Q R) : Grid7 s Q P R :=
  ⟨g.second,g.first,g.third,by rw [g.all,union_comm P Q],g.pq.symm,g.qr,g.pr,g.qe,g.pe⟩

private lemma Grid7.sb {s : S7} (g : Grid7 s P Q R) : P ⊆ s.B := by
  rw [g.all]; exact subset_union_left.trans subset_union_left
private lemma Grid7.rb {s : S7} (g : Grid7 s P Q R) : R ⊆ s.B := by
  rw [g.all]; exact subset_union_right

private lemma sCap {α : Type} [DecidableEq α] {X Y : Finset α} (h : X ⊆ Y)
    (hc : Y.card ≤ 1) {x y : α} (hx : x ∈ X) (hy : y ∈ X) : x = y :=
  card_le_one.mp hc x (h hx) y (h hy)

private lemma sLess {X Y : Rw7} (h : X ⊆ Y) (x : ℕ) (hx : x ∈ Y) (nx : x ∉ X)
    (p : ∀ x ∈ Y, 0 < m x) : (∑ i ∈ X, m i) < ∑ i ∈ Y, m i := by
  have lt : 0 < ∑ i ∈ Y \ X, m i :=
    sum_pos (fun i hi => p i (mem_sdiff.mp hi).1) ⟨x,mem_sdiff.mpr ⟨hx,nx⟩⟩
  linarith [sum_sdiff h (f := m)]

private lemma sFlip (T U : Rw7) : T \ (T ∩ U) = T \ U := by ext; simp

namespace S7
variable (s : S7)
private abbrev Hh := (s.B ∪ s.K).erase s.E
private abbrev half (A : Rw7) := 2 * (∑ i ∈ A, s.m i) = ∑ i ∈ s.W, s.m i
private abbrev heavy (x : ℕ) := 2 * s.m x = ∑ i ∈ s.W, s.m i

private lemma onB {U : Rw7} (u : U ∈ s.B) (e : U ≠ s.E) : U ∈ s.Hh :=
  mem_erase.mpr ⟨e,mem_union_left _ u⟩

private lemma collision (u : U ∈ s.B) (v : V ∈ s.B)
    (nx : x ≠ y) (xu : x ∈ U) (xv : x ∈ V) (yu : y ∈ U) (yv : y ∈ V) : U = V := by
  by_contra h
  exact nx (card_le_one.mp (s.lin U u V v h) _ (mem_inter.mpr ⟨xu,xv⟩) _ (mem_inter.mpr ⟨yu,yv⟩))

private lemma minT : 2 ≤ s.T.card := by
  obtain ⟨i,hi⟩ := s.act
  by_contra! h
  have c := card_pos.mpr s.act
  obtain ⟨j,hj⟩ := card_eq_one.mp (show s.T.card = 1 by omega)
  have tot := s.tot
  rw [hj,sum_singleton] at tot
  exact s.nz j (by rw [hj];simp) tot

private lemma touch (aw : A ⊆ s.W) (cw : C ⊆ s.W) (a : s.half A) (c : s.half C)
    (wx : x ∈ s.W) (xa : x ∉ A) (xc : x ∉ C) : (A ∩ C).Nonempty := by
  by_contra h
  have dis : Disjoint A C := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
  have lt := sLess (union_subset aw cw) x wx (by simpa using And.intro xa xc) s.pos
  rw [sum_union dis] at lt
  unfold half at a c
  linarith

private lemma comp (aw : A ⊆ s.W) (a : s.half A) : s.half (s.W \ A) := by
  unfold half at *
  linarith [sum_sdiff aw (f := s.m)]

private lemma single (u : U ∈ s.Hh) (tx : x ∈ s.T) (iso : s.T ∩ U = {x}) : s.half (s.W ∩ U) := by
  apply (s.read U u).resolve_left
  rw [iso,sum_singleton]
  exact s.nz x tx

private lemma singleton (u : U ∈ s.Hh) (tx : x ∈ s.T) (iso : s.W ∩ U = {x}) : s.heavy x := by
  have tu : s.T ∩ U = {x} := by
    rw [← inter_eq_left.mpr s.sub,inter_assoc,iso,inter_singleton_of_mem tx]
  have h := s.single u tx tu
  simpa [half,heavy,iso] using h

private lemma away (u : U ∈ s.Hh) (tx : x ∈ s.T) (iso : s.T \ U = {x}) : s.half (s.W \ U) := by
  have h : s.half (s.W ∩ U) := by
    apply (s.read U u).resolve_left
    intro z
    have eq := sum_sdiff (show s.T ∩ U ⊆ s.T from inter_subset_left) (f := s.d)
    rw [sFlip,iso,sum_singleton,z,add_zero,s.tot] at eq
    exact s.nz x tx eq
  simpa only [sFlip] using s.comp inter_subset_left h

private lemma lone (tx : x ∈ s.T) (v : sExposed s.W s.Hh x) : s.heavy x := by
  obtain ⟨U,u,h|h⟩ := v
  · exact s.singleton u tx h
  have eq : s.T \ U = {x} := by
    rw [← inter_eq_left.mpr s.sub,inter_sdiff_assoc,h,inter_singleton_of_mem tx]
  simpa [half,heavy,h] using s.away u tx eq

private lemma heavyEq (wx : x ∈ s.W) (wy : y ∈ s.W) (a : s.heavy x) (b : s.heavy y) : x = y := by
  have t := s.lo
  obtain ⟨i,hi,ni⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Rw7).card < s.W.card from lt_of_le_of_lt card_le_two t)
  simp only [mem_insert,mem_singleton,not_or] at ni
  have e := s.touch (singleton_subset_iff.mpr wx) (singleton_subset_iff.mpr wy)
    (by simpa [half,heavy] using a) (by simpa [half,heavy] using b) hi
    (by simpa using ni.1) (by simpa using ni.2)
  obtain ⟨j,hj⟩ := e
  simp at hj
  exact hj.1.symm.trans hj.2
end S7

private lemma sVacant (pc : P.card = 20) (pt : Part7 W P) (hi : W.card ≤ 6) (E : Rw7) :
    ∃ U ∈ P.erase E, W ∩ U = ∅ := by
  by_contra! h
  have count : (P.erase E).card ≤ W.card := by
    have hh (U : Rw7) (hu : U ∈ P.erase E) : ∃ i, i ∈ W ∧ i ∈ U := by
      obtain ⟨i,hi⟩ := h U hu
      exact ⟨i,mem_inter.mp hi⟩
    choose! f hf using hh
    apply card_le_card_of_injOn f
    · exact fun i hi => (hf i hi).1
    intro U hu V hv e
    exact pt.uniq (mem_erase.mp hu).2 (mem_erase.mp hv).2 (hf U hu).2 (by rw [e];exact (hf V hv).2)
  by_cases e : E ∈ P
  · rw [card_erase_of_mem e] at count
    omega
  rw [erase_eq_of_notMem e] at count
  omega

private lemma sMassRead (wd : W ⊆ D) (tw : T ⊆ W) (sw : ∀ i ∈ D, i ∉ W → w i = 0)
    (sv : ∀ i ∈ D, i ∉ W → v i = 0) (st : ∀ i ∈ W, i ∉ T → w i = v i)
    (tot : (∑ i ∈ W, w i) = ∑ i ∈ W, v i)
    (read : sDot D U w ^ 2 = sDot D U v ^ 2) :
    (∑ i ∈ T ∩ U, (w i - v i)) = 0 ∨ 2 * (∑ i ∈ W ∩ U, (w i + v i)) = ∑ i ∈ W, (w i + v i) := by
  have res : (∑ i ∈ W ∩ U, (w i - v i)) = ∑ i ∈ T ∩ U, (w i - v i) := by
    apply sRestrict (inter_subset_inter_right tw) (fun i => w i - v i)
    intro i hi h
    rw [st i (mem_inter.mp hi).1 (fun it => h (mem_inter.mpr ⟨it,(mem_inter.mp hi).2⟩)),sub_self]
  rw [sDotW wd w sw,sDotW wd v sv,sDotSum,sDotSum] at read
  rw [← res,sum_sub_distrib,sum_add_distrib,sum_add_distrib]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp read with h|h
  · left; linarith
  right; linarith

private lemma sOrder (family : Finset Fa7) (sz : family.card = 3)
    (count : ∀ P ∈ family, P.card = 20) (sum : B = family.biUnion id) (cb : B.card = 60) (E : Rw7) :
    ∃ P ∈ family, ∃ Q ∈ family, ∃ R ∈ family,
       B = P ∪ Q ∪ R ∧ Disjoint P Q ∧ Disjoint P R ∧ Disjoint Q R ∧ E ∉ P ∧ E ∉ Q := by
  obtain ⟨U,V,F,hU,hV,hF,uv,uf,vf⟩ := two_lt_card_iff.mp (show 2 < family.card by omega)
  have e : ({U,V,F} : Finset Fa7) = family := eq_of_subset_of_card_le
    (by simp [insert_subset_iff,hU,hV,hF]) (by simp [uv,uf,vf,sz])
  have b : B = U ∪ V ∪ F := by rw [sum,← e]; simp [union_assoc]
  have dis : Disjoint (U ∪ V) F ∧ Disjoint U V := by
    have t := card_union_le U V
    have l := card_union_le (U ∪ V) F
    rw [b] at cb
    have cu := count U hU
    have cv := count V hV
    have cf := count F hF
    constructor <;> apply card_union_eq_card_add_card.mp <;> omega
  obtain ⟨⟨d1,d2⟩,d3⟩ := (show (Disjoint U F ∧ Disjoint V F) ∧ Disjoint U V from
    ⟨disjoint_union_left.mp dis.1,dis.2⟩)
  by_cases u : E ∈ U
  · exact ⟨V,hV,F,hF,U,hU,by rw [b]; ac_rfl,d2,d3.symm,d1.symm,
      disjoint_left.mp d3 u,disjoint_left.mp d1 u⟩
  by_cases v : E ∈ V
  · exact ⟨U,hU,F,hF,V,hV,by rw [b]; ac_rfl,d1,d3,d2.symm,u,disjoint_left.mp d2 v⟩
  exact ⟨U,hU,V,hV,F,hF,b,d3,d1,d2,u,v⟩

private def sFront (T : Rw7) (P : Fa7) := P.filter fun U => (T ∩ U).Nonempty

private lemma sCol {α : Type} {X : Finset α} {f : α → ℕ} (a : ℕ) (x : α) (hx : x ∈ X)
    (le : ∀ i ∈ X, f i ≤ a) (eq : (∑ i ∈ X, f i) = X.card * a) : f x = a := by
  by_contra z
  have h : (∑ i ∈ X, f i) < ∑ _ ∈ X, a :=
    sum_lt_sum le ⟨x,hx,lt_of_le_of_ne (le x hx) z⟩
  simp [eq] at h

private lemma Part7.separate (pt : Part7 W P) (a : U ∈ P) (b : V ∈ P) (ne : U ≠ V) :
    Disjoint U V :=
  disjoint_left.mpr fun _ h k => ne (pt.uniq a b h k)

private lemma Part7.join (pt : Part7 W P) (t : T ⊆ W) :
    (sFront T P).biUnion (fun U => T ∩ U) = T := by
  ext x
  constructor
  · intro h
    obtain ⟨U,_,u⟩ := mem_biUnion.mp h
    exact (mem_inter.mp u).1
  intro h
  obtain ⟨U,u,ux⟩ := pt.cover x (t h)
  have i := mem_inter.mpr ⟨h,ux⟩
  exact mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨u,⟨x,i⟩⟩,i⟩

private lemma Part7.pair (pt : Part7 W P) (T : Rw7) :
    Set.PairwiseDisjoint (↑(sFront T P)) (fun U => T ∩ U) := by
  intro U u V v ne
  exact Disjoint.mono inter_subset_right inter_subset_right
    (pt.separate (mem_filter.mp u).1 (mem_filter.mp v).1 ne)

private lemma Part7.size (pt : Part7 W P) (t : T ⊆ W) :
    (∑ U ∈ sFront T P, (T ∩ U).card) = T.card :=
  (card_biUnion (pt.pair T)).symm.trans (congrArg Finset.card (pt.join t))

private lemma Part7.count (pt : Part7 W P) (t : T ⊆ W) :
    (sFront T P).card ≤ T.card := by
  have b : (∑ _ ∈ sFront T P, 1) ≤ ∑ U ∈ sFront T P, (T ∩ U).card :=
    sum_le_sum (fun _ hu => card_pos.mpr (mem_filter.mp hu).2)
  simpa [pt.size t] using b

private lemma Part7.meet (pt : Part7 W P) (t : T ⊆ W) (tx : x ∈ T) :
    ∃ U ∈ sFront T P, x ∈ U := by
  obtain ⟨U,u,ux⟩ := pt.cover x (t tx)
  exact ⟨U,mem_filter.mpr ⟨u,⟨x,mem_inter.mpr ⟨tx,ux⟩⟩⟩,ux⟩

private lemma Part7.shrink (pt : Part7 W P) (_t : T ⊆ W)
    (a : U ∈ P) (b : V ∈ P) (cov : ∀ i ∈ T, i ∈ U ∨ i ∈ V) :
    (sFront T P).card ≤ 2 := by
  have l : sFront T P ⊆ {U,V} := by
    intro A ha
    obtain ⟨hA,i,hi⟩ := mem_filter.mp ha
    obtain ⟨ti,ai⟩ := mem_inter.mp hi
    rcases cov i ti with e|e
    · exact mem_insert.mpr (Or.inl (pt.uniq hA a ai e))
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr (pt.uniq hA b ai e)))
  exact (card_le_card l).trans card_le_two

namespace S7
variable (s : S7)

private lemma bound : s.T.card ≤ 6 := (card_le_card s.sub).trans s.hi

private lemma width (pt : Part7 s.W Q) (qb : Q ⊆ s.B)
    (t : T ⊆ s.W) (u : U ∈ s.B) (n : U ∉ Q) : (T ∩ U).card ≤ (sFront T Q).card := by
  have f (x : ℕ) (h : x ∈ T ∩ U) : ∃ V ∈ sFront T Q, x ∈ V :=
    pt.meet t (mem_inter.mp h).1
  choose! k hk using f
  apply card_le_card_of_injOn k
  · exact fun i hi => (hk i hi).1
  intro i hi j hj e
  by_contra ne
  have v := (mem_filter.mp (hk i hi).1).1
  exact n ((s.collision u (qb v) ne (mem_inter.mp hi).2 (hk i hi).2 (mem_inter.mp hj).2
    (by rw [e]; exact (hk j hj).2)).symm ▸ v)

private lemma gridSize (g : Grid7 s P Q R) (t : T ⊆ s.W) :
    T.card ≤ (sFront T P).card * (sFront T Q).card := by
  have e : (∑ U ∈ sFront T P, (T ∩ U).card) ≤ ∑ _ ∈ sFront T P, (sFront T Q).card := by
    apply sum_le_sum
    intro U h
    have u := (mem_filter.mp h).1
    exact s.width g.second g.swap.sb t (g.sb u) (disjoint_left.mp g.pq u)
  simpa [g.first.size t] using e

private lemma failed (pt : Part7 s.W P) (pb : P ⊆ s.B) (live : s.E ∉ P)
    (u : U ∈ P) (bad : (∑ i ∈ s.T ∩ U, s.d i) ≠ 0) :
    ∃ V ∈ P, V ≠ U ∧ (∀ i ∈ s.W, i ∈ U ∨ i ∈ V) := by
  have tu : U ∈ sFront s.T P := mem_filter.mpr
    ⟨u,nonempty_iff_ne_empty.mpr fun h => bad (by rw [h,sum_empty])⟩
  have z : (∑ A ∈ sFront s.T P, ∑ i ∈ s.T ∩ A, s.d i) = 0 := by
    rw [← sum_biUnion (pt.pair s.T),pt.join s.sub,s.tot]
  have alt : ∃ V ∈ sFront s.T P, V ≠ U ∧ (∑ i ∈ s.T ∩ V, s.d i) ≠ 0 := by
    by_contra! h
    rw [sum_eq_single_of_mem U tu h] at z
    contradiction
  obtain ⟨V,hv,ne,vb⟩ := alt
  have v := (mem_filter.mp hv).1
  have halfU := (s.read U (s.onB (pb u) (by rintro rfl; contradiction))).resolve_left bad
  have halfV := (s.read V (s.onB (pb v) (by rintro rfl; contradiction))).resolve_left vb
  refine ⟨V,v,ne,?_⟩
  intro i hi
  by_contra! h
  obtain ⟨j,hj⟩ := s.touch inter_subset_left inter_subset_left halfU halfV hi
    (fun e => h.1 (mem_inter.mp e).2) (fun e => h.2 (mem_inter.mp e).2)
  exact ne (pt.uniq v u (mem_inter.mp (mem_inter.mp hj).2).2 (mem_inter.mp (mem_inter.mp hj).1).2)

private lemma saved (g : Grid7 s P Q R) (p : 3 ≤ (sFront s.T P).card)
    (u : U ∈ P) : (∑ i ∈ s.T ∩ U, s.d i) = 0 := by
  by_contra h
  obtain ⟨V,v,_,cover⟩ := s.failed g.first g.sb g.pe u h
  have := g.first.shrink s.sub u v fun i h => cover i (s.sub h)
  omega

private lemma wide (g : Grid7 s P Q R) (p : 3 ≤ (sFront s.T P).card) :
    s.T.card = 6 ∧ ∀ U ∈ sFront s.T P, (s.T ∩ U).card = 2 := by
  have lo (U : Rw7) (h : U ∈ sFront s.T P) : 2 ≤ (s.T ∩ U).card := by
    obtain ⟨u,n⟩ := mem_filter.mp h
    have b := card_pos.mpr n
    by_contra! small
    obtain ⟨i,e⟩ := card_eq_one.mp (show (s.T ∩ U).card = 1 by omega)
    have z := s.saved g p u
    rw [e,sum_singleton] at z
    exact s.nz i (mem_inter.mp (show i ∈ s.T ∩ U by rw [e];simp)).1 z
  have size := g.first.size s.sub
  have le := sum_le_sum lo
  rw [sum_const,smul_eq_mul,size] at le
  have := s.bound
  refine ⟨by omega,?_⟩
  intro U hu
  by_contra ne
  have lt := sum_lt_sum lo ⟨U,hu,lt_of_le_of_ne (lo U hu) (Ne.symm ne)⟩
  rw [sum_const,smul_eq_mul,size] at lt
  omega
end S7

private lemma sTwoOfFour (f : sFour W H) (sub : T ⊆ W) (c : T.card = 4)
    (tx : x ∈ T) (ty : y ∈ T) (ne : x ≠ y) :
    sExposed T H x ∨ sExposed T H y := by
  by_contra fail
  have h := not_or.mp fail
  have l : T.filter (sExposed T H) ⊆ (T.erase x).erase y := by
    intro j hj
    obtain ⟨tj,e⟩ := mem_filter.mp hj
    exact mem_erase.mpr ⟨by rintro rfl; exact h.2 e,
      mem_erase.mpr ⟨by rintro rfl; exact h.1 e,tj⟩⟩
  have n := (f T sub c).trans (card_le_card l)
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,ty⟩),card_erase_of_mem tx,c] at n
  contradiction

private lemma sSameOne (h : T ∩ U = {x}) (ti : y ∈ T) (ui : y ∈ U) : y = x :=
  mem_singleton.mp (h ▸ (mem_inter.mpr ⟨ti,ui⟩ : y ∈ T ∩ U))

private lemma sTriple (tx : x ∈ T) (ty : y ∈ T) (tz : z ∈ T)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (ct : T.card = 3) :
    ({x,y,z} : Rw7) = T :=
  eq_of_subset_of_card_le (by simp [insert_subset_iff,tx,ty,tz]) (by simp [xy,xz,yz,ct])

namespace S7
variable (s : S7)

private lemma oneSep (wx : x ∈ s.W) (wy : y ∈ s.W) (wz : z ∈ s.W)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ U ∈ s.Hh, (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U) := by
  obtain ⟨U,a,V,b,n⟩ := one_lt_card.mp (s.test x wx y wy z wz xy xz yz)
  by_cases h : U = s.E
  · exact ⟨V,mem_erase.mpr ⟨by rw [← h];exact n.symm,(mem_filter.mp b).1⟩,(mem_filter.mp b).2⟩
  exact ⟨U,mem_erase.mpr ⟨h,(mem_filter.mp a).1⟩,(mem_filter.mp a).2⟩

private lemma wh3 (eq : s.W.card = 3) (tx : x ∈ s.T) : s.heavy x := by
  have wx := s.sub tx
  obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp (show 1 < (s.W.erase x).card by rw [card_erase_of_mem wx,eq];decide)
  obtain ⟨yx,wy⟩ := mem_erase.mp hy
  obtain ⟨zx,wz⟩ := mem_erase.mp hz
  obtain ⟨U,u,a,b⟩ := s.oneSep wx wy wz yx.symm zx.symm yz
  have e := sTriple wx wy wz yx.symm zx.symm yz eq
  apply s.lone tx
  refine ⟨U,u,?_⟩
  by_cases h : x ∈ U
  · left
    rw [← e]
    ext i
    simp only [mem_inter,mem_insert,mem_singleton]
    rcases eq_or_ne i x with rfl|n
    · simp [h]
    simp only [n,false_or,iff_false]
    have := a.mp h
    have := b.mp h
    rintro ⟨rfl|rfl,hi⟩ <;> contradiction
  right
  rw [← e]
  ext i
  simp only [mem_sdiff,mem_insert,mem_singleton]
  rcases eq_or_ne i x with rfl|n
  · simp [h]
  simp only [n,false_or,iff_false]
  have := not_not.mp (mt a.mpr h)
  have := not_not.mp (mt b.mpr h)
  rintro ⟨rfl|rfl,hi⟩ <;> contradiction

private lemma noH2 (t : s.T.card = 2) (tx : x ∈ s.T) : ¬ s.heavy x := by
  obtain ⟨y,ty,xy,e⟩ := sPair t x tx
  have wx := s.sub tx
  have wy := s.sub ty
  obtain ⟨z,wz,n⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Rw7).card < s.W.card from lt_of_le_of_lt card_le_two s.lo)
  simp only [mem_insert,mem_singleton,not_or] at n
  obtain ⟨U,u,a,b⟩ := s.oneSep wy wx wz xy.symm (Ne.symm n.2) (Ne.symm n.1)
  intro hh
  have more (A : Rw7) (aw : A ⊆ s.W) (ax : x ∈ A) (az : z ∈ A) (h : s.half A) : False := by
    have lt := sLess (singleton_subset_iff.mpr ax) z az (by simpa using n.1)
      (fun i hi => s.pos i (aw hi))
    rw [sum_singleton] at lt
    unfold heavy at hh
    unfold half at h
    linarith
  by_cases yU : y ∈ U
  · have y1 : s.T \ U = {x} := by
      rw [e]; ext j
      simp only [mem_sdiff,mem_insert,mem_singleton]
      constructor
      · rintro ⟨rfl|rfl,nj⟩
        · rfl
        contradiction
      rintro rfl
      exact ⟨Or.inl rfl,a.mp yU⟩
    exact more _ sdiff_subset (mem_sdiff.mpr ⟨wx,a.mp yU⟩) (mem_sdiff.mpr ⟨wz,b.mp yU⟩)
      (s.away u tx y1)
  have xu := not_not.mp (mt a.mpr yU)
  have zu := not_not.mp (mt b.mpr yU)
  have x1 : s.T ∩ U = {x} := by
    rw [e]; ext j
    simp only [mem_inter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨rfl|rfl,nj⟩
      · rfl
      contradiction
    rintro rfl
    exact ⟨Or.inl rfl,xu⟩
  exact more _ inter_subset_left (mem_inter.mpr ⟨wx,xu⟩) (mem_inter.mpr ⟨wz,zu⟩) (s.single u tx x1)

private lemma bigW : 5 ≤ s.W.card := by
  have lt := s.minT
  obtain ⟨i,ti,j,tj,n⟩ := one_lt_card.mp lt
  have lo := s.lo
  by_contra! h
  rcases (show s.W.card = 3 ∨ s.W.card = 4 by omega) with e|e
  · exact n (s.heavyEq (s.sub ti) (s.sub tj) (s.wh3 e ti) (s.wh3 e tj))
  have get {x y : ℕ} (tx : x ∈ s.T) (ty : y ∈ s.T) (ne : x ≠ y) :
      s.heavy x ∨ s.heavy y :=
    (sTwoOfFour s.four Subset.rfl e (s.sub tx) (s.sub ty) ne).imp (s.lone tx) (s.lone ty)
  by_cases t : s.T.card = 2
  · exact (get ti tj n).elim (s.noH2 t ti) (s.noH2 t tj)
  obtain ⟨a,b,c,ta,tb,tc,ab,ac,bc⟩ := two_lt_card_iff.mp (show 2 < s.T.card by omega)
  have f {x y : ℕ} (tx : x ∈ s.T) (ty : y ∈ s.T) (xy : x ≠ y)
      (hx : s.heavy x) (hy : s.heavy y) : False := xy (s.heavyEq (s.sub tx) (s.sub ty) hx hy)
  rcases get ta tb ab with h|h
  · exact (get tb tc bc).elim (f ta tb ab h) (f ta tc ac h)
  exact (get ta tc ac).elim (f tb ta ab.symm h) (f tb tc bc h)
end S7

private lemma sPairTest {a b i j : ℕ}
    (aw : a ∈ W) (bw : b ∈ W) (iw : i ∈ W) (jw : j ∈ W)
    (ab : a ≠ b) (ai : a ≠ i) (aj : a ≠ j) (bi : b ≠ i) (bj : b ≠ j) (ij : i ≠ j)
    (four : sFour W H) :
    ∃ U ∈ H, (a ∈ U ↔ b ∉ U) ∧ (i ∈ U ↔ j ∈ U) := by
  let Y : Rw7 := {a,b,i,j}
  have sub : Y ⊆ W := by simp [Y,insert_subset_iff,aw,bw,iw,jw]
  have n : Y.card = 4 := by simp [Y,ab,ai,aj,bi,bj,ij]
  have ta : a ∈ Y := by simp [Y]
  have tb : b ∈ Y := by simp [Y]
  have ti : i ∈ Y := by simp [Y]
  have tj : j ∈ Y := by simp [Y]
  have z {k l : ℕ} (tk : k ∈ Y) (tl : l ∈ Y) (kl : k ≠ l) (ki : k ≠ i) (kj : k ≠ j)
      (ex : sExposed Y H k) : ∃ U ∈ H, (k ∈ U ↔ l ∉ U) ∧ (i ∈ U ↔ j ∈ U) := by
    obtain ⟨U,u,e|e⟩ := ex
    · have ku : k ∈ U := (mem_inter.mp (show k ∈ Y ∩ U by rw [e];simp)).2
      exact ⟨U,u,iff_of_true ku (fun h => kl (sSameOne e tl h).symm),
        iff_of_false (fun h => ki (sSameOne e ti h).symm) (fun h => kj (sSameOne e tj h).symm)⟩
    have kn := (mem_sdiff.mp (show k ∈ Y \ U by rw [e];simp)).2
    have inc {m : ℕ} (tm : m ∈ Y) (km : k ≠ m) : m ∈ U := by
      by_contra h
      exact km (mem_singleton.mp (show m ∈ ({k} : Rw7) by rw [← e];exact mem_sdiff.mpr ⟨tm,h⟩)).symm
    exact ⟨U,u,iff_of_false kn (not_not.mpr (inc tl kl)),iff_of_true (inc ti ki) (inc tj kj)⟩
  rcases sTwoOfFour four sub n ta tb ab with e|e
  · exact z ta tb ab ai aj e
  obtain ⟨U,u,h,v⟩ := z tb ta ab.symm bi bj e
  exact ⟨U,u,by tauto,v⟩

namespace S7
variable (s : S7)

private lemma topRow (h : U ∈ s.B ∪ s.K) :
    ∃ V ∈ s.B, U ⊆ V ∧ (U = V ∨ U ∈ s.K) := by
  rcases mem_union.mp h with u|u
  · exact ⟨U,u,Subset.rfl,Or.inl rfl⟩
  obtain ⟨_,V,v,sub⟩ := s.parent U u
  exact ⟨V,v,sub,Or.inr u⟩

private lemma forceHalf (aw : A ⊆ s.W) (cw : C ⊆ A) (a : s.half A) (c : s.half C) : C = A := by
  apply Subset.antisymm cw
  intro i hi
  by_contra n
  have lt := sLess cw i hi n (fun j h => s.pos j (aw h))
  unfold half at a c
  linarith

private lemma failPlane (g : Grid7 s P Q R) (u : U ∈ P) (bad : (∑ i ∈ s.T ∩ U, s.d i) ≠ 0) :
    3 ≤ (sFront s.W Q).card := by
  obtain ⟨V,v,_,cov⟩ := s.failed g.first g.sb g.pe u bad
  have p := g.first.shrink (Subset.rfl : s.W ⊆ s.W) u v cov
  have b := s.gridSize g (Subset.rfl : s.W ⊆ s.W)
  have w := s.bigW
  by_contra! q
  have := Nat.mul_le_mul p (show (sFront s.W Q).card ≤ 2 by omega)
  omega

private lemma otherZero (g : Grid7 s P Q R) (u : U ∈ P)
    (bad : (∑ i ∈ s.T ∩ U, s.d i) ≠ 0) (v : V ∈ Q) : (∑ i ∈ s.T ∩ V, s.d i) = 0 := by
  by_contra h
  obtain ⟨A,a,_,cov⟩ := s.failed g.second g.swap.sb g.qe v h
  have p := g.second.shrink (Subset.rfl : s.W ⊆ s.W) v a cov
  have := s.failPlane g u bad
  omega

private lemma pick (g : Grid7 s P Q R) (t : s.T.card = 2) (tx : x ∈ s.T) (ty : y ∈ s.T)
    (xy : x ≠ y) (u : U ∈ P) (v : V ∈ P) (xu : x ∈ U) (yv : y ∈ V) (uv : U ≠ V)
    (cov : ∀ i ∈ s.W, i ∈ U ∨ i ∈ V) :
    ∃ j ∈ s.W, j ∈ V ∧ j ≠ y ∧ ∀ i ∈ s.W, i ∈ U → i ≠ x →
      ∀ A ∈ s.Hh, x ∈ A → y ∉ A → ¬ (i ∈ A ↔ j ∈ A) := by
  have pair : s.T = {x,y} := (eq_of_subset_of_card_le (show ({x,y} : Rw7) ⊆ s.T by
    simp [insert_subset_iff,tx,ty]) (by simp [xy,t])).symm
  have di := g.first.separate u v uv
  have iso {X : Rw7} (a : x ∈ X) (b : y ∉ X) : s.T ∩ X = {x} := by
    rw [pair]
    ext i
    simp only [mem_inter,mem_insert,mem_singleton]
    exact ⟨by rintro ⟨rfl|rfl,h⟩ <;> first | rfl | contradiction,
      by rintro rfl;exact ⟨Or.inl rfl,a⟩⟩
  have x1 := iso xu (disjoint_right.mp di yv)
  have bad : (∑ i ∈ s.T ∩ U, s.d i) ≠ 0 := by rw [x1,sum_singleton];exact s.nz x tx
  have mass := s.single (s.onB (g.sb u) (by rintro rfl;exact g.pe u)) tx x1
  have fill : ∃ j ∈ s.W, j ∈ V ∧ j ≠ y := by
    by_contra! h
    have e : s.W \ U = {y} := by
      ext i
      rw [mem_sdiff,mem_singleton]
      exact ⟨fun a => h i a.1 ((cov i a.1).resolve_left a.2),
        by rintro rfl;exact ⟨s.sub ty,disjoint_right.mp di yv⟩⟩
    have c := s.comp inter_subset_left mass
    rw [sFlip,e] at c
    exact s.noH2 t ty (by simpa [half,heavy] using c)
  obtain ⟨J,r,xr⟩ := g.third.cover x (s.sub tx)
  have sel : ∃ j ∈ s.W, j ∈ V ∧ j ≠ y ∧
      ∀ k ∈ s.W, k ∈ V → k ≠ y → k ∈ J → k = j := by
    by_cases ex : ∃ j ∈ s.W, j ∈ V ∧ j ≠ y ∧ j ∈ J
    · obtain ⟨j,wj,vj,nj,jr⟩ := ex
      refine ⟨j,wj,vj,nj,fun k _ vk _ kr => ?_⟩
      by_contra n
      exact disjoint_left.mp g.pr v ((s.collision (g.sb v) (g.rb r) n vk kr vj jr).symm ▸ r)
    obtain ⟨j,wj,vj,nj⟩ := fill
    exact ⟨j,wj,vj,nj,fun k wk vk nk kr => (ex ⟨k,wk,vk,nk,kr⟩).elim⟩
  obtain ⟨j,wj,vj,nj,chooseJ⟩ := sel
  refine ⟨j,wj,vj,nj,?_⟩
  intro i wi ui ni A a xa ya same
  have bal := s.single a tx (iso xa ya)
  obtain ⟨Y,hY,sub,_⟩ := s.topRow (mem_erase.mp a).2
  have xY := sub xa
  by_cases ey : Y = U
  · subst Y
    have e := s.forceHalf inter_subset_left (inter_subset_inter_left sub) mass bal
    have ia : i ∈ A := (mem_inter.mp (show i ∈ s.W ∩ A by rw [e]; exact mem_inter.mpr ⟨wi,ui⟩)).2
    exact disjoint_right.mp di vj (sub (same.mp ia))
  have one : ∃ k ∈ s.W, k ∈ A ∧ k ≠ x := by
    by_contra! h
    exact s.noH2 t tx (s.singleton a tx (by
      ext k
      rw [mem_inter,mem_singleton]
      exact ⟨fun w => h k w.1 w.2,by rintro rfl;exact ⟨s.sub tx,xa⟩⟩))
  obtain ⟨k,wk,ka,nk⟩ := one
  have vk : k ∈ V := (cov k wk).resolve_left (fun uk =>
    ey (s.collision hY (g.sb u) nk (sub ka) uk xY xu))
  have ia : i ∉ A := fun e => ey (s.collision hY (g.sb u) ni (sub e) ui xY xu)
  have ny : y ∉ Y := fun e => uv (g.first.uniq u v xu (by
    have eq := s.collision hY (g.sb v) (show k ≠ y by rintro rfl; contradiction) (sub ka) vk e yv
    rwa [← eq]))
  have belong := hY
  rw [g.all,mem_union,mem_union] at belong
  rcases belong with (p|q)|r'
  · exact ey (g.first.uniq p u xY xu)
  · have z := s.otherZero g u bad q
    rw [iso xY ny,sum_singleton] at z
    exact s.nz x tx z
  have eq := g.third.uniq r' r xY xr
  have kj := chooseJ k wk vk (by rintro rfl;contradiction) (eq ▸ sub ka)
  exact ia (same.mpr (kj ▸ ka))
end S7

namespace S7
variable (s : S7)

private lemma under (g : Grid7 s P Q R) (l : s.T.card < 6) :
    (sFront s.T P).card ≤ 2 := by
  by_contra! h
  have := (s.wide g h).1
  omega

private lemma capTwo (g : Grid7 s P Q R) (l : s.T.card < 6) (u : U ∈ s.B) :
    (s.T ∩ U).card ≤ 2 := by
  by_cases a : U ∈ Q
  · exact (s.width g.first g.sb s.sub u (disjoint_right.mp g.pq a)).trans (s.under g l)
  exact (s.width g.second g.swap.sb s.sub u a).trans (s.under g.swap l)

private lemma forbid2 (g : Grid7 s P Q R) (t : s.T.card = 2)
    (tx : x ∈ s.T) (ty : y ∈ s.T) (xy : x ≠ y) (u : U ∈ P) (v : V ∈ P)
    (xu : x ∈ U) (yv : y ∈ V) (uv : U ≠ V) : False := by
  have di := g.first.separate u v uv
  have e : s.T ∩ U = {x} := by
    have eq : s.T = {x,y} := (eq_of_subset_of_card_le (show ({x,y} : Rw7) ⊆ s.T by
      simp [insert_subset_iff,tx,ty]) (by simp [xy,t])).symm
    rw [eq]
    ext i
    simp only [mem_inter,mem_insert,mem_singleton]
    have := disjoint_right.mp di yv
    exact ⟨by rintro ⟨rfl|rfl,h⟩ <;> first | rfl | contradiction,by rintro rfl;exact ⟨Or.inl rfl,xu⟩⟩
  have bad : (∑ i ∈ s.T ∩ U, s.d i) ≠ 0 := by rw [e,sum_singleton];exact s.nz x tx
  obtain ⟨J,j,_,cov⟩ := s.failed g.first g.sb g.pe u bad
  have eq := g.first.uniq j v ((cov y (s.sub ty)).resolve_left (disjoint_right.mp di yv)) yv
  subst J
  obtain ⟨b,wb,bv,by',p⟩ := s.pick g t tx ty xy u v xu yv uv cov
  obtain ⟨a,wa,au,ax,q⟩ := s.pick g t ty tx xy.symm v u yv xu uv.symm fun i hi => (cov i hi).symm
  obtain ⟨I,hI,r,m⟩ := sPairTest (s.sub tx) (s.sub ty) wa wb xy ax.symm
    (by rintro rfl;exact disjoint_left.mp di xu bv) (by rintro rfl;exact disjoint_left.mp di au yv)
    by'.symm (by rintro rfl;exact disjoint_left.mp di au bv) s.four
  by_cases f : x ∈ I
  · exact p a wa au ax I hI f (r.mp f) m
  exact q b wb bv by' I hI (not_not.mp (mt r.mpr f)) f m.symm

private lemma no2 (g : Grid7 s P Q R) (t : s.T.card = 2) : False := by
  obtain ⟨x,tx,y,ty,xy⟩ := one_lt_card.mp s.minT
  have meet {P Q R : Fa7} (g : Grid7 s P Q R) : ∃ U ∈ P, x ∈ U ∧ y ∈ U := by
    obtain ⟨U,u,xu⟩ := g.first.cover x (s.sub tx)
    obtain ⟨V,v,yv⟩ := g.first.cover y (s.sub ty)
    have e : U = V := Classical.byContradiction fun n => s.forbid2 g t tx ty xy u v xu yv n
    exact ⟨U,u,xu,e.symm ▸ yv⟩
  obtain ⟨U,u,xu,yu⟩ := meet g
  obtain ⟨V,v,xv,yv⟩ := meet g.swap
  exact disjoint_left.mp g.pq u ((s.collision (g.sb u) (g.swap.sb v) xy xu xv yu yv).symm ▸ v)

private lemma no3 (g : Grid7 s P Q R) (t : s.T.card = 3) : False := by
  obtain ⟨x,tx⟩ := s.act
  have bad (U : Rw7) (u : U ∈ s.B) (xu : x ∈ U) : (∑ i ∈ s.T ∩ U, s.d i) ≠ 0 := by
    intro h
    have wx := mem_inter.mpr ⟨tx,xu⟩
    have lo := card_pos.mpr (show (s.T ∩ U).Nonempty from ⟨x,wx⟩)
    have hi := s.capTwo g (by omega) u
    by_cases one : (s.T ∩ U).card = 1
    · obtain ⟨i,e⟩ := card_eq_one.mp one
      rw [e,sum_singleton] at h
      exact s.nz i (mem_inter.mp (show i ∈ s.T ∩ U by rw [e]; simp)).1 h
    have sub : s.T ∩ U ⊆ s.T := inter_subset_left
    obtain ⟨i,e⟩ := card_eq_one.mp (show (s.T \ (s.T ∩ U)).card = 1 by rw [card_sdiff_of_subset sub];omega)
    have z := sum_sdiff sub (f := s.d)
    rw [e,sum_singleton,h,add_zero,s.tot] at z
    exact s.nz i (mem_sdiff.mp (show i ∈ s.T \ (s.T ∩ U) by rw [e];simp)).1 z
  obtain ⟨U,u,xu⟩ := g.first.cover x (s.sub tx)
  obtain ⟨V,v,xv⟩ := g.second.cover x (s.sub tx)
  exact bad V (g.swap.sb v) xv (s.otherZero g u (bad U (g.sb u) xu) v)
end S7

private lemma sThreeP {α : Type} {I : Finset α} {a b c : α}
    (hi : I.card ≤ 2) (u : a ∈ I) (v : b ∈ I) (w : c ∈ I) : a = b ∨ a = c ∨ b = c := by
  by_contra! h
  have := two_lt_card_iff.mpr ⟨a,b,c,u,v,w,h.1,h.2.1,h.2.2⟩
  omega

private lemma sKeep (pt : Part7 W P) (_xw : x ∈ W) (h : ∃ U ∈ sFront T P, x ∈ U) :
    sFront (insert x T) P ⊆ sFront T P := by
  obtain ⟨U,u,xu⟩ := h
  intro V hv
  obtain ⟨v,i,hi⟩ := mem_filter.mp hv
  obtain ⟨ti,vi⟩ := mem_inter.mp hi
  rcases mem_insert.mp ti with rfl|t
  · exact pt.uniq (mem_filter.mp u).1 v xu vi ▸ u
  exact mem_filter.mpr ⟨v,⟨i,mem_inter.mpr ⟨t,vi⟩⟩⟩

namespace S7
variable (s : S7)

private lemma offGrid (g : Grid7 s P Q R) (t : s.T.card = 4)
    (wx : x ∈ s.W) (nx : x ∉ s.T)
    (p : ∃ U ∈ sFront s.T P, x ∈ U) (q : ∃ U ∈ sFront s.T Q, x ∈ U) : False := by
  have a := (card_le_card (sKeep g.first wx p)).trans (s.under g (by omega))
  have b := (card_le_card (sKeep g.second wx q)).trans (s.under g.swap (by omega))
  have c := (s.gridSize g (insert_subset wx s.sub)).trans (Nat.mul_le_mul a b)
  rw [card_insert_of_notMem nx] at c
  omega

private lemma fourMeet (tx : x ∈ s.T) (ty : y ∈ s.T) (tz : z ∈ s.T)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (u : U ∈ s.Hh) (v : V ∈ s.Hh)
    (a : s.T ∩ U = {x}) (b : s.T ∩ V = {y}) :
    ∃ i ∈ s.W \ s.T, i ∈ U ∧ i ∈ V := by
  obtain ⟨i,hi⟩ := s.touch inter_subset_left inter_subset_left (s.single u tx a) (s.single v ty b)
    (s.sub tz) (fun h => xz (sSameOne a tz (mem_inter.mp h).2).symm)
    (fun h => yz (sSameOne b tz (mem_inter.mp h).2).symm)
  simp only [mem_inter] at hi
  obtain ⟨⟨wi,ui⟩,_,vi⟩ := hi
  exact ⟨i,mem_sdiff.mpr ⟨wi,fun ti => xy ((sSameOne a ti ui).symm.trans (sSameOne b ti vi))⟩,ui,vi⟩

private lemma linked (u : U ∈ s.Hh) : ∃ A ∈ s.B, U ⊆ A ∧ (U = A ∨ U ∈ s.K) :=
  s.topRow (mem_erase.mp u).2

private lemma fourDist {i : ℕ} (xy : x ≠ y) (a : s.T ∩ U = {x}) (b : s.T ∩ V = {y})
    (ui : i ∈ U) (vi : i ∈ V) (ha : A ∈ s.B) (su : U ⊆ A) (sv : V ⊆ C)
    (ku : U = A ∨ U ∈ s.K) (kv : V = C ∨ V ∈ s.K) : A ≠ C := by
  have e1 := mem_inter.mp (show x ∈ s.T ∩ U by rw [a];simp)
  have e2 := mem_inter.mp (show y ∈ s.T ∩ V by rw [b];simp)
  rintro rfl
  rcases ku with rfl|ku
  · exact xy (sSameOne a e2.1 (sv e2.2)).symm
  rcases kv with rfl|kv
  · exact xy (sSameOne b e1.1 (su e1.2))
  have eq := s.mat A ha U ku su V kv sv i ui vi
  exact xy (sSameOne b e1.1 (eq ▸ e1.2))

private lemma through3 {Z : Rw7} (g : Grid7 s P Q R) (t : s.T.card = 4)
    (wx : x ∈ s.W) (nx : x ∉ s.T)
    (u : U ∈ sFront s.T s.B) (v : V ∈ sFront s.T s.B) (w : Z ∈ sFront s.T s.B)
    (uv : U ≠ V) (uz : U ≠ Z) (vz : V ≠ Z) (ux : x ∈ U) (vx : x ∈ V) (zx : x ∈ Z) : False := by
  have cover (Y : Fa7) (_pt : Part7 s.W Y) (a : U ∈ Y ∨ V ∈ Y ∨ Z ∈ Y) :
      ∃ A ∈ sFront s.T Y, x ∈ A := by
    rcases a with h|h|h
    · exact ⟨_,mem_filter.mpr ⟨h,(mem_filter.mp u).2⟩,ux⟩
    · exact ⟨_,mem_filter.mpr ⟨h,(mem_filter.mp v).2⟩,vx⟩
    exact ⟨_,mem_filter.mpr ⟨h,(mem_filter.mp w).2⟩,zx⟩
  have one (Y L : Fa7) (py : Part7 s.W Y) (pl : Part7 s.W L)
      (a : U ∈ Y ∨ U ∈ L) (b : V ∈ Y ∨ V ∈ L) (c : Z ∈ Y ∨ Z ∈ L) : False := by
    rcases a with p|p
    · have q := b.resolve_left fun h => uv (py.uniq p h ux vx)
      exact c.elim (fun h => uz (py.uniq p h ux zx)) (fun h => vz (pl.uniq q h vx zx))
    have q := b.resolve_right fun h => uv (pl.uniq p h ux vx)
    exact c.elim (fun h => vz (py.uniq q h vx zx)) (fun h => uz (pl.uniq p h ux zx))
  have hu := (mem_filter.mp u).1
  have hv := (mem_filter.mp v).1
  have hw := (mem_filter.mp w).1
  simp only [g.all,mem_union] at hu hv hw
  apply s.offGrid g t wx nx
  · apply cover P g.first
    by_contra! h
    exact one Q R g.second g.third (by tauto) (by tauto) (by tauto)
  apply cover Q g.second
  by_contra! h
  exact one P R g.first g.third (by tauto) (by tauto) (by tauto)

private lemma no4 (g : Grid7 s P Q R) (t : s.T.card = 4) : False := by
  have sing (i : ℕ) (hi : i ∈ s.T.filter (sExposed s.T s.Hh)) :
      i ∈ s.T ∧ ∃ A ∈ s.Hh, s.T ∩ A = {i} := by
    obtain ⟨ti,U,u,e|e⟩ := mem_filter.mp hi
    · exact ⟨ti,U,u,e⟩
    obtain ⟨V,v,sub,_⟩ := s.linked u
    have cap := (card_le_card (show s.T ∩ U ⊆ s.T ∩ V from inter_subset_inter_left sub)).trans (s.capTwo g (by omega) v)
    have c := card_sdiff_add_card_eq_card (show s.T ∩ U ⊆ s.T from inter_subset_left)
    rw [sFlip,e,card_singleton] at c
    omega
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp (s.four s.T s.sub t)
  obtain ⟨tx,X,u,a⟩ := sing x hx
  obtain ⟨ty,Y,v,b⟩ := sing y hy
  obtain ⟨tz,Z,w,c⟩ := sing z hz
  obtain ⟨p,hp,px,py⟩ := s.fourMeet tx ty tz xy xz yz u v a b
  obtain ⟨q,hq,qx,qz⟩ := s.fourMeet tx tz ty xz xy yz.symm u w a c
  obtain ⟨r,hr,ry,rz⟩ := s.fourMeet ty tz tx yz xy.symm xz.symm v w b c
  have card := card_sdiff_add_card_eq_card s.sub
  have up := s.hi
  have same : ∃ i ∈ s.W \ s.T, i ∈ X ∧ i ∈ Y ∧ i ∈ Z := by
    rcases sThreeP (show (s.W \ s.T).card ≤ 2 by omega) hp hq hr with e|e|e
    · exact ⟨p,hp,px,py,e.symm ▸ qz⟩
    · exact ⟨p,hp,px,py,e.symm ▸ rz⟩
    exact ⟨q,hq,qx,e.symm ▸ ry,qz⟩
  obtain ⟨i,hi,ix,iy,iz⟩ := same
  obtain ⟨F,f,xf,kx⟩ := s.linked u
  obtain ⟨G,j,yg,ky⟩ := s.linked v
  obtain ⟨I,o,zi,kz⟩ := s.linked w
  have lift {U V : Rw7} {x : ℕ} (eq : s.T ∩ U = {x}) (vv : V ∈ s.B) (l : U ⊆ V) :
      V ∈ sFront s.T s.B :=
    mem_filter.mpr ⟨vv,Finset.Nonempty.mono (inter_subset_inter_left l) (by rw [eq];simp)⟩
  exact s.through3 g t (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2 (lift a f xf) (lift b j yg) (lift c o zi)
    (s.fourDist xy a b ix iy f xf yg kx ky) (s.fourDist xz a c ix iz f xf zi kx kz)
    (s.fourDist yz b c iy iz j yg zi ky kz) (xf ix) (yg iy) (zi iz)
end S7

private lemma sThreePick {A : Rw7} (c : A.card = 3) (x : ℕ) (hx : x ∈ A) :
    ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ A = {x,y,z} := by
  obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp (show 1 < (A.erase x).card by rw [card_erase_of_mem hx,c];decide)
  obtain ⟨yx,uy⟩ := mem_erase.mp hy
  obtain ⟨zx,uz⟩ := mem_erase.mp hz
  exact ⟨y,uy,z,uz,yx.symm,zx.symm,yz,(sTriple hx uy uz yx.symm zx.symm yz c).symm⟩

private lemma Part7.deg (pt : Part7 W P) (x : ℕ) : (P.filter fun A => x ∈ A).card ≤ 1 := by
  apply card_le_one.mpr
  intro U u V v
  exact pt.uniq (mem_filter.mp u).1 (mem_filter.mp v).1 (mem_filter.mp u).2 (mem_filter.mp v).2

private def sNoLink (B : Fa7) (x y : ℕ) := ∀ U ∈ B, x ∈ U → y ∉ U
private lemma sNoLink.symm (e : sNoLink B x y) : sNoLink B y x :=
  fun U u yU xU => e U u xU yU

private structure Sides7 (W A C : Rw7) : Prop where
  ca : A.card = 3
  cc : C.card = 3
  di : Disjoint A C
  un : W = A ∪ C

private lemma Sides7.swap (h : Sides7 W A C) : Sides7 W C A :=
  ⟨h.cc,h.ca,h.di.symm,by rw [h.un,union_comm]⟩
private lemma Sides7.sub (h : Sides7 W A C) : A ⊆ W := by rw [h.un];exact subset_union_left
private lemma Sides7.cross (h : Sides7 W A C) (ax : x ∈ A) (cy : y ∈ C) : x ≠ y := by
  rintro rfl
  exact disjoint_left.mp h.di ax cy
private lemma Sides7.mem (h : Sides7 W A C) (wx : x ∈ W) : x ∈ A ∨ x ∈ C := by
  rw [h.un] at wx; exact mem_union.mp wx

private structure Triple7 (s : S7) (A C : Rw7) : Prop extends Sides7 s.W A C where
  a : ∃ X ∈ s.B, s.W ∩ X = A
  c : ∃ Y ∈ s.B, s.W ∩ Y = C

private lemma Triple7.swap {s : S7} (h : Triple7 s A C) : Triple7 s C A :=
  ⟨h.toSides7.swap,h.c,h.a⟩
private lemma Triple7.sub {s : S7} (h : Triple7 s A C) : A ⊆ s.W := h.toSides7.sub
private lemma Triple7.cross {s : S7} (h : Triple7 s A C) (ax : x ∈ A) (cy : y ∈ C) :
    x ≠ y := h.toSides7.cross ax cy

namespace S7
variable (s : S7)
private lemma six (g : Grid7 s P Q R) : s.T.card = 6 := by
  by_contra h
  have lo := s.minT
  have hi := s.bound
  have e := s.gridSize g s.sub
  have := e.trans (Nat.mul_le_mul (s.under g (by omega)) (s.under g.swap (by omega)))
  rcases (show s.T.card = 2 ∨ s.T.card = 3 ∨ s.T.card = 4 by omega) with t|t|t
  · exact s.no2 g t
  · exact s.no3 g t
  exact s.no4 g t

private lemma same (g : Grid7 s P Q R) : s.T = s.W :=
  eq_of_subset_of_card_le s.sub (by rw [s.six g]; exact s.hi)

private lemma star (g : Grid7 s P Q R) (x : ℕ) : (s.B.filter fun A => x ∈ A).card ≤ 3 := by
  rw [g.all,filter_union,filter_union]
  apply (card_union_le _ _).trans
  exact Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (g.first.deg x) (g.second.deg x)))
    (g.third.deg x)

private lemma missing (g : Grid7 s P Q R) (h : Triple7 s A C) (ax : x ∈ A) :
    ∃ y ∈ C, sNoLink s.B x y := by
  obtain ⟨X,a,eq⟩ := h.a
  obtain ⟨Y,c,ec⟩ := h.c
  have ux : x ∈ X := (mem_inter.mp (show x ∈ s.W ∩ X by rw [eq]; exact ax)).2
  have wx := h.sub ax
  have nx : x ∉ Y := fun e => disjoint_left.mp h.di ax
    (by rw [← ec];exact mem_inter.mpr ⟨wx,e⟩)
  by_contra! miss
  have pick (y : ℕ) (cy : y ∈ C) : ∃ U ∈ s.B, x ∈ U ∧ y ∈ U := by
    by_contra! no
    exact miss y cy no
  choose! f hf using pick
  let I := (s.B.filter fun U => x ∈ U)
  have b : C.card ≤ (I.erase X).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      obtain ⟨u,xu,iu⟩ := hf i hi
      have n : f i ≠ X := by
        rintro e
        exact disjoint_right.mp h.di hi (by rw [← eq];exact mem_inter.mpr ⟨h.swap.sub hi,e ▸ iu⟩)
      exact mem_erase.mpr ⟨n,mem_filter.mpr ⟨u,xu⟩⟩
    intro i hi j hj e
    by_contra ne
    have yi : i ∈ Y := (mem_inter.mp (show i ∈ s.W ∩ Y by rw [ec];exact hi)).2
    have yj : j ∈ Y := (mem_inter.mp (show j ∈ s.W ∩ Y by rw [ec];exact hj)).2
    obtain ⟨u,xu,iu⟩ := hf i hi
    have eq' := s.collision u c ne iu yi (by rw [e];exact (hf j hj).2.2) yj
    exact nx (eq' ▸ xu)
  have e : X ∈ I := mem_filter.mpr ⟨a,ux⟩
  have di : I.card ≤ 3 := s.star g x
  rw [card_erase_of_mem e,h.cc] at b
  omega

private lemma loneIn (h : Triple7 s A C) :
    ∃ x ∈ A, ∀ y ∈ A, x ≠ y → sNoLink s.K x y := by
  obtain ⟨X,a,e⟩ := h.a
  have sub : A ⊆ X := by rw [← e];exact inter_subset_right
  have par {U : Rw7} (u : U ∈ s.K) {x y : ℕ} (ax : x ∈ A) (ay : y ∈ A)
      (ne : x ≠ y) (xu : x ∈ U) (yu : y ∈ U) : U ⊆ X := by
    obtain ⟨_,V,v,l⟩ := s.parent U u
    exact (s.collision v a ne (l xu) (sub ax) (l yu) (sub ay)) ▸ l
  by_contra! bad
  have has (x : ℕ) (ax : x ∈ A) : ∃ U ∈ s.K, U ⊆ X ∧ U ⊆ A ∧ x ∈ U := by
    obtain ⟨y,ay,ne,no⟩ := bad x ax
    unfold sNoLink at no
    push Not at no
    obtain ⟨U,u,xu,yu⟩ := no
    have eq : ({x,y} : Rw7) = U := eq_of_subset_of_card_le
      (by simp [insert_subset_iff,xu,yu]) (by simp [(s.parent U u).1,ne])
    exact ⟨U,u,par u ax ay ne xu yu,by rw [← eq]; simp [insert_subset_iff,ax,ay],xu⟩
  obtain ⟨i,ai⟩ := card_pos.mp (show 0 < A.card by rw [h.ca]; decide)
  obtain ⟨U,u,us,ua,iu⟩ := has i ai
  have cu := (s.parent U u).1
  have ca := h.ca
  obtain ⟨j,aj,nj⟩ := exists_mem_notMem_of_card_lt_card (show U.card < A.card by omega)
  obtain ⟨V,v,vs,va,jv⟩ := has j aj
  have cv := (s.parent V v).1
  have dis : Disjoint U V := disjoint_left.mpr fun k ku kv =>
    nj ((s.mat X a U u us V v vs k ku kv).symm ▸ jv)
  have := card_le_card (union_subset ua va)
  rw [card_union_of_disjoint dis] at this
  omega
end S7

private lemma sExcept (c : A.card = 3) (x : ℕ) : ∃ y ∈ A, y ≠ x := by
  obtain ⟨y,hy,ne⟩ := exists_mem_notMem_of_card_lt_card (show ({x} : Rw7).card < A.card by simp [c])
  exact ⟨y,hy,by simpa using ne⟩

namespace S7
variable (s : S7)

private lemma rect (g : Grid7 s P Q R) (h : Triple7 s A C) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ C, ∃ d ∈ C, a ≠ b ∧ c ≠ d ∧
      sNoLink s.K a b ∧ sNoLink s.K c d ∧ sNoLink s.B a c ∧ sNoLink s.B b d := by
  obtain ⟨a,aa,sa⟩ := s.loneIn h
  obtain ⟨c,cc,sc⟩ := s.loneIn h.swap
  by_cases e : sNoLink s.B a c ∧ ∃ b ∈ A, ∃ d ∈ C, b ≠ a ∧ d ≠ c ∧ sNoLink s.B b d
  · obtain ⟨ac,b,ab,d,cd,ba,dc,bd⟩ := e
    exact ⟨a,aa,b,ab,c,cc,d,cd,ba.symm,dc.symm,sa b ab ba.symm,sc d cd dc.symm,ac,bd⟩
  have u : ∃ d ∈ C, d ≠ c ∧ sNoLink s.B a d := by
    by_contra! bad
    obtain ⟨d,cd,ad⟩ := s.missing g h aa
    have eq : d = c := Classical.byContradiction fun no => bad d cd no ad
    obtain ⟨j,cj,nj⟩ := sExcept h.cc c
    obtain ⟨k,ak,jk⟩ := s.missing g h.swap cj
    have ka : k = a := Classical.byContradiction fun n => e ⟨eq ▸ ad,k,ak,j,cj,n,nj,jk.symm⟩
    exact bad j cj nj (ka ▸ jk.symm)
  obtain ⟨d,cd,dc,ad⟩ := u
  have v : ∃ b ∈ A, b ≠ a ∧ sNoLink s.B c b := by
    by_contra! bad
    obtain ⟨i,ai,ci⟩ := s.missing g h.swap cc
    have ia : i = a := Classical.byContradiction fun n => bad i ai n ci
    obtain ⟨j,aj,nj⟩ := sExcept h.ca a
    obtain ⟨k,ck,jk⟩ := s.missing g h aj
    have kc : k = c := Classical.byContradiction fun n => e ⟨ia ▸ ci.symm,j,aj,k,ck,nj,n,jk⟩
    exact bad j aj nj (kc ▸ jk.symm)
  obtain ⟨b,ab,ba,cb⟩ := v
  exact ⟨a,aa,b,ab,d,cd,c,cc,ba.symm,dc,sa b ab ba.symm,(sc d cd dc.symm).symm,ad,cb.symm⟩

private lemma rowCap (h : Triple7 s A C) (u : U ∈ s.B ∪ s.K)
    (wt : T ⊆ s.W) (ab : y ∈ A) (cc : z ∈ C) (ny : y ∉ T) (nz : z ∉ T) :
    (T ∩ U).card ≤ 2 := by
  rcases mem_union.mp u with b|k
  · have side {A C : Rw7} (h : Triple7 s A C) {y : ℕ} (ay : y ∈ A) (ny : y ∉ T) :
        (T ∩ U).card ≤ 2 ∨ (A ∩ U).card ≤ 1 := by
      obtain ⟨X,x,e⟩ := h.a
      by_cases n : X = U
      · subst X
        have sub : T ∩ U ⊆ A.erase y := by
          intro i hi
          obtain ⟨it,iu⟩ := mem_inter.mp hi
          exact mem_erase.mpr ⟨by rintro rfl; contradiction,by rw [← e];exact mem_inter.mpr ⟨wt it,iu⟩⟩
        exact Or.inl ((card_le_card sub).trans (by rw [card_erase_of_mem ay,h.ca]))
      have ax : A ⊆ X := by rw [← e];exact inter_subset_right
      exact Or.inr ((card_le_card (inter_subset_inter_right ax)).trans (s.lin X x U b n))
    rcases side h ab ny with t|a
    · exact t
    rcases side h.swap cc nz with t|c
    · exact t
    have cover : T ∩ U ⊆ A ∩ U ∪ C ∩ U := by
      intro i hi
      obtain ⟨it,iu⟩ := mem_inter.mp hi
      rcases h.toSides7.mem (wt it) with ai|ci
      · exact mem_union_left _ (mem_inter.mpr ⟨ai,iu⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨ci,iu⟩)
    exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add a c))
  exact (card_le_card inter_subset_right).trans (by rw [(s.parent U k).1])

private lemma rectHeavy (g : Grid7 s P Q R) (h : Triple7 s A C)
    (aa : x ∈ A) (ab : y ∈ A) (cc : z ∈ C) (ne : x ≠ y)
    (miss : sNoLink s.B x z) (nk : sNoLink s.K x y)
    (shape : ∀ j, j ∈ T ↔ j ∈ s.W ∧ j ≠ y ∧ j ≠ z) (ct : T.card = 4)
    (ex : sExposed T s.Hh x) : s.heavy x := by
  obtain ⟨U,u,e|e⟩ := ex
  · have tx := mem_inter.mp (show x ∈ T ∩ U by rw [e];simp)
    have vert := (mem_erase.mp u).2
    obtain ⟨V,v,sub,_⟩ := s.topRow vert
    have nu := miss V v (sub tx.2)
    have yy : y ∉ U := by
      intro yu
      rcases mem_union.mp vert with b|k
      · obtain ⟨X,a,eq⟩ := h.a
        have l : A ⊆ X := by rw [← eq];exact inter_subset_right
        have eq' := s.collision a b ne (l aa) tx.2 (l ab) yu
        obtain ⟨i,ai,j,aj,xi,xj,ij,_⟩ := sThreePick h.ca x aa
        obtain ⟨k,ak,xk,ky⟩ : ∃ k ∈ A, x ≠ k ∧ k ≠ y := by
          by_cases r : i = y
          · exact ⟨j,aj,xj,by rw [← r];exact ij.symm⟩
          exact ⟨i,ai,xi,r⟩
        exact xk (sSameOne e ((shape k).mpr ⟨h.sub ak,ky,h.cross ak cc⟩) (eq' ▸ l ak)).symm
      exact nk U k tx.2 yu
    apply s.singleton u (by rw [s.same g];exact h.sub aa)
    ext i
    rw [mem_inter,mem_singleton]
    constructor
    · rintro ⟨wi,ui⟩
      exact sSameOne e ((shape i).mpr ⟨wi,by rintro rfl; contradiction,
        by rintro rfl;exact nu (sub ui)⟩) ui
    rintro rfl
    exact ⟨h.sub aa,tx.2⟩
  have b := s.rowCap h (mem_erase.mp u).2 (fun i hi => ((shape i).mp hi).1) ab cc
    (fun f => ((shape y).mp f).2.1 rfl) (fun f => ((shape z).mp f).2.2 rfl)
  have a := card_sdiff_add_card_eq_card (show T ∩ U ⊆ T from inter_subset_left)
  rw [sFlip,e,card_singleton] at a
  omega

private lemma rectChoice {a b c d : ℕ} (g : Grid7 s P Q R) (h : Triple7 s A C)
    (aa : a ∈ A) (ab : b ∈ A) (cc : c ∈ C) (cd : d ∈ C) (an : a ≠ b) (cn : c ≠ d)
    (ka : sNoLink s.K a b) (kc : sNoLink s.K c d) (ac : sNoLink s.B a c)
    (bd : sNoLink s.B b d) : s.heavy a ∨ s.heavy d := by
  let T := (s.W.erase b).erase c
  have e (i : ℕ) : i ∈ T ↔ i ∈ s.W ∧ i ≠ b ∧ i ≠ c := by
    simp only [T,mem_erase];tauto
  have n : T.card = 4 := by
    have t := s.six g
    rw [s.same g] at t
    unfold T
    rw [card_erase_of_mem (mem_erase.mpr ⟨(h.cross ab cc).symm,h.swap.sub cc⟩),card_erase_of_mem (h.sub ab),t]
  have ta := (e a).mpr ⟨h.sub aa,an,h.cross aa cc⟩
  have td := (e d).mpr ⟨h.swap.sub cd,(h.cross ab cd).symm,cn.symm⟩
  rcases sTwoOfFour s.four (fun i hi => ((e i).mp hi).1) n ta td (h.cross aa cd) with v|v
  · exact Or.inl (s.rectHeavy g h aa ab cc an ac ka e n v)
  exact Or.inr (s.rectHeavy g h.swap cd cc ab cn.symm bd.symm kc.symm
    (T := T) (fun i => by rw [e]; tauto) n v)

private lemma noTriple (g : Grid7 s P Q R) (h : Triple7 s A C) : False := by
  obtain ⟨a,aa,b,ab,c,cc,d,cd,an,cn,ka,kc,ac,bd⟩ := s.rect g h
  have p := s.rectChoice g h aa ab cc cd an cn ka kc ac bd
  have q := s.rectChoice g h ab aa cd cc an.symm cn.symm ka.symm kc.symm bd ac
  rcases p with l|l <;> rcases q with r|r
  · exact an (s.heavyEq (h.sub aa) (h.sub ab) l r)
  · exact h.cross aa cc (s.heavyEq (h.sub aa) (h.swap.sub cc) l r)
  · exact h.swap.cross cd ab (s.heavyEq (h.swap.sub cd) (h.sub ab) l r)
  exact cn (s.heavyEq (h.swap.sub cc) (h.swap.sub cd) r l)
end S7

namespace S7
variable (s : S7)

private lemma size6 (g : Grid7 s P Q R) : s.W.card = 6 := by rw [← s.same g];exact s.six g
private lemma ranks (g : Grid7 s P Q R) : (sFront s.W P).card ≤ 3 := by
  by_contra! b
  have t : 3 ≤ (sFront s.T P).card := by rw [s.same g];omega
  have eq := (s.wide g t).2
  have e := g.first.size s.sub
  rw [sum_congr rfl eq, sum_const, smul_eq_mul,s.six g,s.same g] at e
  omega

private lemma cap3 (g : Grid7 s P Q R) (u : U ∈ s.B) : (s.W ∩ U).card ≤ 3 := by
  by_cases e : U ∈ P
  · exact (s.width g.second g.swap.sb Subset.rfl u (disjoint_left.mp g.pq e)).trans (s.ranks g.swap)
  exact (s.width g.first g.sb Subset.rfl u e).trans (s.ranks g)

private lemma outside (g : Grid7 s P Q R) (u : U ∈ s.B) (v : V ∈ s.B) (dis : Disjoint U V) :
    ∃ i ∈ s.W, i ∉ U ∧ i ∉ V := by
  by_contra! none
  have a := s.cap3 g u
  have c := s.cap3 g v
  have di : Disjoint (s.W ∩ U) (s.W ∩ V) := Disjoint.mono inter_subset_right inter_subset_right dis
  have un : s.W = (s.W ∩ U) ∪ (s.W ∩ V) := by
    apply Subset.antisymm _ (union_subset inter_subset_left inter_subset_left)
    intro i hi
    by_cases e : i ∈ U
    · exact mem_union_left _ (mem_inter.mpr ⟨hi,e⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hi,none i hi e⟩)
  have eq := congrArg Finset.card un
  rw [s.size6 g,card_union_of_disjoint di] at eq
  exact s.noTriple g (A := s.W ∩ U) (C := s.W ∩ V)
    ⟨⟨by omega,by omega,di,un⟩,⟨U,u,rfl⟩,⟨V,v,rfl⟩⟩

private lemma fullFront (g : Grid7 s P Q R) : (sFront s.W P).card = 3 := by
  have m := s.ranks g
  have e := (s.gridSize g (Subset.rfl : s.W ⊆ s.W)).trans (Nat.mul_le_mul_left _ (s.ranks g.swap))
  rw [s.size6 g] at e
  by_contra! h
  have n : (sFront s.W P).card = 2 := by omega
  obtain ⟨U,u,V,v,d⟩ := one_lt_card.mp (show 1 < (sFront s.W P).card by omega)
  have up := (mem_filter.mp u).1
  have vp := (mem_filter.mp v).1
  obtain ⟨i,wi,nu,nv⟩ := s.outside g (g.sb up) (g.sb vp) (g.first.separate up vp d)
  obtain ⟨J,j,ji⟩ := g.first.meet Subset.rfl wi
  rcases sThreeP (Nat.le_of_eq n) u v j with z|z|z
  · exact d z
  · exact nu (z.symm ▸ ji)
  exact nv (z.symm ▸ ji)

private lemma pairRow (g : Grid7 s P Q R) (u : U ∈ P) (wx : x ∈ s.W) (xu : x ∈ U) :
    ∃ y ∈ s.W, y ∈ U ∧ x ≠ y ∧ s.W ∩ U = {x,y} ∧ s.d x + s.d y = 0 := by
  have live : U ∈ sFront s.W P := mem_filter.mpr ⟨u,⟨x,mem_inter.mpr ⟨wx,xu⟩⟩⟩
  have r : 3 ≤ (sFront s.T P).card := by rw [s.same g,s.fullFront g]
  have m := (s.wide g r).2
  have z := s.saved g r u
  rw [s.same g] at m z
  obtain ⟨y,hy,ne,e⟩ := sPair (m U live) x (mem_inter.mpr ⟨wx,xu⟩)
  rw [e,sum_insert (by simpa using ne : x ∉ ({y} : Rw7)),sum_singleton] at z
  exact ⟨y,(mem_inter.mp hy).1,(mem_inter.mp hy).2,ne,e,z⟩

private lemma plus (g : Grid7 s P Q R) :
    (s.W.filter fun i => 0 < s.d i).card = 3 := by
  have z : (∑ U ∈ sFront s.W P, ((s.W ∩ U).filter (fun i => 0 < s.d i)).card) =
      ∑ _ ∈ sFront s.W P, 1 := by
    apply sum_congr rfl
    intro U u
    obtain ⟨up,x,hx⟩ := mem_filter.mp u
    obtain ⟨wx,xu⟩ := mem_inter.mp hx
    obtain ⟨y,_,_,ne,e,l⟩ := s.pairRow g up wx xu
    have xn := s.nz x (by rw [s.same g];exact wx)
    rw [e]
    rcases lt_or_gt_of_ne xn with h|h
    · have p : 0 < s.d y := by linarith
      simp [filter_insert,filter_singleton,not_lt.mpr h.le,p]
    have p : ¬ 0 < s.d y := by linarith
    simp [filter_insert,filter_singleton,h,p]
  have eq : (s.W.filter fun i => 0 < s.d i) =
      (sFront s.W P).biUnion (fun U => (s.W ∩ U).filter fun i => 0 < s.d i) := by
    ext i
    constructor
    · intro hi
      obtain ⟨wi,p⟩ := mem_filter.mp hi
      obtain ⟨U,u,xu⟩ := g.first.meet Subset.rfl wi
      exact mem_biUnion.mpr ⟨U,u,mem_filter.mpr ⟨mem_inter.mpr ⟨wi,xu⟩,p⟩⟩
    intro hi
    obtain ⟨U,_,a⟩ := mem_biUnion.mp hi
    exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp a).1).1,(mem_filter.mp a).2⟩
  rw [eq,card_biUnion,z,sum_const,smul_eq_mul,mul_one,s.fullFront g]
  intro U u V v ne
  exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (g.first.pair s.W u v ne)
end S7

private structure Signs7 (s : S7) (A C : Rw7) : Prop extends Sides7 s.W A C where
  orient : ((∀ x ∈ A, 0 < s.d x) ∧ (∀ x ∈ C, s.d x < 0)) ∨
    ((∀ x ∈ A, s.d x < 0) ∧ (∀ x ∈ C, 0 < s.d x))

namespace Signs7
variable {s : S7}
private lemma swap (h : Signs7 s A C) : Signs7 s C A :=
  ⟨h.toSides7.swap,h.orient.elim (fun e => Or.inr e.symm) (fun e => Or.inl e.symm)⟩
private lemma sub (h : Signs7 s A C) : A ⊆ s.W := h.toSides7.sub
private lemma cross (h : Signs7 s A C) (ax : x ∈ A) (cy : y ∈ C) :
    x ≠ y := h.toSides7.cross ax cy
private lemma mono (h : Signs7 s A C) (u : U.Nonempty) (l : U ⊆ A) : (∑ i ∈ U, s.d i) ≠ 0 := by
  rcases h.orient with b|b
  · exact ne_of_gt (sum_pos (fun i hi => b.1 i (l hi)) u)
  exact ne_of_lt (sum_neg (fun i hi => b.1 i (l hi)) u)

private lemma opp (h : Signs7 s A C) (ax : x ∈ A) (wy : y ∈ s.W) (z : s.d x + s.d y = 0) :
    y ∈ C := by
  rcases h.toSides7.mem wy with ay|cy
  · rcases h.orient with b|b <;> linarith only [b.1 x ax,b.1 y ay,z]
  exact cy
end Signs7

private lemma sOccupy (ca : A.card = 3) {a b c : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ax : x ∈ A) : x = a ∨ x = b ∨ x = c := by
  rw [← sTriple ha hb hc ab ac bc ca] at ax
  simpa using ax

namespace S7
variable (s : S7)

private lemma color (g : Grid7 s P Q R) : ∃ A C, Signs7 s A C := by
  let A := s.W.filter fun i => 0 < s.d i
  let C := s.W \ A
  have sub : A ⊆ s.W := filter_subset _ _
  have a : A.card = 3 := s.plus g
  have c : C.card = 3 := by unfold C;rw [card_sdiff_of_subset sub,s.size6 g,a]
  have eq : s.W = A ∪ C := by
    ext i
    simp only [C,mem_union,mem_sdiff]
    exact ⟨fun hi => or_iff_not_imp_left.mpr (fun h => ⟨hi,h⟩),fun h => h.elim (@sub i) And.left⟩
  refine ⟨A,C,⟨⟨a,c,disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h,eq⟩,
    Or.inl ⟨fun _ h => (mem_filter.mp h).2,?_⟩⟩⟩
  intro i hi
  obtain ⟨wi,ni⟩ := mem_sdiff.mp hi
  exact lt_of_le_of_ne (le_of_not_gt (fun p => ni (mem_filter.mpr ⟨wi,p⟩)))
    (s.nz i (by rw [s.same g];exact wi))

private lemma mate (g : Grid7 s P Q R) (h : Signs7 s A C) (ax : x ∈ A) :
    ∃ U ∈ P, x ∈ U ∧ ∃ y ∈ C, y ∈ U ∧ s.W ∩ U = {x,y} := by
  obtain ⟨U,u,xu⟩ := g.first.cover x (h.sub ax)
  obtain ⟨y,wy,yu,_,e,d⟩ := s.pairRow g u (h.sub ax) xu
  exact ⟨U,u,xu,y,h.opp ax wy d,yu,e⟩

private lemma fresh (u : U ∈ s.B) (v : V ∈ s.B) (n : U ≠ V)
    (xu : x ∈ U) (xv : x ∈ V) (yu : y ∈ U) (ne : x ≠ y) : y ∉ V :=
  fun e => n (s.collision u v ne xu xv yu e)

private lemma allMates (g : Grid7 s P Q R) (h : Signs7 s A C) (ax : x ∈ A)
    (v : V ∈ R) (xv : x ∈ V) (cy : y ∈ C) (yv : y ∈ V) :
    (∀ z ∈ C, ∃ U ∈ s.B, x ∈ U ∧ z ∈ U) ∧ ∀ z ∈ C, z ∈ V → z = y := by
  obtain ⟨U,u,xu,a,ca,au,_⟩ := s.mate g h ax
  obtain ⟨J,j,xj,b,cb,bj,_⟩ := s.mate g.swap h ax
  have ab := s.fresh (g.sb u) (g.swap.sb j) (fun e => disjoint_left.mp g.pq u (e.symm ▸ j))
    xu xj au (h.cross ax ca)
  have av := s.fresh (g.sb u) (g.rb v) (fun e => disjoint_left.mp g.pr u (e.symm ▸ v))
    xu xv au (h.cross ax ca)
  have bv := s.fresh (g.swap.sb j) (g.rb v) (fun e => disjoint_left.mp g.qr j (e.symm ▸ v))
    xj xv bj (h.cross ax cb)
  have cases (z : ℕ) (cz : z ∈ C) := sOccupy h.cc ca cb cy (by rintro rfl;contradiction)
    (by rintro rfl;contradiction) (by rintro rfl;contradiction) cz
  constructor
  · intro z cz
    rcases cases z cz with rfl|rfl|rfl
    · exact ⟨_,g.sb u,xu,au⟩
    · exact ⟨_,g.swap.sb j,xj,bj⟩
    exact ⟨_,g.rb v,xv,yv⟩
  intro z cz zv
  rcases cases z cz with rfl|rfl|rfl <;> first | contradiction | rfl

private lemma otherSame (g : Grid7 s P Q R) (h : Signs7 s A C) (ax : x ∈ A)
    (u : U ∈ s.B) (xu : x ∈ U) (cy : y ∈ C) (yu : y ∈ U) :
    ∀ z ∈ C, z ∈ U → z = y := by
  have p {P Q R : Fa7} (g : Grid7 s P Q R) (v : U ∈ P) (i : ℕ) (ci : i ∈ C) (iu : i ∈ U) :
      i = y := by
    obtain ⟨j,_,_,_,e,_⟩ := s.pairRow g v (h.sub ax) xu
    have z {k : ℕ} (ck : k ∈ C) (ku : k ∈ U) : k = j := by
      have a := mem_inter.mpr ⟨h.swap.sub ck,ku⟩
      rw [e,mem_insert,mem_singleton] at a
      exact a.resolve_left (h.cross ax ck).symm
    exact (z ci iu).trans (z cy yu).symm
  rw [g.all,mem_union,mem_union] at u
  rcases u with (u|u)|u
  · exact p g u
  · exact p g.swap u
  exact (s.allMates g h ax u xu cy yu).2

private lemma edge (g : Grid7 s P Q R) (h : Signs7 s A C)
    (u : U ∈ s.B) (ax : x ∈ A) (xu : x ∈ U) (cy : y ∈ C) (yu : y ∈ U) :
    s.W ∩ U = {x,y} := by
  ext i
  simp only [mem_inter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨wi,ui⟩
    rcases h.toSides7.mem wi with a|c
    · exact Or.inl (s.otherSame g h.swap cy u yu ax xu i a ui)
    exact Or.inr (s.otherSame g h ax u xu cy yu i c ui)
  rintro (rfl|rfl)
  · exact ⟨h.sub ax,xu⟩
  exact ⟨h.swap.sub cy,yu⟩
end S7

namespace S7
variable (s : S7)

private lemma twice (g : Grid7 s P Q R) (h : Signs7 s A C) (u : U ∈ R)
    (ax : x ∈ A) (xu : x ∈ U) (pure : s.W ∩ U ⊆ A) :
    ∃ V ∈ R, (s.W ∩ V).Nonempty ∧ s.W ∩ V ⊆ C := by
  by_contra! no
  have pick (i : ℕ) (ci : i ∈ C) : ∃ a ∈ A, ∃ V ∈ R, i ∈ V ∧ a ∈ V := by
    obtain ⟨V,v,vi⟩ := g.third.cover i (h.swap.sub ci)
    have y := no V v ⟨i,mem_inter.mpr ⟨h.swap.sub ci,vi⟩⟩
    obtain ⟨a,ha,na⟩ := not_subset.mp y
    obtain ⟨wa,va⟩ := mem_inter.mp ha
    exact ⟨a,(h.toSides7.mem wa).resolve_right na,V,v,vi,va⟩
  choose! f hf using pick
  have e : C.card ≤ (A.erase x).card := by
    apply card_le_card_of_injOn f
    · intro i ci
      obtain ⟨af,V,v,vi,vf⟩ := hf i ci
      refine mem_erase.mpr ⟨?_,af⟩
      intro eq
      have ve := g.third.uniq v u (eq ▸ vf : x ∈ V) xu
      exact disjoint_right.mp h.di ci (pure (mem_inter.mpr ⟨h.swap.sub ci,ve ▸ vi⟩))
    intro i ci j cj eq
    obtain ⟨af,V,v,vi,vf⟩ := hf i ci
    obtain ⟨_,J,r,jj,jf⟩ := hf j cj
    have ev := g.third.uniq v r vf (eq.symm ▸ jf)
    exact s.otherSame g h af (g.rb v) vf cj (ev.symm ▸ jj) i ci vi
  rw [card_erase_of_mem ax,h.ca,h.cc] at e
  contradiction

private lemma notTwo (g : Grid7 s P Q R) (u : U ∈ R) (v : V ∈ R) (ne : U ≠ V)
    (a : s.half (s.W ∩ U)) (b : s.half (s.W ∩ V)) : False := by
  have di := g.third.separate u v ne
  obtain ⟨i,wi,ni,nj⟩ := s.outside g (g.rb u) (g.rb v) di
  obtain ⟨j,hj⟩ := s.touch inter_subset_left inter_subset_left a b wi
    (fun e => ni (mem_inter.mp e).2) (fun e => nj (mem_inter.mp e).2)
  exact disjoint_left.mp di (mem_inter.mp (mem_inter.mp hj).1).2 (mem_inter.mp (mem_inter.mp hj).2).2

private lemma pureMass (g : Grid7 s P Q R) (h : Signs7 s A C) (u : U ∈ s.Hh)
    (p : (s.W ∩ U).Nonempty) (b : s.W ∩ U ⊆ A) : s.half (s.W ∩ U) := by
  have r := s.read U u
  rw [s.same g] at r
  exact r.resolve_left (h.mono p b)

private lemma mixedClean (g : Grid7 s P Q R) (h : Signs7 s A C)
    (u : U ∈ R) (ax : x ∈ A) (xu : x ∈ U) (cy : y ∈ C) (yu : y ∈ U) (cz : z ∈ C)
    (n : y ≠ z) : sNoLink s.B y z := by
  intro V v yv zv
  have ok {P Q R : Fa7} (g : Grid7 s P Q R) (hV : V ∈ P) : False := by
    obtain ⟨a,wa,_,_,e,o⟩ := s.pairRow g hV (h.swap.sub cy) yv
    have k := mem_inter.mpr ⟨h.swap.sub cz,zv⟩
    rw [e,mem_insert,mem_singleton] at k
    have eq := k.resolve_left n.symm
    exact disjoint_right.mp h.di cz (eq.symm ▸ h.swap.opp cy wa o)
  have vb := v
  rw [g.all,mem_union,mem_union] at v
  rcases v with (p|q)|r
  · exact ok g p
  · exact ok g.swap q
  have e := g.third.uniq u r yu yv
  exact n (s.otherSame g h ax vb (e ▸ xu) cy yv z cz zv).symm

private lemma conflict (g : Grid7 s P Q R) (h : Signs7 s A C) (ax : x ∈ A)
    (u : U ∈ R) (xu : x ∈ U) (pure : s.W ∩ U ⊆ A)
    (v : V ∈ R) (ne : U ≠ V) (bal : s.half (s.W ∩ V)) (er : s.E = U) : False := by
  have di := g.third.separate u v ne
  obtain ⟨i,wi,iu,iv⟩ := s.outside g (g.rb u) (g.rb v) di
  obtain ⟨J,j,ij⟩ := g.third.cover i wi
  have ju : J ≠ U := by rintro rfl;contradiction
  have jv : J ≠ V := by rintro rfl;contradiction
  have live := s.onB (g.rb j) (by rw [er]; exact ju)
  have nz : ¬ s.half (s.W ∩ J) := fun b => s.notTwo g j v jv b bal
  have wj : (s.W ∩ J).Nonempty := ⟨i,mem_inter.mpr ⟨wi,ij⟩⟩
  obtain ⟨a,ha,na⟩ := not_subset.mp (show ¬ s.W ∩ J ⊆ C from
    fun l => nz (s.pureMass g h.swap live wj l))
  obtain ⟨c,hc,nc⟩ := not_subset.mp (show ¬ s.W ∩ J ⊆ A from
    fun l => nz (s.pureMass g h live wj l))
  obtain ⟨wa,aj⟩ := mem_inter.mp ha
  obtain ⟨wc,cj⟩ := mem_inter.mp hc
  have aa := (h.toSides7.mem wa).resolve_right na
  have cc := (h.toSides7.mem wc).resolve_left nc
  obtain ⟨F,p,xp,y,cy,yp,ep⟩ := s.mate g h ax
  obtain ⟨G,q,xq,z,cz,zq,eq⟩ := s.mate g.swap h ax
  have yz : y ≠ z := fun e => disjoint_left.mp g.pq p
    ((s.collision (g.sb p) (g.swap.sb q) (h.cross ax cy) xp xq yp (e.symm ▸ zq)).symm ▸ q)
  have linked : c = y ∨ c = z := by
    obtain ⟨L,l,cl,xl⟩ := (s.allMates g h.swap cc j cj aa aj).1 x ax
    have m := mem_inter.mpr ⟨wc,cl⟩
    rw [g.all,mem_union,mem_union] at l
    rcases l with (p'|q')|r'
    · have e := g.first.uniq p' p xl xp
      rw [e,ep,mem_insert,mem_singleton] at m
      exact Or.inl (m.resolve_left (h.cross ax cc).symm)
    · have e := g.second.uniq q' q xl xq
      rw [e,eq,mem_insert,mem_singleton] at m
      exact Or.inr (m.resolve_left (h.cross ax cc).symm)
    exact (ju ((g.third.uniq j r' cj cl).trans (g.third.uniq r' u xl xu))).elim
  have clean : sNoLink s.B y z := by
    rcases linked with rfl|rfl
    · exact s.mixedClean g h j aa aj cc cj cz yz
    exact (s.mixedClean g h j aa aj cc cj cy yz.symm).symm
  obtain ⟨O,o,xy,xz⟩ := s.oneSep (h.sub ax) (h.swap.sub cy) (h.swap.sub cz)
    (h.cross ax cy) (h.cross ax cz) yz
  obtain ⟨L,l,sub,_⟩ := s.linked o
  have xo : x ∈ O := by
    by_contra no
    exact clean L l (sub (not_not.mp (mt xy.mpr no))) (sub (not_not.mp (mt xz.mpr no)))
  have lx := sub xo
  have so : s.W ∩ O ⊆ U := by
    intro k hk
    obtain ⟨wk,ok⟩ := mem_inter.mp hk
    have m := mem_inter.mpr ⟨wk,sub ok⟩
    rw [g.all,mem_union,mem_union] at l
    rcases l with (p'|q')|r'
    · rw [g.first.uniq p' p lx xp,ep,mem_insert,mem_singleton] at m
      exact (m.resolve_right fun e => xy.mp xo (e ▸ ok)).symm ▸ xu
    · rw [g.second.uniq q' q lx xq,eq,mem_insert,mem_singleton] at m
      exact (m.resolve_right fun e => xz.mp xo (e ▸ ok)).symm ▸ xu
    exact g.third.uniq r' u lx xu ▸ sub ok
  have co : s.W ∩ O ⊆ A := fun k hk => pure (mem_inter.mpr ⟨(mem_inter.mp hk).1,so hk⟩)
  have halfO := s.pureMass g h o ⟨x,mem_inter.mpr ⟨h.sub ax,xo⟩⟩ co
  obtain ⟨k,hk⟩ := s.touch inter_subset_left inter_subset_left halfO bal wi
    (fun e => iu (so e)) (fun e => iv (mem_inter.mp e).2)
  exact disjoint_left.mp di (so (mem_inter.mp hk).1) (mem_inter.mp (mem_inter.mp hk).2).2
end S7

namespace S7
variable (s : S7)

private lemma crossEvery (g : Grid7 s P Q R) (h : Signs7 s A C)
    (ax : x ∈ A) (u : U ∈ s.B) (xu : x ∈ U) : ∃ y ∈ C, y ∈ U := by
  have p {P Q R : Fa7} (g : Grid7 s P Q R) (p : U ∈ P) : ∃ y ∈ C, y ∈ U := by
    obtain ⟨y,wy,yu,_,_,e⟩ := s.pairRow g p (h.sub ax) xu
    exact ⟨y,h.opp ax wy e,yu⟩
  have t := u
  rw [g.all,mem_union,mem_union] at t
  rcases t with (p'|q')|r
  · exact p g p'
  · exact p g.swap q'
  by_contra! no
  have pure : s.W ∩ U ⊆ A := by
    intro i hi
    obtain ⟨wi,ui⟩ := mem_inter.mp hi
    exact (h.toSides7.mem wi).resolve_right fun ci => no i ci ui
  obtain ⟨V,v,⟨j,hj⟩,vc⟩ := s.twice g h r ax xu pure
  have n : U ≠ V := by
    rintro rfl
    exact disjoint_left.mp h.di (pure hj) (vc hj)
  have pu : (s.W ∩ U).Nonempty := ⟨x,mem_inter.mpr ⟨h.sub ax,xu⟩⟩
  by_cases er : s.E = U
  · have b := s.pureMass g h.swap (s.onB (g.rb v) (by rw [er];exact n.symm)) ⟨j,hj⟩ vc
    exact s.conflict g h ax r xu pure v n b er
  have a := s.pureMass g h (s.onB u (Ne.symm er)) pu pure
  by_cases ev : s.E = V
  · exact s.conflict g h.swap (vc hj) v (mem_inter.mp hj).2 vc r n.symm a ev
  have b := s.pureMass g h.swap (s.onB (g.rb v) (Ne.symm ev)) ⟨j,hj⟩ vc
  exact s.notTwo g r v n a b

private lemma graph (g : Grid7 s P Q R) (h : Signs7 s A C) :
    (s.B.image fun U => U ∩ (A ∪ C)).erase ∅ = (A ×ˢ C).image fun z => ({z.1,z.2} : Rw7) := by
  ext T
  rw [← h.un]
  constructor
  · intro t
    obtain ⟨nt,m⟩ := mem_erase.mp t
    obtain ⟨U,u,rfl⟩ := mem_image.mp m
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr nt
    obtain ⟨ui,wi⟩ := mem_inter.mp hi
    rcases h.toSides7.mem wi with ai|ci
    · obtain ⟨j,cj,uj⟩ := s.crossEvery g h ai u ui
      exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨ai,cj⟩,
        (s.edge g h u ai ui cj uj).symm.trans (inter_comm _ _)⟩
    obtain ⟨j,aj,uj⟩ := s.crossEvery g h.swap ci u ui
    exact mem_image.mpr ⟨(j,i),mem_product.mpr ⟨aj,ci⟩,
      (s.edge g h u aj uj ci ui).symm.trans (inter_comm _ _)⟩
  intro t
  obtain ⟨⟨i,j⟩,pair,rfl⟩ := mem_image.mp t
  obtain ⟨ai,cj⟩ := mem_product.mp pair
  obtain ⟨V,v,vi⟩ := g.third.cover i (h.sub ai)
  obtain ⟨k,ck,vk⟩ := s.crossEvery g h ai (g.rb v) vi
  obtain ⟨U,u,ui,uj⟩ := (s.allMates g h ai v vi ck vk).1 j cj
  exact mem_erase.mpr ⟨by simp,mem_image.mpr ⟨U,u,(inter_comm U s.W).trans (s.edge g h u ai ui cj uj)⟩⟩

private lemma endgame (g : Grid7 s P Q R) (h : Signs7 s A C) (x : ℕ) (wx : x ∈ s.W) :
    ∃ y ∈ s.W, y ≠ x ∧ s.heavy y := by
  have c := s.crit A (mem_powersetCard.mpr ⟨h.sub,h.ca⟩) C
    (mem_powersetCard.mpr ⟨h.swap.sub,h.cc⟩) h.di (s.graph g h) x (by rw [← h.un];exact wx)
  change 2 ≤ (s.K.filter fun U => (U ∩ (A ∪ C)).card = 1 ∧ x ∉ U).card at c
  rw [← h.un] at c
  obtain ⟨U,u,V,v,ne⟩ := one_lt_card.mp c
  have pick (J : Rw7) (j : J ∈ s.K.filter fun U => (U ∩ s.W).card = 1 ∧ x ∉ U)
      (n : J ≠ s.E) : ∃ y ∈ s.W, y ≠ x ∧ s.heavy y := by
    obtain ⟨k,one,nx⟩ := mem_filter.mp j
    obtain ⟨y,e⟩ := card_eq_one.mp one
    obtain ⟨jy,wy⟩ := mem_inter.mp (show y ∈ J ∩ s.W by rw [e];simp)
    exact ⟨y,wy,by rintro rfl;contradiction,
      s.singleton (mem_erase.mpr ⟨n,mem_union_right _ k⟩)
        (by rw [s.same g]; exact wy) ((inter_comm _ _).trans e)⟩
  by_cases e : U = s.E
  · exact pick V v (by rw [← e];exact ne.symm)
  exact pick U u e
end S7

private lemma sFinish (s : S7) (g : Grid7 s P Q R) : False := by
  obtain ⟨A,C,h⟩ := s.color g
  obtain ⟨i,ti⟩ := s.act
  obtain ⟨x,wx,_,a⟩ := s.endgame g h i (s.sub ti)
  obtain ⟨y,wy,n,b⟩ := s.endgame g h x wx
  exact n (s.heavyEq wy wx b a)

theorem Conjectures.TriangleLogSaving.Jz07 : (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let D := Finset.range 80
let parts := fun (P : Finset (Finset (Finset ℕ))) (B L : Finset (Finset ℕ)) =>
  P.card = 3 ∧ (∀ A ∈ P, A.card = 20 ∧ (∀ U ∈ A, U ⊆ D ∧ U.card = 4) ∧
    (∀ x ∈ D, ∃! U, U ∈ A ∧ x ∈ U)) ∧
  B = P.biUnion id ∧ B.card = 60 ∧
  (∀ U ∈ B, ∀ V ∈ B, U ≠ V → (U ∩ V).card ≤ 1) ∧
  L.card = 120 ∧ (∀ V ∈ L, V.card = 2 ∧ ∃ U ∈ B, V ⊆ U) ∧
  (∀ U ∈ B, ∀ x ∈ U, ∃! V, V ∈ L ∧ V ⊆ U ∧ x ∈ V)
let test3 := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card
let test4 := fun (H : Finset (Finset ℕ)) =>
  ∀ W ∈ D.powerset, W.card = 4 → ∀ E ∈ H,
    3 ≤ (W.filter fun x => ∃ U ∈ H.erase E,
      W ∩ U = {x} ∨ W \ U = {x}).card
∀ P B L, parts P B L → ∀ K : Finset (Finset ℕ), K ⊆ L →
  let H := B ∪ K
  test3 D H → test4 H →
  ((∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (D.filter fun x => 0 < w x ∨ 0 < v x).card ≤ 6 →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i) ↔
   ∀ A ∈ D.powersetCard 3, ∀ C ∈ D.powersetCard 3, Disjoint A C →
    let W := A ∪ C
    let edges := (A ×ˢ C).image fun z => ({z.1,z.2} : Finset ℕ)
    ((B.image fun U => U ∩ W).erase ∅ = edges) →
    ∀ x ∈ W, 2 ≤ (K.filter fun U => (U ∩ W).card = 1 ∧ x ∉ U).card)) := by
  classical
  intro good sq D parts test3 test4 family B L h K k H test four
  obtain ⟨sc,cl,b,cb,lin,_,edge,unique⟩ := h
  have ne : B.Nonempty := card_pos.mp (by omega)
  have parent : ∀ U ∈ K, U.card = 2 ∧ ∃ V ∈ B, U ⊆ V := fun U u => edge U (k u)
  change sRecover D (B ∪ K) ↔ sCriterion D B K
  refine ⟨sForward ne parent,?_⟩
  intro crit E he w v gw gv hi read i id
  by_contra diff
  let W := D.filter fun j => 0 < w j ∨ 0 < v j
  let T := W.filter fun j => w j ≠ v j
  have wd : W ⊆ D := filter_subset _ _
  have tw : T ⊆ W := filter_subset _ _
  have sw (j : ℕ) (hj : j ∈ D) (h : j ∉ W) : w j = 0 :=
    le_antisymm (le_of_not_gt fun a => h (mem_filter.mpr ⟨hj,Or.inl a⟩)) (gw.1 j hj)
  have sv (j : ℕ) (hj : j ∈ D) (h : j ∉ W) : v j = 0 :=
    le_antisymm (le_of_not_gt fun a => h (mem_filter.mpr ⟨hj,Or.inr a⟩)) (gv.1 j hj)
  have st (j : ℕ) (hj : j ∈ W) (h : j ∉ T) : w j = v j :=
    Classical.byContradiction fun e => h (mem_filter.mpr ⟨hj,e⟩)
  have iw : i ∈ W := by
    by_contra h
    exact diff ((sw i id h).trans (sv i id h).symm)
  have lo : 3 ≤ W.card := gw.2.trans (card_le_card (fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1,Or.inl (mem_filter.mp h).2⟩))
  obtain ⟨P,p,Q,q,R,r,all,pq,pr,qr,pe,qe⟩ :=
    sOrder family sc (fun P p => (cl P p).1) b cb E
  have pt (Y : Fa7) (y : Y ∈ family) : Part7 W Y := by
    constructor
    · intro j hj
      obtain ⟨U,⟨u,ju⟩,_⟩ := (cl Y y).2.2 j (wd hj)
      exact ⟨U,u,ju⟩
    intro U V u vv j ju jv
    exact ((cl Y y).2.2 j (((cl Y y).2.1 U u).1 ju)).unique ⟨u,ju⟩ ⟨vv,jv⟩
  have mass : (∑ j ∈ W, w j) = ∑ j ∈ W, v j := by
    obtain ⟨U,hu,off⟩ := sVacant (cl P p).1 (pt P p) hi E
    obtain ⟨nu,u⟩ := mem_erase.mp hu
    have ub : U ∈ B := by rw [all]; exact mem_union_left _ (mem_union_left _ u)
    have eq := read U (mem_erase.mpr ⟨nu,mem_union_left _ ub⟩)
    rw [sDotW wd w sw,sDotW wd v sv,sDotSum,sDotSum,off,sum_empty,sum_empty,mul_zero,sub_zero,sub_zero] at eq
    apply (sq_eq_sq_iff_eq_or_eq_neg.mp eq).elim _ _
    · exact fun h => h
    intro h
    have a := sum_nonneg (s := W) fun j hj => gw.1 j (wd hj)
    have c := sum_nonneg (s := W) fun j hj => gv.1 j (wd hj)
    linarith
  have tot : (∑ j ∈ T, (w j - v j)) = 0 := by
    rw [← sRestrict tw _ (fun j h n => sub_eq_zero.mpr (st j h n)), sum_sub_distrib,mass,sub_self]
  have top : sCriterion W B K := by
    intro A a C c dis
    have up (Y : Rw7) (y : Y ∈ W.powersetCard 3) : Y ∈ D.powersetCard 3 :=
      mem_powersetCard.mpr ⟨(mem_powersetCard.mp y).1.trans wd,(mem_powersetCard.mp y).2⟩
    exact crit A (up A a) C (up C c) dis
  have mat : ∀ V ∈ B, ∀ U ∈ K, U ⊆ V → ∀ A ∈ K, A ⊆ V → ∀ x ∈ U, x ∈ A → U = A :=
    fun V hV U hU us A a sa x xu xa => (unique V hV x (us xu)).unique ⟨k hU,us,xu⟩ ⟨k a,sa,xa⟩
  have pos (j : ℕ) (hj : j ∈ W) : 0 < w j + v j := by
    rcases (mem_filter.mp hj).2 with a|a
    · exact add_pos_of_pos_of_nonneg a (gv.1 j (wd hj))
    exact add_pos_of_nonneg_of_pos (gw.1 j (wd hj)) a
  let s : S7 := ⟨W,T,B,K,E,fun j => w j + v j,fun j => w j - v j,lo,hi,tw,
    ⟨i,mem_filter.mpr ⟨iw,diff⟩⟩,pos,fun _ hj => sub_ne_zero.mpr (mem_filter.mp hj).2,tot,
    lin,parent,mat,fun x hx y hy z hz => test x (wd hx) y (wd hy) z (wd hz),
    fun X xd sz => four X (mem_powerset.mpr (xd.trans wd)) sz E he,
    top,fun U hu => sMassRead wd tw sw sv st mass (read U hu)⟩
  exact sFinish s (P := P) (Q := Q) (R := R)
    ⟨pt P p,pt Q q,pt R r,all,pq,pr,qr,pe,qe⟩

