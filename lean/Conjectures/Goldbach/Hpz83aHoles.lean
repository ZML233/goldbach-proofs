import Conjectures.Goldbach.Hpz83aBridge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Push

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Finset
namespace TinyBatch
variable {n m : ℕ}


lemma small (d : Fin m → ℤ) (hm : 0 < m) (hn : 0 < n)
    (h : ∑ i, d i = 0) (w : ∀ i j, d i - d j ≤ n) :
    ∃ S : Finset (Fin m), 0 < S.card ∧ S.card ≤ n ∧ ∑ i ∈ S, d i = 0 := by
  classical
  by_contra! bad
  have big : n < m := by
    by_contra! e
    exact bad univ (by simpa) (by simpa) h
  obtain ⟨a,_,l⟩ := exists_min_image univ d ⟨⟨0,hm⟩,mem_univ _⟩
  obtain ⟨b,_,u⟩ := exists_max_image univ d ⟨⟨0,hm⟩,mem_univ _⟩
  have ha : d a < 0 := by
    by_contra! e
    have f : d a ≠ 0 := by simpa using bad {a} (by simp) (by simpa)
    have := sum_pos (s := univ) (f := d) (fun i hi => lt_of_lt_of_le
      (show 0 < d a by omega) (l _ hi)) ⟨a,mem_univ _⟩
    omega
  have hb : 0 ≤ d b := by
    by_contra! e
    have := sum_neg (s := univ) (f := d) (fun i hi => lt_of_le_of_lt
      (u i hi) e) ⟨a,mem_univ _⟩
    omega
  let I := Ioc (d a) (d b)
  let F (S : Finset (Fin m)) := S.sum d
  have build (k : ℕ) (hk : k ≤ n) : ∃ S : Finset (Fin m), S.card = k ∧ F S ∈ I ∧
      k+1 ≤ (I ∩ S.powerset.image F).card := by
    induction k with
    | zero =>
      have z : F ∅ ∈ I := by simpa [F,I] using And.intro ha hb
      exact ⟨∅,rfl,z,card_pos.mpr ⟨_,mem_inter.mpr ⟨z,mem_image_of_mem _
        (mem_powerset.mpr (Subset.refl _))⟩⟩⟩
    | succ k ih =>
      obtain ⟨S,c,g,r⟩ := ih (by omega)
      have zsum : (univ \ S).sum d + F S = 0 := (sum_sdiff (subset_univ S)).trans h
      have ne : (univ \ S).Nonempty := card_pos.mp (by
        rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin];omega)
      obtain ⟨x,hx,q⟩ : ∃ x ∈ univ \ S, d x + F S ∈ I := by
        obtain ⟨l',u'⟩ := mem_Ioc.mp g
        by_cases p : F S ≤ 0
        · have y : ∃ x ∈ univ \ S, 0 ≤ d x := by
            by_contra! e
            have foo := sum_neg e ne
            have : (univ \ S).sum d + F S < 0 := add_neg_of_neg_of_nonpos foo p
            exact this.ne zsum
          obtain ⟨x,v,f⟩ := y
          have := u x (mem_univ _)
          exact ⟨x,v,mem_Ioc.mpr ⟨by omega,by omega⟩⟩
        · have y : ∃ x ∈ univ \ S, d x ≤ 0 := by
            by_contra! e
            have foo := sum_pos e ne
            exact (add_pos foo (lt_of_not_ge p)).ne zsum.symm
          obtain ⟨x,v,f⟩ := y
          have := l x (mem_univ _)
          exact ⟨x,v,mem_Ioc.mpr ⟨by omega,by omega⟩⟩
      have nx := (mem_sdiff.mp hx).2
      let T := insert x S
      have ct : T.card = k+1 := (card_insert_of_notMem nx).trans (by rw [c])
      have gt : F T ∈ I := by simpa [F,T,sum_insert nx] using q
      have fr : F T ∉ I ∩ S.powerset.image F := by
        intro z
        obtain ⟨A,e,t⟩ := mem_image.mp (mem_inter.mp z).2
        have sub := mem_powerset.mp e
        have aa : A ⊆ T := sub.trans (subset_insert _ _)
        apply bad (T \ A) (card_pos.mpr ⟨x,mem_sdiff.mpr ⟨mem_insert_self _ _,fun y => nx (sub y)⟩⟩)
          ((card_le_card sdiff_subset).trans (ct.le.trans hk))
        have v := sum_sdiff (f := d) aa
        change _ + F A = F T at v
        omega
      refine ⟨T,ct,gt,?_⟩
      have sub : insert (F T) (I ∩ S.powerset.image F) ⊆ I ∩ T.powerset.image F :=
        insert_subset (mem_inter.mpr ⟨gt,mem_image_of_mem _ (mem_powerset.mpr (Subset.refl _))⟩)
          (inter_subset_inter (Subset.refl _) (image_mono F (powerset_mono.mpr (subset_insert _ _))))
      have z := card_le_card sub
      rw [card_insert_of_notMem fr] at z
      omega
  obtain ⟨S,_,_,t⟩ := build n le_rfl
  have x : n+1 ≤ I.card := t.trans (card_le_card inter_subset_left)
  rw [show I = _ from rfl,Int.card_Ioc] at x
  have := w b a
  omega


def hist (f : Fin m → Fin (n+1)) (s : Finset (Fin m)) (i : Fin (n+1)) :=
  (s.filter fun j => f j = i).card

lemma enum (a : Fin (n+1) → ℕ) (e : ∑ i, a i = m) :
    ∃ f : Fin m → Fin (n+1), Monotone f ∧ hist f univ = a := by
  let g := (Fintype.equivFinOfCardEq (α := Σ i, Fin (a i))
    (n := m) (by simp [Fintype.card_sigma,e])).symm
  let u := Sigma.fst ∘ g
  refine ⟨u ∘ Tuple.sort u,Tuple.monotone_sort _,?_⟩
  funext i
  let p := (Tuple.sort u).trans g
  have t := p.sum_comp (fun z => if z.1 = i then (1:ℕ) else 0)
  rw [Fintype.sum_sigma] at t
  change (∑ j, if (u ∘ Tuple.sort u) j = i then (1:ℕ) else 0) = _ at t
  rw [sum_boole,Nat.cast_id] at t
  simpa [hist,apply_ite Finset.card] using t

lemma sums (f : Fin m → Fin (n+1)) (s : Finset (Fin m)) :
    (∑ i, hist f s i) = s.card ∧
    (∑ i, i.val * hist f s i) = ∑ j ∈ s, (f j).val := by
  constructor
  · simpa [hist] using sum_card_fiberwise_eq_card_filter s univ f
  · rw [← sum_fiberwise s f (fun j => (f j).val)]
    refine sum_congr rfl fun i _ => ?_
    trans ∑ _j ∈ s.filter (fun j => f j = i), i.val
    · simp [hist,Nat.mul_comm]
    exact sum_congr rfl fun j hj => congrArg Fin.val (mem_filter.mp hj).2.symm

end TinyBatch
open TinyBatch

private theorem batchTrade : (by
  classical
  exact
    ∀ (n : ℕ) (x y : Fin (n+1) → ℕ), x ≠ y →
      (∑ i, x i) = (∑ i, y i) → (∑ i : Fin (n+1), i.val * x i) = (∑ i : Fin (n+1), i.val * y i) →
      ∃ a b : Fin (n+1) → ℕ,
        (∀ i, a i ≤ x i - y i ∧ b i ≤ y i - x i) ∧
        0 < (∑ i, a i) ∧ (∑ i, a i) ≤ n ∧
        (∑ i, a i) = (∑ i, b i) ∧ (∑ i : Fin (n+1), i.val * a i) = (∑ i : Fin (n+1), i.val * b i)) := by
  classical
  intro n x y xy c z
  let a i := x i - y i
  let b i := y i - x i
  let m := ∑ i, a i
  have e (i) : a i + y i = b i + x i := by unfold a b;omega
  have h : ∑ i, b i = m := by
    have t := sum_congr (s₁ := univ) rfl fun i _ => e i
    rw [sum_add_distrib,sum_add_distrib,c] at t
    exact (Nat.add_right_cancel t).symm
  have hw : ∑ i, i.val * a i = ∑ i, i.val * b i := by
    have t := sum_congr (s₁ := univ) rfl fun i _ => congrArg (i.val * ·) (e i)
    simp only [Nat.mul_add,sum_add_distrib,z] at t
    exact Nat.add_right_cancel t
  have hn : 0 < n := by
    cases n with
    | zero =>
      exfalso
      apply xy
      funext i
      have : i = 0 := by omega
      simpa [this] using c
    | succ n => omega
  have hm : 0 < m := by
    by_contra! bad
    have ha : ∑ i, a i = 0 := Nat.eq_zero_of_le_zero bad
    have hb := h.trans ha
    apply xy
    funext i
    have t := Finset.sum_eq_zero_iff_of_nonneg (f := a) (fun _ _ => Nat.zero_le _) |>.mp ha i (mem_univ _)
    have r := Finset.sum_eq_zero_iff_of_nonneg (f := b) (fun _ _ => Nat.zero_le _) |>.mp hb i (mem_univ _)
    have := e i
    omega
  obtain ⟨f,p,u⟩ := TinyBatch.enum a (show ∑ i, a i = m from rfl)
  obtain ⟨g,q,v⟩ := TinyBatch.enum b h
  let d (i) := ((f i).val : ℤ) - (g i).val
  have r := (sums f univ).2
  have t := (sums g univ).2
  rw [u] at r
  rw [v] at t
  have zd : ∑ i, d i = 0 := by
    unfold d
    rw [sum_sub_distrib,sub_eq_zero]
    exact_mod_cast r.symm.trans (hw.trans t)
  have wd (i j) : d i - d j ≤ n := by
    unfold d
    rcases le_total i j with k|k
    · have := p k;omega
    · have := q k;omega
  obtain ⟨S,l,r',z'⟩ := small d hm hn zd wd
  obtain ⟨s1,s2⟩ := sums f S
  obtain ⟨s3,s4⟩ := sums g S
  refine ⟨hist f S,hist g S,?_,by rwa [s1],by rwa [s1],s1.trans s3.symm,?_⟩
  · intro i
    change hist f S i ≤ a i ∧ hist g S i ≤ b i
    rw [← u,← v]
    exact ⟨card_le_card (filter_subset_filter _ (subset_univ _)),
      card_le_card (filter_subset_filter _ (subset_univ _))⟩
  · rw [s2,s4]
    unfold d at z'
    rw [sum_sub_distrib,sub_eq_zero] at z'
    exact_mod_cast z'

/- Bridge from uctpexx-hs, community commit 3125662ec, Apache-2.0.
   The trade is proved above by the sorted-pair method in the HPZ83 brief. -/
open Finset
namespace GapBound
variable {n : ℕ}

lemma bump {A B : Finset ℕ} {w : ℕ} (ha : A ⊆ range w) (hb : B ⊆ range w)
    (hc : A.card = B.card) (lt : A.sum id < B.sum id) :
    ∃ C ⊆ range w, C.card = A.card ∧ C.sum id = A.sum id + 1 := by
  have far : ∃ i ∈ A, ∃ j ∈ B \ A, i < j := by
    by_contra! h
    have e (S T : Finset ℕ) : (S \ T).sum id + (S ∩ T).sum id = S.sum id := by
      rw [← sum_union (by
        rw [Finset.disjoint_left];intro i a b;exact (mem_sdiff.mp a).2 (mem_inter.mp b).2)]
      congr 1
      ext i; simp
    have u := e A B
    have v := e B A
    rw [inter_comm B A] at v
    by_cases a : A.Nonempty
    · let z := A.min' a
      have p : (B \ A).sum id ≤ ∑ _i ∈ B \ A, z :=
        sum_le_sum fun i hi => h z (min'_mem _ _) i hi
      have q : (∑ _i ∈ A \ B, z) ≤ (A \ B).sum id :=
        sum_le_sum fun i hi => min'_le _ _ (mem_sdiff.mp hi).1
      rw [sum_const] at p
      rw [sum_const,card_sdiff_comm hc] at q
      omega
    · simp [not_nonempty_iff_eq_empty.mp a] at hc
      simp [card_eq_zero.mp hc.symm] at lt
  obtain ⟨i,hi,j,hj,l⟩ := far
  have g : ∃ k ∈ A, k+1 ≤ j ∧ k+1 ∉ A := by
    by_contra! h
    apply (mem_sdiff.mp hj).2
    suffices ∀ d : ℕ, i ≤ d → d ≤ j → d ∈ A from this j l.le le_rfl
    intro d hd
    induction d,hd using Nat.le_induction with
    | base => exact fun _ => hi
    | succ d _ ih => exact fun h' => h d (ih (by omega)) h'
  obtain ⟨k,hk,lk,nk⟩ := g
  have x : k+1 ∉ A.erase k := fun b => nk (mem_of_mem_erase b)
  refine ⟨insert (k+1) (A.erase k),insert_subset (mem_range.mpr
    (lk.trans_lt (mem_range.mp (hb (mem_sdiff.mp hj).1)))) ((erase_subset _ _).trans ha),?_,?_⟩
  · rw [card_insert_of_notMem x,card_erase_add_one hk]
  · rw [sum_insert x,← add_sum_erase _ id hk]
    simp only [id_eq]; omega

abbrev Table (n : ℕ) := Fin (n+1) → Finset ℕ
def size (A : Table n) (i : Fin (n+1)) := (A i).card
def cost (A : Table n) := ∑ i, (A i).sum id
def fit (w : Fin (n+1) → ℕ) (A : Table n) := ∀ i, A i ⊆ range (w i)

lemma step {w : Fin (n+1) → ℕ} {A B : Table n} (a : fit w A) (b : fit w B)
    (e : size A = size B) (l : cost A < cost B) :
    ∃ C, fit w C ∧ size C = size A ∧ cost C = cost A + 1 := by
  obtain ⟨i,_,h⟩ := exists_lt_of_sum_lt l
  obtain ⟨D,u,v,p⟩ := bump (a i) (b i) (congrFun e i) h
  let C := Function.update A i D
  refine ⟨C,?_,?_,?_⟩
  · intro j
    by_cases q : j = i
    · subst j;simpa [C]
    · simpa [C,q] using a j
  · funext j
    by_cases q : j = i
    · subst j;simp [C,size,v]
    · simp [C,size,q]
  · unfold cost
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => (A j).sum id) (mem_univ i)]
    have t : ∑ j ∈ univ.erase i, (C j).sum id = ∑ j ∈ univ.erase i, (A j).sum id :=
      sum_congr rfl fun j hj => by simp [C,(mem_erase.mp hj).1]
    rw [t,show C i = D by simp [C],p]
    omega


lemma same_profile {w : Fin (n+1) → ℕ} {u : ℕ} {A B : Table n} (a : fit w A) (b : fit w B)
    (e : size A = size B) (p : cost A ≤ u)
    (q : ∀ C, fit w C → size C = size B → cost C ≤ u+1 → cost C ≤ u) :
    cost B ≤ u := by
  by_cases h : cost A < cost B
  · obtain ⟨C,c,r,s⟩ := step a b e h
    exact same_profile c b (r.trans e) (q C c (r.trans e) (by omega)) q
  omega
termination_by u - cost A
decreasing_by
  have := q C c (r.trans e) (by omega)
  omega

def wt (x : Fin (n+1) → ℕ) := ∑ i, i.val * x i
def sm (x : Fin (n+1) → ℕ) := ∑ i, x i
def diff (x y : Fin (n+1) → ℕ) := ∑ i, (x i - y i)
lemma closer {x y : Fin (n+1) → ℕ} (ne : x ≠ y) (p : sm x = sm y) (q : wt x = wt y) :
    ∃ z : Fin (n+1) → ℕ, sm z = sm x ∧ wt z = wt x ∧
      (∀ i, z i ≤ max (x i) (y i)) ∧ diff x z ≤ n ∧ diff z y < diff x y := by
  obtain ⟨a,b,h,l,r,t,g⟩ := batchTrade n x y ne p q
  let z i := x i - a i + b i
  have f (i) : z i + a i = x i + b i := by have := h i;unfold z;omega
  refine ⟨z,?_,?_,?_,?_,?_⟩
  · have e := sum_congr (s₁ := univ) rfl fun i _ => f i
    rw [sum_add_distrib] at e
    conv_rhs at e => rw [sum_add_distrib]
    rw [t] at e
    exact Nat.add_right_cancel e
  · have e := sum_congr (s₁ := univ) rfl fun i _ => congrArg (i.val * ·) (f i)
    simp only [Nat.mul_add,sum_add_distrib] at e
    rw [g] at e
    exact Nat.add_right_cancel e
  · intro i;have := h i;have := f i;omega
  · exact le_trans (sum_le_sum fun i _ => show x i - z i ≤ a i by have := f i;omega) r
  · have e := sum_congr (s₁ := univ) rfl fun i _ =>
      show z i - y i + a i = x i - y i by have := h i;have := f i;omega
    rw [sum_add_distrib] at e
    unfold diff
    omega

lemma fill {w : Fin (n+1) → ℕ} {k s u : ℕ} {A B : Table n}
    (ha : fit w A) (hb : fit w B) (ka : sm (size A) = k) (kb : sm (size B) = k)
    (sa : wt (size A) = s) (sb : wt (size B) = s) (lo : cost A ≤ u)
    (gap : ∀ C, fit w C → sm (size C) = k → wt (size C) = s →
      cost C ≤ u + max 1 (n.choose 2) → cost C ≤ u) :
    cost B ≤ u := by
  have fixed (C) (c : fit w C) (e : size A = size C) : cost C ≤ u := by
    refine same_profile ha c e lo ?_
    intro D d f r
    exact gap D d (by rwa [f,← e]) (by rwa [f,← e]) (by omega)
  by_cases e : size A = size B
  · exact fixed B hb e
  obtain ⟨z,t,g,h,p,d⟩ := closer e (ka.trans kb.symm) (sa.trans sb.symm)
  have bound (i) : size A i ≤ w i ∧ z i ≤ w i := by
    have c : size A i ≤ w i := by simpa [size] using card_le_card (ha i)
    have b : size B i ≤ w i := by simpa [size] using card_le_card (hb i)
    exact ⟨c,(h i).trans (max_le c b)⟩
  obtain ⟨C,D,b,r⟩ := Conjectures.Goldbach.Hpz83aBridge (n+1) w (size A) z bound t.symm
  have ec : size A = size C := funext fun i => (b i).2.2.1.symm
  have ed : size D = z := funext fun i => (b i).2.2.2.1
  have dc : fit w D := fun i => (b i).2.1
  have kd : sm (size D) = k := by rw [ed,t,ka]
  have sd : wt (size D) = s := by rw [ed,g,sa]
  have lc := fixed C (fun i => (b i).1) ec
  change Nat.dist (cost C) (cost D) ≤ (diff (size A) z).choose 2 at r
  have u1 := Nat.choose_le_choose 2 p
  have ld : cost D ≤ u := gap D dc kd sd (by unfold Nat.dist at r;omega)
  exact fill dc hb kd kb sd sb ld gap
termination_by diff (size A) (size B)
decreasing_by rw [ed];exact d

end GapBound
open GapBound

theorem Conjectures.Goldbach.Hpz83aHoles : (by
  classical
  exact
    ∀ (n k s : ℕ) (w : Fin (n+1) → ℕ),
      let ok := fun u : ℕ => ∃ A : Fin (n+1) → Finset ℕ,
        (∀ i, A i ⊆ Finset.range (w i)) ∧
        (∑ i, (A i).card) = k ∧ (∑ i : Fin (n+1), i.val * (A i).card) = s ∧
        (∑ i, (A i).sum id) = u
      ∀ u v, ok u → ok v → u < v →
        ∃ t, ok t ∧ u < t ∧ t ≤ u + max 1 (Nat.choose n 2)) := by
  classical
  intro n k s w ok u v a b l
  obtain ⟨A,p,i,j,e⟩ := a
  obtain ⟨B,q,i',j',f⟩ := b
  by_contra! h
  have c : cost B ≤ u := by
    apply fill (A := A) (k := k) (s := s) p q i i' j j' (le_of_eq e)
    intro C r t g k'
    by_contra! x
    exact (h (cost C) ⟨C,r,t,g,rfl⟩ x).not_ge k'
  exact (not_le.mpr l) (f ▸ c)
