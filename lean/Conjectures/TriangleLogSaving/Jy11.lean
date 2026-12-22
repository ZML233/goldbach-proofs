import Mathlib

/-!
A finite construction for JY11. See the comments beside the data for
its geometry. A row is stored as a natural number with one bit per point.
All certificates below are checked by reduction in the kernel.
-/

namespace CrossingDesign11
open Finset
open scoped Classical

def D := range 171
def S := range 80
def full := (2:ℕ)^171 - 1
def cut (a : ℕ) := D.filter fun i => a.testBit i
def fam (l : List ℕ) := l.toFinset.image cut

def distinct : List ℕ → Bool
  | [] => true
  | a::l => !l.contains a && distinct l

def size (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => size a n + (a.testBit n).toNat

def basic (l : List ℕ) :=
  l.length == 175 && distinct l &&
  l.all fun a => decide (a < 2^171) && size a 80 % 2 == 0

def near (a b : ℕ) : Bool :=
  let i := a &&& b
  (i != 0 || ((a ||| b) &&& full) == full) && i != a && i != b

def clean (a b c d : ℕ) : Bool :=
  let two := (b &&& c) ||| (b &&& d) ||| (c &&& d)
  ((a ||| b ||| c ||| d) &&& full) != full &&
    (b &&& c &&& d) == 0 && ((a &&& two) == 0 || (a &&& two) == two)

def scan (f : ℕ → List ℕ → Bool) : List ℕ → Bool
  | [] => true
  | a::l => f a l && scan f l

def check : ℕ → List ℕ → List ℕ → Bool
  | 0, [d,c,b,a], _ => clean a b c d
  | 0, _, _ => false
  | k+1, w, l => scan (fun a t => check k (a::w) (t.filter (near a))) l

def cover : ℕ → List ℕ → ℕ
  | 0, _ => full
  | _+1, [] => 0
  | k+1, a::l => (a &&& cover k l) ||| cover (k+1) l
termination_by structural _ l => l

def bundle (pool : List ℕ) (x n : ℕ) (l : List ℕ) :=
  l.length == n && distinct l && l.all fun a => a.testBit x && pool.contains a

def witness (pool : List ℕ) (x : ℕ) (l m : List ℕ) : Bool :=
  bundle pool x 6 l &&
  (cover 3 l == 2^x ||
   (bundle pool x 3 m && cover 2 m == 2^x && (cover 1 m &&& cover 3 l) == 2^x))

def crossB (a b : ℕ) : Bool :=
  let s := (2:ℕ)^80 - 1
  let i := (a &&& b) &&& s
  i != 0 && i != (a &&& s) && i != (b &&& s) && ((a ||| b) &&& s) != s

def clique (pool k : List ℕ) :=
  k.length == 13 && distinct k &&
    k.all fun a => pool.contains a && k.all fun b => a == b || crossB a b


def checkPoints (pool : List ℕ) : ℕ → List (List ℕ × List ℕ) → Bool
  | x, [] => x == 171
  | x, (l,m)::v => witness pool x l m && checkPoints pool (x+1) v


variable {a b c d i x y z : ℕ} {l m : List ℕ}

lemma mem_cut : i ∈ cut a ↔ i ∈ D ∧ a.testBit i = true :=
  mem_filter

lemma cut_inj (ha : a < 2^171) (hb : b < 2^171) (e : cut a = cut b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 171
  · have h : i ∈ D := mem_range.mpr hi
    have k : i ∈ cut a ↔ i ∈ cut b := by rw [e]
    simp only [mem_cut,h,true_and] at k
    exact Bool.eq_iff_iff.mpr k
  · have h := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (ha.trans_le h),Nat.testBit_lt_two_pow (hb.trans_le h)]

lemma onlyRows (h : basic l = true) {a : ℕ} (ha : a ∈ l) :
    a < 2^171 ∧ size a 80 % 2 = 0 := by
  simp only [basic, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h.2 a ha

lemma isNodup (h : distinct l = true) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [distinct,Bool.and_eq_true] at h
    exact List.nodup_cons.mpr ⟨by simpa using h.1, ih h.2⟩

lemma fromList (h : basic l = true) (hm : ∀ a ∈ m, a ∈ l) (nd : m.Nodup) :
    (fam m).card = m.length := by
  unfold fam
  rw [card_image_of_injOn,List.toFinset_card_of_nodup nd]
  intro a ha b hb e
  exact cut_inj (onlyRows h (hm a (List.mem_toFinset.mp ha))).1
    (onlyRows h (hm b (List.mem_toFinset.mp hb))).1 e

lemma size_eq (a n : ℕ) : size a n = ((range n).filter (fun i => a.testBit i)).card := by
  induction n with
  | zero => simp [size]
  | succ n ih =>
    rw [size,ih,range_add_one,filter_insert]
    have hn : n ∉ (range n).filter (fun i => a.testBit i) := by simp
    cases a.testBit n <;> simp [hn]

lemma parity (h : basic l = true) (U) (hu : U ∈ fam l) :
    Even (U ∩ S).card := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  have e : cut a ∩ S = (range 80).filter (fun i => a.testBit i) := by
    ext x
    simp only [mem_inter, mem_cut, S, D, mem_range,mem_filter]
    exact ⟨fun g => ⟨g.2,g.1.2⟩, fun g => ⟨⟨by omega,g.2⟩,g.1⟩⟩
  rw [e,← size_eq,Nat.even_iff]
  exact (onlyRows h (List.mem_toFinset.mp ha)).2


lemma inSmall {i : ℕ} (hi : i ∈ S) : i ∈ D := by
  simp only [D,S,mem_range] at *
  omega

lemma missing {a n : ℕ} (h : (a &&& (2^n-1)) ≠ (2^n-1 : ℕ)) :
    ∃ i ∈ range n, a.testBit i = false := by
  by_contra! he
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < n
  · have : a.testBit i = true := by simpa using he i (mem_range.mpr hi)
    simp [hi,this]
  · simp [hi]

def Cross (A B : Finset ℕ) :=
  (S ∩ A ∩ B).Nonempty ∧ ((S ∩ A) \ B).Nonempty ∧
  ((S ∩ B) \ A).Nonempty ∧ (S \ (A ∪ B)).Nonempty

lemma cross_ok (h : crossB a b = true) : Cross (cut a) (cut b) := by
  simp only [crossB, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨i0,i1⟩,i2⟩,i3⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · by_contra hn
    apply i0
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.zero_testBit]
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp
    apply Nat.le_of_not_lt
    intro hi
    have hx : i ∈ S := mem_range.mpr hi
    exact hn ⟨i,mem_inter.mpr ⟨mem_inter.mpr ⟨hx,mem_cut.mpr ⟨inSmall hx,ha⟩⟩,
      mem_cut.mpr ⟨inSmall hx,hb⟩⟩⟩
  · by_contra hn
    apply i1
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one]
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp
    apply Nat.le_of_not_lt
    intro hi
    have hx : i ∈ S := mem_range.mpr hi
    exact hn ⟨i,mem_sdiff.mpr ⟨mem_inter.mpr ⟨hx,mem_cut.mpr ⟨inSmall hx,ha⟩⟩,
      by simp [mem_cut,hb]⟩⟩
  · by_contra hn
    apply i2
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one]
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp
    apply Nat.le_of_not_lt
    intro hi
    have hx : i ∈ S := mem_range.mpr hi
    exact hn ⟨i,mem_sdiff.mpr ⟨mem_inter.mpr ⟨hx,mem_cut.mpr ⟨inSmall hx,hb⟩⟩,
      by simp [mem_cut,ha]⟩⟩
  · obtain ⟨i,hi,h⟩ := missing i3
    rw [Nat.testBit_or,Bool.or_eq_false_iff] at h
    exact ⟨i,mem_sdiff.mpr ⟨hi,by simp [mem_cut,h.1,h.2]⟩⟩


lemma clique_ok (h : basic l = true) (g : clique l m = true) :
    ∃ K ∈ (fam l).powersetCard 13, ∀ U ∈ K, ∀ V ∈ K, U ≠ V → Cross U V := by
  simp only [clique,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_iff_mem,beq_iff_eq] at g
  have sub : ∀ a ∈ m, a ∈ l := fun a ha => (g.2 a ha).1
  refine ⟨fam m, mem_powersetCard.mpr ⟨?_,(fromList h sub (isNodup g.1.2)).trans g.1.1⟩,?_⟩
  · apply image_mono
    intro a ha
    exact List.mem_toFinset.mpr (sub _ (List.mem_toFinset.mp ha))
  · intro U hu V hv ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    exact cross_ok (((g.2 a (List.mem_toFinset.mp ha)).2 b
      (List.mem_toFinset.mp hb)).resolve_left fun e => ne (congrArg cut e))

def hits (l : List ℕ) (i : ℕ) := (l.filter (fun a => a.testBit i)).length

lemma cover_ok (hi : i ∈ D) (l : List ℕ) (k : ℕ) :
    (cover k l).testBit i = true ↔ k ≤ hits l i := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => rw [cover, full, Nat.testBit_two_pow_sub_one]; simp [show i < 171 from mem_range.mp hi]
    | succ => simp [cover,hits]
  | cons a l ih =>
    cases k with
    | zero => rw [cover, full, Nat.testBit_two_pow_sub_one]; simp [show i < 171 from mem_range.mp hi]
    | succ k =>
      rw [cover,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,ih,ih]
      cases e : a.testBit i <;> simp [hits,e]; omega

lemma low (hi : i ∈ D) (hx : x ≠ i) {k : ℕ} (h : cover k l = 2^x) :
    hits l i < k := by
  by_contra! bad
  have z := (cover_ok hi l k).mpr bad
  rw [h,Nat.testBit_two_pow] at z
  simp [hx] at z

lemma witnesses (pool : List ℕ) (v : List (List ℕ × List ℕ)) (k : ℕ)
    (h : checkPoints pool k v = true) (hi : i ∈ D) (hk : k ≤ i) :
    ∃ r t, witness pool i r t = true := by
  induction v generalizing k with
  | nil =>
    simp [checkPoints] at h
    have : i < 171 := mem_range.mp hi
    omega
  | cons p v ih =>
    obtain ⟨r,t⟩ := p
    rw [checkPoints,Bool.and_eq_true] at h
    rcases hk.eq_or_lt with rfl|ht
    · exact ⟨r,t,h.1⟩
    · exact ih _ h.2 ht


abbrev iso (x y z : ℕ) (U : Finset ℕ) := (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)

lemma hit_bound (l : List ℕ) (i : ℕ) :
    ((fam l).filter (fun U => i ∈ U)).card ≤ hits l i := by
  have s : ((fam l).filter (fun U => i ∈ U)) ⊆ fam (l.filter (fun a => a.testBit i)) := by
    intro U hu
    obtain ⟨hu,hi⟩ := mem_filter.mp hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨a,List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_toFinset.mp ha,(mem_cut.mp hi).2⟩),rfl⟩
  exact (card_le_card s).trans (card_image_le.trans (List.toFinset_card_le _))

lemma bundle_ok (h : basic l = true) (hx : x ∈ D) {n : ℕ} (g : bundle l x n m = true)
    (hn : hits m y + hits m z + 2 ≤ n) :
    2 ≤ ((fam l).filter (iso x y z)).card := by
  simp only [bundle,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,List.contains_iff_mem] at g
  have sub : ∀ a ∈ m, a ∈ l := fun a ha => (g.2 a ha).2
  have sz := (fromList h sub (isNodup g.1.2)).trans g.1.1
  have inc : fam m ⊆ ((fam l).filter (iso x y z)) ∪
      ((fam m).filter (fun U => y ∈ U) ∪ (fam m).filter (fun U => z ∈ U)) := by
    intro U hu
    by_cases hy : y ∈ U
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hu,hy⟩))
    by_cases hz : z ∈ U
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hu,hz⟩))
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    have hh := g.2 a (List.mem_toFinset.mp ha)
    have ha' := mem_cut.mpr ⟨hx,hh.1⟩
    exact mem_union_left _ (mem_filter.mpr
      ⟨mem_image.mpr ⟨a,List.mem_toFinset.mpr hh.2,rfl⟩,by simp [iso,ha',hy,hz]⟩)
  have hh := (card_le_card inc).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add (hit_bound m y) (hit_bound m z))) _))
  omega

lemma special {r t : List ℕ} (h : (cover 1 t &&& cover 3 r) = 2^x)
    (hy : y ∈ D) (ne : x ≠ y) (large : 3 ≤ hits r y) : hits t y = 0 := by
  by_contra! bad
  have a := (cover_ok hy t 1).mpr (by omega)
  have b := (cover_ok hy r 3).mpr large
  have u := congrArg (fun v : ℕ => v.testBit y) h
  rw [Nat.testBit_and,Nat.testBit_two_pow,a,b] at u
  simp [ne] at u

lemma separate (h : basic l = true) {v : List (List ℕ × List ℕ)}
    (tests : checkPoints l 0 v = true)
    (x : ℕ) (hx : x ∈ D) (y : ℕ) (hy : y ∈ D) (z : ℕ) (hz : z ∈ D)
    (xy : x ≠ y) (xz : x ≠ z) (_ : y ≠ z) :
    2 ≤ ((fam l).filter (iso x y z)).card := by
  obtain ⟨r,t,g⟩ := witnesses l v 0 tests hx (Nat.zero_le _)
  simp only [witness,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at g
  by_cases ha : hits r y + hits r z + 2 ≤ 6
  · exact bundle_ok h hx g.1 ha
  rcases g.2 with hh|⟨⟨ht,ht2⟩,hc⟩
  · have := low hy xy hh
    have := low hz xz hh
    omega
  · apply bundle_ok h hx ht
    have h1 := low hy xy ht2
    have h2 := low hz xz ht2
    have h3 := special hc hy xy
    have h4 := special hc hz xz
    omega


variable {w : ℕ → ℝ}

def Half (w : ℕ → ℝ) (U : Finset ℕ) := 2 * (∑ x ∈ U, w x) = ∑ x ∈ D, w x

lemma sum_bits (w : ℕ → ℝ) (a : ℕ) :
    (∑ x ∈ cut a, w x) = ∑ x ∈ D, if a.testBit x then w x else 0 := by
  simp only [cut,sum_filter]

lemma comparable (pos : ∀ x ∈ D, 0 < w x)
    (ha : Half w (cut a)) (hb : Half w (cut b))
    (h : a &&& b = a) : cut a = cut b := by
  have sub : cut a ⊆ cut b := by
    intro i hi
    obtain ⟨hi,hx⟩ := mem_cut.mp hi
    have he := congrArg (fun n : ℕ => n.testBit i) h
    rw [Nat.testBit_and,hx] at he
    exact mem_cut.mpr ⟨hi,by simpa using he⟩
  by_contra ne
  have lt : (∑ i ∈ cut a, w i) < ∑ i ∈ cut b, w i := by
    obtain ⟨i,hi,hi'⟩ := not_subset.mp (show ¬ cut b ⊆ cut a from fun t => ne (Subset.antisymm sub t))
    exact sum_lt_sum_of_subset sub hi hi' (pos i (mem_cut.mp hi).1)
      (fun j hj _ => (pos j (mem_cut.mp hj).1).le)
  unfold Half at ha hb
  linarith

set_option maxRecDepth 4000 in
lemma meet_half (pos : ∀ x ∈ D, 0 < w x) (ha : Half w (cut a)) (hb : Half w (cut b))
    (ne : cut a ≠ cut b) : near a b = true := by
  have ha' : a &&& b ≠ a := fun h => ne (comparable pos ha hb h)
  have hb' : a &&& b ≠ b := by
    intro h
    exact ne (comparable pos hb ha (by rw [Nat.and_comm]; exact h)).symm
  simp only [near,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  refine ⟨⟨?_,ha'⟩,hb'⟩
  by_contra! bad
  obtain ⟨eq,ne⟩ := bad
  obtain ⟨j,hj,hj0⟩ := missing ne
  have lt : (∑ i ∈ D, ((if a.testBit i then w i else 0) +
      (if b.testBit i then w i else 0))) < ∑ i ∈ D, w i := by
    refine Finset.sum_lt_sum (s:=D) (g:=w) (f:=fun i =>
      (if a.testBit i then w i else 0) + (if b.testBit i then w i else 0)) ?_ ?_
    · intro i hi
      have h := congrArg (fun n : ℕ => n.testBit i) eq
      rw [Nat.testBit_and,Nat.zero_testBit] at h
      have := pos i hi
      cases ea : a.testBit i <;> cases eb : b.testBit i <;> simp [ea,eb] at h ⊢; linarith
    · refine ⟨j,hj,?_⟩
      rw [Nat.testBit_or,Bool.or_eq_false_iff] at hj0
      simpa [hj0.1,hj0.2] using pos j hj
  rw [sum_add_distrib,← sum_bits,← sum_bits] at lt
  unfold Half at ha hb
  linarith


def side (b : Bool) (x : ℝ) : ℝ := if b then x else 0

lemma atMostTwo (a b c d : Bool) (u : ℝ) (hu : 0 < u)
    (e : (b && c && d) = false)
    (g : (a && ((b && c) || (b && d) || (c && d))) = false) :
    side a u + side b u + side c u + side d u ≤ 2*u := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [side] at e g ⊢ <;> linarith

lemma weighted (w : ℕ → ℝ) (a : ℕ) :
    (∑ x ∈ D, side (a.testBit x) (w x)) = ∑ x ∈ cut a, w x :=
  (sum_bits w a).symm

lemma flip_half (ha : Half w (cut a)) (f : Bool) :
    2 * (∑ x ∈ D, side (a.testBit x ^^ f) (w x)) = ∑ x ∈ D, w x := by
  unfold Half at ha
  cases f with
  | false => simpa [weighted] using ha
  | true =>
    have e : (∑ x ∈ D, side (a.testBit x ^^ true) (w x)) =
        ∑ x ∈ D, (w x - side (a.testBit x) (w x)) := by
      refine sum_congr rfl fun i _ => ?_
      cases a.testBit i <;> simp [side]
    rw [e,sum_sub_distrib,weighted]
    linarith

-- Complementing the first row, when needed, preserves the half-mass equation.
-- The last three rows never meet at a point. Wherever two of them meet,
-- the selected side of the first avoids that point.
lemma direction (h : (a &&& b) = 0 ∨ (a &&& b) = b) :
    ∃ f : Bool, ∀ i : ℕ, ((a.testBit i ^^ f) && b.testBit i) = false := by
  rcases h with h|h
  · refine ⟨false,fun i => ?_⟩
    have he := congrArg (fun n : ℕ => n.testBit i) h
    rw [Nat.testBit_and,Nat.zero_testBit] at he
    simpa using he
  · refine ⟨true,fun i => ?_⟩
    have he := congrArg (fun n : ℕ => n.testBit i) h
    rw [Nat.testBit_and] at he
    cases ea : a.testBit i <;> cases eb : b.testBit i <;> simp [ea,eb] at he ⊢

set_option maxRecDepth 4096 in
lemma impossible (pos : ∀ x ∈ D, 0 < w x)
    (ha : Half w (cut a)) (hb : Half w (cut b))
    (hc : Half w (cut c)) (hd : Half w (cut d))
    (e : clean a b c d = true) : False := by
  simp only [clean,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at e
  obtain ⟨j,hj,hj'⟩ := missing e.1.1
  obtain ⟨f,hf⟩ := direction e.2
  let L := fun i => side (a.testBit i ^^ f) (w i) + side (b.testBit i) (w i) +
    side (c.testBit i) (w i) + side (d.testBit i) (w i)
  have lt : (∑ i ∈ D, L i) < ∑ i ∈ D, 2*w i := by
    refine Finset.sum_lt_sum (s:=D) (f:=L) (g:=fun i => 2*w i) ?_ ?_
    · intro i hi
      have h0 := congrArg (fun n : ℕ => n.testBit i) e.1.2
      rw [Nat.testBit_and,Nat.testBit_and,Nat.zero_testBit] at h0
      have h1 := hf i
      simp only [Nat.testBit_or,Nat.testBit_and] at h1
      exact atMostTwo _ _ _ _ (w i) (pos i hi) h0 h1
    · refine ⟨j,hj,?_⟩
      simp only [Nat.testBit_or,Bool.or_eq_false_iff] at hj'
      have hjp := pos j hj
      cases f <;> simp [L,side,hj'.1.1.1,hj'.1.1.2,hj'.1.2,hj'.2] <;> linarith
  unfold L at lt
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,weighted,weighted,weighted,← mul_sum] at lt
  have he := flip_half ha f
  unfold Half at hb hc hd
  linarith


noncomputable def balanced (w : ℕ → ℝ) (l : List ℕ) := (fam l).filter (Half w)

lemma following (pos : ∀ x ∈ D, 0 < w x) (ha : Half w (cut a)) (l : List ℕ) :
    balanced w (a::l) ⊆ insert (cut a) (balanced w (l.filter (near a))) := by
  intro U hU
  obtain ⟨hu,h⟩ := mem_filter.mp hU
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
  by_cases e : cut a = cut b
  · exact mem_insert.mpr (Or.inl e.symm)
  have hbl := (List.mem_cons.mp (List.mem_toFinset.mp hb)).resolve_left
    (fun eq => e (congrArg cut eq.symm))
  have hba := meet_half pos ha h e
  exact mem_insert.mpr (Or.inr (mem_filter.mpr
    ⟨mem_image.mpr ⟨b,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hbl,hba⟩),rfl⟩,h⟩))

lemma skip (ha : ¬Half w (cut a)) (l : List ℕ) :
    balanced w (a::l) ⊆ balanced w l := by
  intro U hU
  obtain ⟨hu,h⟩ := mem_filter.mp hU
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
  have hbl := (List.mem_cons.mp (List.mem_toFinset.mp hb)).resolve_left
    (fun eq => ha (eq ▸ h))
  exact mem_filter.mpr ⟨mem_image.mpr ⟨b,List.mem_toFinset.mpr hbl,rfl⟩,h⟩

-- Visit only mutually intersecting, incomparable candidates, in list order.
lemma cap (pos : ∀ x ∈ D, 0 < w x) (k : ℕ) (m l : List ℕ)
    (h : check k m l = true) (ok : ∀ a ∈ m, Half w (cut a)) :
    (balanced w l).card < k := by
  induction k generalizing m l with
  | zero =>
    cases m with
    | nil => simp [check] at h
    | cons d m =>
      cases m with
      | nil => simp [check] at h
      | cons c m =>
        cases m with
        | nil => simp [check] at h
        | cons b m =>
          cases m with
          | nil => simp [check] at h
          | cons a m =>
            cases m with
            | cons => simp [check] at h
            | nil =>
              rw [check] at h
              exact (impossible pos (ok a (by simp)) (ok b (by simp))
                (ok c (by simp)) (ok d (by simp)) h).elim
  | succ k ih =>
    rw [check] at h
    induction l with
    | nil => simp [balanced, fam]
    | cons a l rest =>
      rw [scan,Bool.and_eq_true] at h
      by_cases ha : Half w (cut a)
      · have sub := following pos ha l
        have hs : ∀ b ∈ a::m, Half w (cut b) := by
          intro b hb
          rcases List.mem_cons.mp hb with rfl|hb
          · exact ha
          · exact ok b hb
        have small := ih (a::m) _ h.1 hs
        exact lt_of_le_of_lt ((card_le_card sub).trans (card_insert_le _ _))
          (Nat.succ_lt_succ small)
      · exact lt_of_le_of_lt (card_le_card (skip ha l)) (rest h.2)

lemma noFour (h : check 4 [] l = true) :
    ¬ ∃ W ∈ (fam l).powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
      ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ D, m x := by
  rintro ⟨W,hw,h4,w,pos,bal⟩
  have hle : W ⊆ balanced w l :=
    fun U hu => mem_filter.mpr ⟨mem_powerset.mp hw hu,bal U hu⟩
  have hlt := (card_le_card hle).trans_lt (cap pos 4 [] l h (by simp))
  omega


lemma assemble (l k : List ℕ) (v : List (List ℕ × List ℕ))
    (hs : basic l = true) (hc : clique l k = true)
    (ht : checkPoints l 0 v = true) (hn : check 4 [] l = true) :
    ∃ H : Finset (Finset ℕ), H ⊆ D.powerset ∧ H.card = 175 ∧
      (∀ U ∈ H, Even (U ∩ S).card) ∧
      (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
        2 ≤ (H.filter (iso x y z)).card) ∧
      (¬ ∃ W ∈ H.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
        ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ D, m x) ∧
      ∃ K ∈ H.powersetCard 13, ∀ U ∈ K, ∀ V ∈ K, U ≠ V → Cross U V := by
  refine ⟨fam l,?_,?_,parity hs,separate hs ht,noFour hn,clique_ok hs hc⟩
  · intro U hu
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    exact mem_powerset.mpr (filter_subset _ _)
  · have h := hs
    simp only [basic,Bool.and_eq_true,beq_iff_eq] at h
    exact (fromList hs (m:=l) (fun _ u => u) (isNodup h.1.2)).trans h.1.1


/- The 13 principal rows are the stars of the complete graph on 13 vertices.
Points 0 to 77 are its edges in lexicographic order. The translates of
{0,1,3,9} modulo 13 form lines of four vertices each. Their six edges form
the basis of the first block of rows. Points 78 and 79 distinguish two
further subfamilies on three of the lines. Each star is split into three
groups meeting each of its lines once. The remaining 91 points encode
incidences with an auxiliary graph on another 13 vertices. They were
allocated by a finite constraint search using OR-Tools CP-SAT.
The entries below are the resulting sets themselves, with bit i denoting
membership of i. None of the search procedure is needed for the proof.
-/

def pool : List ℕ :=
  [41870681867225756690834633645590323461,
   14621507953634981296306588909843259653,
   27249173913590775394528044735747063808,
   302231454903657293684741,
   604462909807589465260032,
   2679723639502390399774075174263754608640,
   1105917692493050006255967614891826630656,
   1573805947009340393518107559371927977984,
   171502312928152985585540838175527078461440,
   76223250190290215815795948094631979253760,
   95279062737862769769744890080895099207680,
   5400961727769135292997380746128003380019200,
   2090694862362245920425672565031762218975232,
   3310266865406889372571708181096241161043968,
   302231454912496336371712,
   604467521493333014740992,
   351236736876857314479187562796485483765432408,
   211857079386040919844589323592433224353054808,
   139379657490816394634598239204052259412377600,
   5352178847647349553968572385729466637121585152,
   3568119231764899702645714923917597716643151872,
   1784059615882449851322857461811868920478433280,
   39962935395766876669632007163753183833543933952,
   11417981541647679048466287774763281105889001472,
   28544953854119197621165719388989902727654932480,
   319703483166135013357056057793099581848629018624,
   636412671298893774848,
   319703483166135013357056057156686910549735243776,
   365375409332725729550921219099543633578130669568,
   10920472878664147533824,
   365375409332725729550921208179070754913983135744,
   5115255730658160213712897013676785788250115538944,
   1461501637330902918203684931886078239110284181504,
   3653754093327257295509212081790707549139831357440,
   40922045845265281709703175353838315177837093455392,
   11692013098647223345629478699512654784718442595872,
   29230032746618058364073696654325660393118650859520,
   327376366762122253677625402679784484783642057506816,
   187072209578355573530071658739021314896672533381120,
   140304157183766680147553743940763169886969524125696,
   2619010934096978029421003221136634719175842384054402,
   748288838313422294120286635259792454016248729045122,
   1870722095783555735300716585876842265159593655009280,
   302231454903657562112130,
   606824093048749409959936,
   8462480737302404222947327,
   1208925819614629174706219,
   43,
   2417851639229258349413012,
   660,
   4835703278458516698828096,
   3392,
   67699845898419233791930369,
   9671406556917033397817345,
   167937,
   19342813113834066797486080,
   2187264,
   38685626227668133596626944,
   6029312,
   541598767187353878849916930,
   77371252455336267256696834,
   75501570,
   154742504910672534815375360,
   452984832,
   309485009821345076777844736,
   8053063680,
   4332790137498835351611908100,
   618970019642690214767362052,
   77317799940,
   1237940039285380463877693440,
   188978569216,
   2475880078570764672966852608,
   4123168604160,
   34662321099991769207642537992,
   4951760157141556292558536712,
   35192962039816,
   9903520314283125762093481984,
   83562900488192,
   19807040628567087152990519296,
   1002754604531712,
   277298568800068175280832806928,
   39614081257141175996060303376,
   9007199288328208,
   79228162514283482307186655232,
   19144713642704896,
   158456325028643516977585848320,
   114841790497947648,
   2218388550408481844198436306976,
   316912650057057350408602714144,
   34426912800,
   633825300115412872137034170368,
   1298171388682567680,
   1267650600236011621652799422464,
   7782220156096217088,
   17747108403481282538745272336448,
   2535301200456458803062260236352,
   68853825600,
   5070602400996072087098767704064,
   83154481111954882560,
   10141204802028751648584244396032,
   202916436610618753024,
   141976867229998427686655764988032,
   20282409603651670459269062590592,
   35321811304576,
   40564819207607716628710605979648,
   304375780816103407616,
   81129638418739040598676096417792,
   4132358902887091273728,
   1135814937837864289308982368534784,
   162259276829213372469146546077952,
   9077568535789824,
   324518553663444817631957322563584,
   5018090848801301987328,
   649037107345206099207878499893248,
   28352645641566458740736,
   9086519502554635872375807266521600,
   1298074214633706925147572348649984,
   18014948266344960,
   2596148429272174227157770909515776,
   4760412892522744905728,
   5192296858648754720070464008355840,
   113927091539967679135744,
   72692156019687182912458868828144640,
   10384593717069655257342469784732672,
   281477126292480,
   20769187434140567198563106291712000,
   1256684441120974831616,
   41538374868476960456553292751699968,
   198339428309322117939200,
   581537248156148770894027600663939072,
   83076749736557242128547734332901376,
   72059793065379840,
   166153499473133521153422905040699392,
   19037040447022505656320,
   332306998946458007612056961290338304,
   229039386105196220252160,
   18197410806286218650785647248142843645555376128,
   12131605389341569969625908958265674339624943616,
   6065805416944648681159738289877169305930432512,
   68508079815994707822832243205125932846464106496,
   22835968530474282279216607273447549269314633728,
   45672111285520425543615635931678383577149472768,
   19823044271129213278598097444210046765386891788288,
   7307508556892363624970790541532372214925894877184,
   12515535714236849653627306902677674550460996911104,
   26857951393420174327051710191458364352877289275392,
   365376846706711256618152401112495490720545636352,
   26492574546713463070433557790345868862156743639040,
   1170114753963283036225093338805029966778686655954944,
   748471531593274967164571570578896728082360129552384,
   421643222370008069060521768226133238696326526402560,
   1777277347739414519109554426229514681513223728922624,
   1683649886553734376089457309997825719199763275972608,
   93627461185680143020097116231688962313460452950016,
   2928780039301757426881394462242302295394605858816,
   2923025749972024771253836556330172231662822227968,
   5754289329732655627557905912130063731783630848,
   1907073316032721174553698360788489719060438712320,
   22927955018701152729751668442225737279628902400,
   1884145361014020021823946692346263981780809809920,
   473529831006352637869633993261239183145816515674112,
   93538959285243764739532367200542440512818174230528,
   379990871721108873130101626060696742632998341443584,
   1543347897817916003324906005059284566686711488184320,
   1432828324188127978251432457210100083117260800,
   1543346464989591815196927753626827356586628370923520,
   222148427294277286450859880996756047701380469620736,
   210456235778715552448873806732399664775903437651968,
   11692191515561734001986074264356382925477031968768,
   748288894175628660540886922781592356167674660651008,
   11238851498055400466525167386986667709562880,
   748288882936777162485486456256424969181006951088128,
   62307799986905474335378736582492160,
   20769266662301824778459578860830720,
   41538533324603649556919157721661440]

def mainRows : List ℕ := [8462480737302404222947327, 67699845898419233791930369, 541598767187353878849916930, 4332790137498835351611908100, 34662321099991769207642537992, 277298568800068175280832806928, 2218388550408481844198436306976, 17747108403481282538745272336448, 141976867229998427686655764988032, 1135814937837864289308982368534784, 9086519502554635872375807266521600, 72692156019687182912458868828144640, 581537248156148770894027600663939072]

def proofRows : List (List ℕ × List ℕ) :=
  [([41870681867225756690834633645590323461, 14621507953634981296306588909843259653, 1208925819614629174706219, 43, 9671406556917033397817345, 167937], []),
   ([2619010934096978029421003221136634719175842384054402, 748288838313422294120286635259792454016248729045122, 1208925819614629174706219, 43, 77371252455336267256696834, 75501570], []),
   ([41870681867225756690834633645590323461, 14621507953634981296306588909843259653, 2417851639229258349413012, 660, 618970019642690214767362052, 77317799940], []),
   ([351236736876857314479187562796485483765432408, 211857079386040919844589323592433224353054808, 1208925819614629174706219, 43, 4951760157141556292558536712, 35192962039816], []),
   ([351236736876857314479187562796485483765432408, 211857079386040919844589323592433224353054808, 2417851639229258349413012, 660, 39614081257141175996060303376, 9007199288328208], []),
   ([40922045845265281709703175353838315177837093455392, 11692013098647223345629478699512654784718442595872, 1208925819614629174706219, 43, 316912650057057350408602714144, 34426912800], []),
   ([351236736876857314479187562796485483765432408, 211857079386040919844589323592433224353054808, 4835703278458516698828096, 3392, 2535301200456458803062260236352, 68853825600], []),
   ([2619010934096978029421003221136634719175842384054402, 748288838313422294120286635259792454016248729045122, 2417851639229258349413012, 660, 20282409603651670459269062590592, 35321811304576], []),
   ([41870681867225756690834633645590323461, 14621507953634981296306588909843259653, 4835703278458516698828096, 3392, 162259276829213372469146546077952, 9077568535789824], []),
   ([40922045845265281709703175353838315177837093455392, 11692013098647223345629478699512654784718442595872, 2417851639229258349413012, 660, 1298074214633706925147572348649984, 18014948266344960], []),
   ([40922045845265281709703175353838315177837093455392, 11692013098647223345629478699512654784718442595872, 4835703278458516698828096, 3392, 10384593717069655257342469784732672, 281477126292480], []),
   ([2619010934096978029421003221136634719175842384054402, 748288838313422294120286635259792454016248729045122, 4835703278458516698828096, 3392, 83076749736557242128547734332901376, 72059793065379840], []),
   ([2679723639502390399774075174263754608640, 1105917692493050006255967614891826630656, 9671406556917033397817345, 167937, 77371252455336267256696834, 75501570], []),
   ([41870681867225756690834633645590323461, 14621507953634981296306588909843259653, 19342813113834066797486080, 2187264, 1237940039285380463877693440, 188978569216], []),
   ([2679723639502390399774075174263754608640, 1105917692493050006255967614891826630656, 19342813113834066797486080, 2187264, 4951760157141556292558536712, 35192962039816], []),
   ([5352178847647349553968572385729466637121585152, 3568119231764899702645714923917597716643151872, 9671406556917033397817345, 167937, 39614081257141175996060303376, 9007199288328208], []),
   ([5352178847647349553968572385729466637121585152, 3568119231764899702645714923917597716643151872, 19342813113834066797486080, 2187264, 316912650057057350408602714144, 34426912800], []),
   ([327376366762122253677625402679784484783642057506816, 187072209578355573530071658739021314896672533381120, 9671406556917033397817345, 167937, 2535301200456458803062260236352, 68853825600], []),
   ([5352178847647349553968572385729466637121585152, 3568119231764899702645714923917597716643151872, 38685626227668133596626944, 6029312, 20282409603651670459269062590592, 35321811304576], []),
   ([41870681867225756690834633645590323461, 14621507953634981296306588909843259653, 38685626227668133596626944, 6029312, 324518553663444817631957322563584, 5018090848801301987328], []),
   ([2679723639502390399774075174263754608640, 1105917692493050006255967614891826630656, 38685626227668133596626944, 6029312, 1298074214633706925147572348649984, 18014948266344960], []),
   ([327376366762122253677625402679784484783642057506816, 187072209578355573530071658739021314896672533381120, 19342813113834066797486080, 2187264, 10384593717069655257342469784732672, 281477126292480], []),
   ([327376366762122253677625402679784484783642057506816, 187072209578355573530071658739021314896672533381120, 38685626227668133596626944, 6029312, 83076749736557242128547734332901376, 72059793065379840], []),
   ([171502312928152985585540838175527078461440, 76223250190290215815795948094631979253760, 77371252455336267256696834, 75501570, 618970019642690214767362052, 77317799940], []),
   ([2679723639502390399774075174263754608640, 1105917692493050006255967614891826630656, 154742504910672534815375360, 452984832, 9903520314283125762093481984, 83562900488192], []),
   ([171502312928152985585540838175527078461440, 76223250190290215815795948094631979253760, 154742504910672534815375360, 452984832, 39614081257141175996060303376, 9007199288328208], []),
   ([39962935395766876669632007163753183833543933952, 11417981541647679048466287774763281105889001472, 77371252455336267256696834, 75501570, 316912650057057350408602714144, 34426912800], []),
   ([39962935395766876669632007163753183833543933952, 11417981541647679048466287774763281105889001472, 154742504910672534815375360, 452984832, 2535301200456458803062260236352, 68853825600], []),
   ([2619010934096978029421003221136634719175842384054402, 748288838313422294120286635259792454016248729045122, 154742504910672534815375360, 452984832, 40564819207607716628710605979648, 304375780816103407616], []),
   ([39962935395766876669632007163753183833543933952, 11417981541647679048466287774763281105889001472, 309485009821345076777844736, 8053063680, 162259276829213372469146546077952, 9077568535789824], []),
   ([2679723639502390399774075174263754608640, 1105917692493050006255967614891826630656, 309485009821345076777844736, 8053063680, 2596148429272174227157770909515776, 4760412892522744905728], []),
   ([171502312928152985585540838175527078461440, 76223250190290215815795948094631979253760, 309485009821345076777844736, 8053063680, 10384593717069655257342469784732672, 281477126292480], []),
   ([2619010934096978029421003221136634719175842384054402, 748288838313422294120286635259792454016248729045122, 309485009821345076777844736, 8053063680, 166153499473133521153422905040699392, 19037040447022505656320], []),
   ([5400961727769135292997380746128003380019200, 2090694862362245920425672565031762218975232, 618970019642690214767362052, 77317799940, 4951760157141556292558536712, 35192962039816], []),
   ([171502312928152985585540838175527078461440, 76223250190290215815795948094631979253760, 1237940039285380463877693440, 188978569216, 79228162514283482307186655232, 19144713642704896], []),
   ([5400961727769135292997380746128003380019200, 2090694862362245920425672565031762218975232, 1237940039285380463877693440, 188978569216, 316912650057057350408602714144, 34426912800], []),
   ([319703483166135013357056057793099581848629018624, 636412671298893774848, 618970019642690214767362052, 77317799940, 2535301200456458803062260236352, 68853825600], []),
   ([319703483166135013357056057793099581848629018624, 636412671298893774848, 1237940039285380463877693440, 188978569216, 20282409603651670459269062590592, 35321811304576], []),
   ([41870681867225756690834633645590323461, 14621507953634981296306588909843259653, 2475880078570764672966852608, 4123168604160, 649037107345206099207878499893248, 28352645641566458740736], []),
   ([319703483166135013357056057793099581848629018624, 636412671298893774848, 2475880078570764672966852608, 4123168604160, 1298074214633706925147572348649984, 18014948266344960], []),
   ([171502312928152985585540838175527078461440, 76223250190290215815795948094631979253760, 2475880078570764672966852608, 4123168604160, 20769187434140567198563106291712000, 1256684441120974831616], []),
   ([5400961727769135292997380746128003380019200, 2090694862362245920425672565031762218975232, 2475880078570764672966852608, 4123168604160, 83076749736557242128547734332901376, 72059793065379840], []),
   ([351236736876857314479187562796485483765432408, 211857079386040919844589323592433224353054808, 9903520314283125762093481984, 83562900488192, 79228162514283482307186655232, 19144713642704896], []),
   ([5400961727769135292997380746128003380019200, 2090694862362245920425672565031762218975232, 9903520314283125762093481984, 83562900488192, 633825300115412872137034170368, 1298171388682567680], []),
   ([351236736876857314479187562796485483765432408, 211857079386040919844589323592433224353054808, 19807040628567087152990519296, 1002754604531712, 5070602400996072087098767704064, 83154481111954882560], []),
   ([365375409332725729550921219099543633578130669568, 10920472878664147533824, 4951760157141556292558536712, 35192962039816, 20282409603651670459269062590592, 35321811304576], []),
   ([365375409332725729550921219099543633578130669568, 10920472878664147533824, 9903520314283125762093481984, 83562900488192, 162259276829213372469146546077952, 9077568535789824], []),
   ([2679723639502390399774075174263754608640, 1105917692493050006255967614891826630656, 19807040628567087152990519296, 1002754604531712, 5192296858648754720070464008355840, 113927091539967679135744], []),
   ([365375409332725729550921219099543633578130669568, 10920472878664147533824, 19807040628567087152990519296, 1002754604531712, 10384593717069655257342469784732672, 281477126292480], []),
   ([5400961727769135292997380746128003380019200, 2090694862362245920425672565031762218975232, 19807040628567087152990519296, 1002754604531712, 166153499473133521153422905040699392, 19037040447022505656320], []),
   ([5352178847647349553968572385729466637121585152, 3568119231764899702645714923917597716643151872, 79228162514283482307186655232, 19144713642704896, 633825300115412872137034170368, 1298171388682567680], []),
   ([351236736876857314479187562796485483765432408, 211857079386040919844589323592433224353054808, 158456325028643516977585848320, 114841790497947648, 10141204802028751648584244396032, 202916436610618753024], []),
   ([5352178847647349553968572385729466637121585152, 3568119231764899702645714923917597716643151872, 158456325028643516977585848320, 114841790497947648, 40564819207607716628710605979648, 304375780816103407616], []),
   ([5115255730658160213712897013676785788250115538944, 1461501637330902918203684931886078239110284181504, 39614081257141175996060303376, 9007199288328208, 162259276829213372469146546077952, 9077568535789824], []),
   ([5115255730658160213712897013676785788250115538944, 1461501637330902918203684931886078239110284181504, 79228162514283482307186655232, 19144713642704896, 1298074214633706925147572348649984, 18014948266344960], []),
   ([171502312928152985585540838175527078461440, 76223250190290215815795948094631979253760, 158456325028643516977585848320, 114841790497947648, 41538374868476960456553292751699968, 198339428309322117939200], []),
   ([5115255730658160213712897013676785788250115538944, 1461501637330902918203684931886078239110284181504, 158456325028643516977585848320, 114841790497947648, 83076749736557242128547734332901376, 72059793065379840], []),
   ([39962935395766876669632007163753183833543933952, 11417981541647679048466287774763281105889001472, 633825300115412872137034170368, 1298171388682567680, 5070602400996072087098767704064, 83154481111954882560], []),
   ([5352178847647349553968572385729466637121585152, 3568119231764899702645714923917597716643151872, 1267650600236011621652799422464, 7782220156096217088, 81129638418739040598676096417792, 4132358902887091273728], []),
   ([39962935395766876669632007163753183833543933952, 11417981541647679048466287774763281105889001472, 1267650600236011621652799422464, 7782220156096217088, 324518553663444817631957322563584, 5018090848801301987328], []),
   ([40922045845265281709703175353838315177837093455392, 11692013098647223345629478699512654784718442595872, 633825300115412872137034170368, 1298171388682567680, 2596148429272174227157770909515776, 4760412892522744905728], []),
   ([40922045845265281709703175353838315177837093455392, 11692013098647223345629478699512654784718442595872, 1267650600236011621652799422464, 7782220156096217088, 20769187434140567198563106291712000, 1256684441120974831616], []),
   ([5400961727769135292997380746128003380019200, 2090694862362245920425672565031762218975232, 1267650600236011621652799422464, 7782220156096217088, 332306998946458007612056961290338304, 229039386105196220252160], []),
   ([319703483166135013357056057793099581848629018624, 636412671298893774848, 5070602400996072087098767704064, 83154481111954882560, 40564819207607716628710605979648, 304375780816103407616], []),
   ([39962935395766876669632007163753183833543933952, 11417981541647679048466287774763281105889001472, 10141204802028751648584244396032, 202916436610618753024, 649037107345206099207878499893248, 28352645641566458740736], []),
   ([319703483166135013357056057793099581848629018624, 636412671298893774848, 10141204802028751648584244396032, 202916436610618753024, 2596148429272174227157770909515776, 4760412892522744905728], []),
   ([327376366762122253677625402679784484783642057506816, 187072209578355573530071658739021314896672533381120, 5070602400996072087098767704064, 83154481111954882560, 20769187434140567198563106291712000, 1256684441120974831616], []),
   ([327376366762122253677625402679784484783642057506816, 187072209578355573530071658739021314896672533381120, 10141204802028751648584244396032, 202916436610618753024, 166153499473133521153422905040699392, 19037040447022505656320], []),
   ([365375409332725729550921219099543633578130669568, 10920472878664147533824, 40564819207607716628710605979648, 304375780816103407616, 324518553663444817631957322563584, 5018090848801301987328], []),
   ([319703483166135013357056057793099581848629018624, 636412671298893774848, 81129638418739040598676096417792, 4132358902887091273728, 5192296858648754720070464008355840, 113927091539967679135744], []),
   ([365375409332725729550921219099543633578130669568, 10920472878664147533824, 81129638418739040598676096417792, 4132358902887091273728, 20769187434140567198563106291712000, 1256684441120974831616], []),
   ([2619010934096978029421003221136634719175842384054402, 748288838313422294120286635259792454016248729045122, 81129638418739040598676096417792, 4132358902887091273728, 332306998946458007612056961290338304, 229039386105196220252160], []),
   ([5115255730658160213712897013676785788250115538944, 1461501637330902918203684931886078239110284181504, 324518553663444817631957322563584, 5018090848801301987328, 2596148429272174227157770909515776, 4760412892522744905728], []),
   ([365375409332725729550921219099543633578130669568, 10920472878664147533824, 649037107345206099207878499893248, 28352645641566458740736, 41538374868476960456553292751699968, 198339428309322117939200], []),
   ([5115255730658160213712897013676785788250115538944, 1461501637330902918203684931886078239110284181504, 649037107345206099207878499893248, 28352645641566458740736, 166153499473133521153422905040699392, 19037040447022505656320], []),
   ([40922045845265281709703175353838315177837093455392, 11692013098647223345629478699512654784718442595872, 5192296858648754720070464008355840, 113927091539967679135744, 41538374868476960456553292751699968, 198339428309322117939200], []),
   ([5115255730658160213712897013676785788250115538944, 1461501637330902918203684931886078239110284181504, 5192296858648754720070464008355840, 113927091539967679135744, 332306998946458007612056961290338304, 229039386105196220252160], []),
   ([327376366762122253677625402679784484783642057506816, 187072209578355573530071658739021314896672533381120, 41538374868476960456553292751699968, 198339428309322117939200, 332306998946458007612056961290338304, 229039386105196220252160], []),
   ([41870681867225756690834633645590323461, 14621507953634981296306588909843259653, 5400961727769135292997380746128003380019200, 2090694862362245920425672565031762218975232, 2619010934096978029421003221136634719175842384054402, 748288838313422294120286635259792454016248729045122], [302231454903657293684741, 302231454912496336371712, 302231454903657562112130]),
   ([41870681867225756690834633645590323461, 14621507953634981296306588909843259653, 5400961727769135292997380746128003380019200, 2090694862362245920425672565031762218975232, 2619010934096978029421003221136634719175842384054402, 748288838313422294120286635259792454016248729045122], [604462909807589465260032, 604467521493333014740992, 606824093048749409959936]),
   ([8462480737302404222947327, 1208925819614629174706219, 18197410806286218650785647248142843645555376128, 12131605389341569969625908958265674339624943616, 2928780039301757426881394462242302295394605858816, 2923025749972024771253836556330172231662822227968], []),
   ([8462480737302404222947327, 2417851639229258349413012, 18197410806286218650785647248142843645555376128, 6065805416944648681159738289877169305930432512, 1907073316032721174553698360788489719060438712320, 22927955018701152729751668442225737279628902400], []),
   ([8462480737302404222947327, 4835703278458516698828096, 68508079815994707822832243205125932846464106496, 22835968530474282279216607273447549269314633728, 2928780039301757426881394462242302295394605858816, 5754289329732655627557905912130063731783630848], []),
   ([67699845898419233791930369, 9671406556917033397817345, 19823044271129213278598097444210046765386891788288, 7307508556892363624970790541532372214925894877184, 2928780039301757426881394462242302295394605858816, 2923025749972024771253836556330172231662822227968], []),
   ([67699845898419233791930369, 19342813113834066797486080, 19823044271129213278598097444210046765386891788288, 12515535714236849653627306902677674550460996911104, 1907073316032721174553698360788489719060438712320, 22927955018701152729751668442225737279628902400], []),
   ([67699845898419233791930369, 38685626227668133596626944, 26857951393420174327051710191458364352877289275392, 365376846706711256618152401112495490720545636352, 2928780039301757426881394462242302295394605858816, 5754289329732655627557905912130063731783630848], []),
   ([541598767187353878849916930, 77371252455336267256696834, 19823044271129213278598097444210046765386891788288, 7307508556892363624970790541532372214925894877184, 1170114753963283036225093338805029966778686655954944, 748471531593274967164571570578896728082360129552384], []),
   ([541598767187353878849916930, 154742504910672534815375360, 26857951393420174327051710191458364352877289275392, 365376846706711256618152401112495490720545636352, 1170114753963283036225093338805029966778686655954944, 421643222370008069060521768226133238696326526402560], []),
   ([541598767187353878849916930, 309485009821345076777844736, 26857951393420174327051710191458364352877289275392, 26492574546713463070433557790345868862156743639040, 1777277347739414519109554426229514681513223728922624, 1683649886553734376089457309997825719199763275972608], []),
   ([4332790137498835351611908100, 618970019642690214767362052, 1170114753963283036225093338805029966778686655954944, 748471531593274967164571570578896728082360129552384, 473529831006352637869633993261239183145816515674112, 93538959285243764739532367200542440512818174230528], []),
   ([4332790137498835351611908100, 1237940039285380463877693440, 1777277347739414519109554426229514681513223728922624, 1683649886553734376089457309997825719199763275972608, 473529831006352637869633993261239183145816515674112, 379990871721108873130101626060696742632998341443584], []),
   ([4332790137498835351611908100, 2475880078570764672966852608, 1777277347739414519109554426229514681513223728922624, 93627461185680143020097116231688962313460452950016, 1543347897817916003324906005059284566686711488184320, 1432828324188127978251432457210100083117260800], []),
   ([34662321099991769207642537992, 4951760157141556292558536712, 19823044271129213278598097444210046765386891788288, 7307508556892363624970790541532372214925894877184, 222148427294277286450859880996756047701380469620736, 210456235778715552448873806732399664775903437651968], []),
   ([34662321099991769207642537992, 9903520314283125762093481984, 19823044271129213278598097444210046765386891788288, 12515535714236849653627306902677674550460996911104, 748288894175628660540886922781592356167674660651008, 11238851498055400466525167386986667709562880], []),
   ([34662321099991769207642537992, 19807040628567087152990519296, 26857951393420174327051710191458364352877289275392, 365376846706711256618152401112495490720545636352, 748288894175628660540886922781592356167674660651008, 748288882936777162485486456256424969181006951088128], []),
   ([277298568800068175280832806928, 39614081257141175996060303376, 68508079815994707822832243205125932846464106496, 22835968530474282279216607273447549269314633728, 1777277347739414519109554426229514681513223728922624, 1683649886553734376089457309997825719199763275972608], []),
   ([277298568800068175280832806928, 79228162514283482307186655232, 68508079815994707822832243205125932846464106496, 45672111285520425543615635931678383577149472768, 62307799986905474335378736582492160, 20769266662301824778459578860830720], []),
   ([277298568800068175280832806928, 158456325028643516977585848320, 1777277347739414519109554426229514681513223728922624, 93627461185680143020097116231688962313460452950016, 62307799986905474335378736582492160, 41538533324603649556919157721661440], []),
   ([2218388550408481844198436306976, 316912650057057350408602714144, 18197410806286218650785647248142843645555376128, 12131605389341569969625908958265674339624943616, 222148427294277286450859880996756047701380469620736, 11692191515561734001986074264356382925477031968768], []),
   ([2218388550408481844198436306976, 633825300115412872137034170368, 18197410806286218650785647248142843645555376128, 6065805416944648681159738289877169305930432512, 748288894175628660540886922781592356167674660651008, 11238851498055400466525167386986667709562880], []),
   ([2218388550408481844198436306976, 1267650600236011621652799422464, 68508079815994707822832243205125932846464106496, 22835968530474282279216607273447549269314633728, 748288894175628660540886922781592356167674660651008, 748288882936777162485486456256424969181006951088128], []),
   ([17747108403481282538745272336448, 2535301200456458803062260236352, 19823044271129213278598097444210046765386891788288, 12515535714236849653627306902677674550460996911104, 473529831006352637869633993261239183145816515674112, 93538959285243764739532367200542440512818174230528], []),
   ([17747108403481282538745272336448, 5070602400996072087098767704064, 26857951393420174327051710191458364352877289275392, 365376846706711256618152401112495490720545636352, 473529831006352637869633993261239183145816515674112, 379990871721108873130101626060696742632998341443584], []),
   ([17747108403481282538745272336448, 10141204802028751648584244396032, 26857951393420174327051710191458364352877289275392, 26492574546713463070433557790345868862156743639040, 1543347897817916003324906005059284566686711488184320, 1432828324188127978251432457210100083117260800], []),
   ([141976867229998427686655764988032, 20282409603651670459269062590592, 2928780039301757426881394462242302295394605858816, 2923025749972024771253836556330172231662822227968, 473529831006352637869633993261239183145816515674112, 93538959285243764739532367200542440512818174230528], []),
   ([141976867229998427686655764988032, 40564819207607716628710605979648, 2928780039301757426881394462242302295394605858816, 5754289329732655627557905912130063731783630848, 1543347897817916003324906005059284566686711488184320, 1432828324188127978251432457210100083117260800], []),
   ([141976867229998427686655764988032, 81129638418739040598676096417792, 1907073316032721174553698360788489719060438712320, 22927955018701152729751668442225737279628902400, 1543347897817916003324906005059284566686711488184320, 1543346464989591815196927753626827356586628370923520], []),
   ([1135814937837864289308982368534784, 162259276829213372469146546077952, 1170114753963283036225093338805029966778686655954944, 748471531593274967164571570578896728082360129552384, 222148427294277286450859880996756047701380469620736, 210456235778715552448873806732399664775903437651968], []),
   ([1135814937837864289308982368534784, 324518553663444817631957322563584, 1170114753963283036225093338805029966778686655954944, 421643222370008069060521768226133238696326526402560, 748288894175628660540886922781592356167674660651008, 11238851498055400466525167386986667709562880], []),
   ([1135814937837864289308982368534784, 649037107345206099207878499893248, 1777277347739414519109554426229514681513223728922624, 93627461185680143020097116231688962313460452950016, 222148427294277286450859880996756047701380469620736, 11692191515561734001986074264356382925477031968768], []),
   ([9086519502554635872375807266521600, 1298074214633706925147572348649984, 18197410806286218650785647248142843645555376128, 12131605389341569969625908958265674339624943616, 473529831006352637869633993261239183145816515674112, 93538959285243764739532367200542440512818174230528], []),
   ([9086519502554635872375807266521600, 2596148429272174227157770909515776, 68508079815994707822832243205125932846464106496, 22835968530474282279216607273447549269314633728, 473529831006352637869633993261239183145816515674112, 379990871721108873130101626060696742632998341443584], []),
   ([9086519502554635872375807266521600, 5192296858648754720070464008355840, 68508079815994707822832243205125932846464106496, 45672111285520425543615635931678383577149472768, 1543347897817916003324906005059284566686711488184320, 1543346464989591815196927753626827356586628370923520], []),
   ([72692156019687182912458868828144640, 10384593717069655257342469784732672, 18197410806286218650785647248142843645555376128, 12131605389341569969625908958265674339624943616, 1170114753963283036225093338805029966778686655954944, 748471531593274967164571570578896728082360129552384], []),
   ([72692156019687182912458868828144640, 20769187434140567198563106291712000, 18197410806286218650785647248142843645555376128, 6065805416944648681159738289877169305930432512, 62307799986905474335378736582492160, 20769266662301824778459578860830720], []),
   ([72692156019687182912458868828144640, 41538374868476960456553292751699968, 1170114753963283036225093338805029966778686655954944, 421643222370008069060521768226133238696326526402560, 62307799986905474335378736582492160, 41538533324603649556919157721661440], []),
   ([581537248156148770894027600663939072, 83076749736557242128547734332901376, 2928780039301757426881394462242302295394605858816, 5754289329732655627557905912130063731783630848, 222148427294277286450859880996756047701380469620736, 11692191515561734001986074264356382925477031968768], []),
   ([581537248156148770894027600663939072, 166153499473133521153422905040699392, 2928780039301757426881394462242302295394605858816, 2923025749972024771253836556330172231662822227968, 748288894175628660540886922781592356167674660651008, 11238851498055400466525167386986667709562880], []),
   ([581537248156148770894027600663939072, 332306998946458007612056961290338304, 1907073316032721174553698360788489719060438712320, 22927955018701152729751668442225737279628902400, 222148427294277286450859880996756047701380469620736, 210456235778715552448873806732399664775903437651968], []),
   ([41870681867225756690834633645590323461, 27249173913590775394528044735747063808, 18197410806286218650785647248142843645555376128, 6065805416944648681159738289877169305930432512, 1543347897817916003324906005059284566686711488184320, 1432828324188127978251432457210100083117260800], []),
   ([41870681867225756690834633645590323461, 14621507953634981296306588909843259653, 18197410806286218650785647248142843645555376128, 12131605389341569969625908958265674339624943616, 748288894175628660540886922781592356167674660651008, 748288882936777162485486456256424969181006951088128], []),
   ([41870681867225756690834633645590323461, 14621507953634981296306588909843259653, 68508079815994707822832243205125932846464106496, 22835968530474282279216607273447549269314633728, 222148427294277286450859880996756047701380469620736, 210456235778715552448873806732399664775903437651968], []),
   ([41870681867225756690834633645590323461, 27249173913590775394528044735747063808, 68508079815994707822832243205125932846464106496, 45672111285520425543615635931678383577149472768, 748288894175628660540886922781592356167674660651008, 11238851498055400466525167386986667709562880], []),
   ([41870681867225756690834633645590323461, 14621507953634981296306588909843259653, 19823044271129213278598097444210046765386891788288, 7307508556892363624970790541532372214925894877184, 1543347897817916003324906005059284566686711488184320, 1543346464989591815196927753626827356586628370923520], []),
   ([41870681867225756690834633645590323461, 27249173913590775394528044735747063808, 26857951393420174327051710191458364352877289275392, 365376846706711256618152401112495490720545636352, 222148427294277286450859880996756047701380469620736, 11692191515561734001986074264356382925477031968768], []),
   ([2679723639502390399774075174263754608640, 1573805947009340393518107559371927977984, 1170114753963283036225093338805029966778686655954944, 421643222370008069060521768226133238696326526402560, 222148427294277286450859880996756047701380469620736, 11692191515561734001986074264356382925477031968768], []),
   ([2679723639502390399774075174263754608640, 1105917692493050006255967614891826630656, 1777277347739414519109554426229514681513223728922624, 1683649886553734376089457309997825719199763275972608, 748288894175628660540886922781592356167674660651008, 748288882936777162485486456256424969181006951088128], []),
   ([2679723639502390399774075174263754608640, 1573805947009340393518107559371927977984, 2928780039301757426881394462242302295394605858816, 5754289329732655627557905912130063731783630848, 473529831006352637869633993261239183145816515674112, 379990871721108873130101626060696742632998341443584], []),
   ([2679723639502390399774075174263754608640, 1105917692493050006255967614891826630656, 2928780039301757426881394462242302295394605858816, 2923025749972024771253836556330172231662822227968, 222148427294277286450859880996756047701380469620736, 210456235778715552448873806732399664775903437651968], []),
   ([2679723639502390399774075174263754608640, 1105917692493050006255967614891826630656, 1907073316032721174553698360788489719060438712320, 1884145361014020021823946692346263981780809809920, 473529831006352637869633993261239183145816515674112, 93538959285243764739532367200542440512818174230528], []),
   ([2679723639502390399774075174263754608640, 1573805947009340393518107559371927977984, 1907073316032721174553698360788489719060438712320, 22927955018701152729751668442225737279628902400, 748288894175628660540886922781592356167674660651008, 11238851498055400466525167386986667709562880], []),
   ([171502312928152985585540838175527078461440, 95279062737862769769744890080895099207680, 18197410806286218650785647248142843645555376128, 6065805416944648681159738289877169305930432512, 222148427294277286450859880996756047701380469620736, 210456235778715552448873806732399664775903437651968], []),
   ([171502312928152985585540838175527078461440, 95279062737862769769744890080895099207680, 68508079815994707822832243205125932846464106496, 22835968530474282279216607273447549269314633728, 1543347897817916003324906005059284566686711488184320, 1432828324188127978251432457210100083117260800], []),
   ([171502312928152985585540838175527078461440, 76223250190290215815795948094631979253760, 68508079815994707822832243205125932846464106496, 45672111285520425543615635931678383577149472768, 222148427294277286450859880996756047701380469620736, 11692191515561734001986074264356382925477031968768], []),
   ([171502312928152985585540838175527078461440, 76223250190290215815795948094631979253760, 19823044271129213278598097444210046765386891788288, 7307508556892363624970790541532372214925894877184, 748288894175628660540886922781592356167674660651008, 748288882936777162485486456256424969181006951088128], []),
   ([171502312928152985585540838175527078461440, 76223250190290215815795948094631979253760, 26857951393420174327051710191458364352877289275392, 365376846706711256618152401112495490720545636352, 1543347897817916003324906005059284566686711488184320, 1543346464989591815196927753626827356586628370923520], []),
   ([171502312928152985585540838175527078461440, 95279062737862769769744890080895099207680, 26857951393420174327051710191458364352877289275392, 26492574546713463070433557790345868862156743639040, 748288894175628660540886922781592356167674660651008, 11238851498055400466525167386986667709562880], []),
   ([5400961727769135292997380746128003380019200, 3310266865406889372571708181096241161043968, 68508079815994707822832243205125932846464106496, 45672111285520425543615635931678383577149472768, 2928780039301757426881394462242302295394605858816, 2923025749972024771253836556330172231662822227968], []),
   ([5400961727769135292997380746128003380019200, 3310266865406889372571708181096241161043968, 19823044271129213278598097444210046765386891788288, 7307508556892363624970790541532372214925894877184, 1777277347739414519109554426229514681513223728922624, 1683649886553734376089457309997825719199763275972608], []),
   ([5400961727769135292997380746128003380019200, 2090694862362245920425672565031762218975232, 19823044271129213278598097444210046765386891788288, 12515535714236849653627306902677674550460996911104, 2928780039301757426881394462242302295394605858816, 5754289329732655627557905912130063731783630848], []),
   ([5400961727769135292997380746128003380019200, 2090694862362245920425672565031762218975232, 26857951393420174327051710191458364352877289275392, 365376846706711256618152401112495490720545636352, 1777277347739414519109554426229514681513223728922624, 93627461185680143020097116231688962313460452950016], []),
   ([5400961727769135292997380746128003380019200, 3310266865406889372571708181096241161043968, 26857951393420174327051710191458364352877289275392, 26492574546713463070433557790345868862156743639040, 1907073316032721174553698360788489719060438712320, 22927955018701152729751668442225737279628902400], []),
   ([351236736876857314479187562796485483765432408, 139379657490816394634598239204052259412377600, 1170114753963283036225093338805029966778686655954944, 748471531593274967164571570578896728082360129552384, 1543347897817916003324906005059284566686711488184320, 1432828324188127978251432457210100083117260800], []),
   ([351236736876857314479187562796485483765432408, 211857079386040919844589323592433224353054808, 1777277347739414519109554426229514681513223728922624, 93627461185680143020097116231688962313460452950016, 748288894175628660540886922781592356167674660651008, 11238851498055400466525167386986667709562880], []),
   ([351236736876857314479187562796485483765432408, 211857079386040919844589323592433224353054808, 2928780039301757426881394462242302295394605858816, 2923025749972024771253836556330172231662822227968, 1543347897817916003324906005059284566686711488184320, 1543346464989591815196927753626827356586628370923520], []),
   ([351236736876857314479187562796485483765432408, 139379657490816394634598239204052259412377600, 2928780039301757426881394462242302295394605858816, 5754289329732655627557905912130063731783630848, 748288894175628660540886922781592356167674660651008, 748288882936777162485486456256424969181006951088128], []),
   ([351236736876857314479187562796485483765432408, 139379657490816394634598239204052259412377600, 1907073316032721174553698360788489719060438712320, 22927955018701152729751668442225737279628902400, 473529831006352637869633993261239183145816515674112, 379990871721108873130101626060696742632998341443584], []),
   ([351236736876857314479187562796485483765432408, 211857079386040919844589323592433224353054808, 1907073316032721174553698360788489719060438712320, 1884145361014020021823946692346263981780809809920, 222148427294277286450859880996756047701380469620736, 11692191515561734001986074264356382925477031968768], []),
   ([5352178847647349553968572385729466637121585152, 1784059615882449851322857461811868920478433280, 18197410806286218650785647248142843645555376128, 6065805416944648681159738289877169305930432512, 473529831006352637869633993261239183145816515674112, 379990871721108873130101626060696742632998341443584], []),
   ([5352178847647349553968572385729466637121585152, 3568119231764899702645714923917597716643151872, 18197410806286218650785647248142843645555376128, 12131605389341569969625908958265674339624943616, 1543347897817916003324906005059284566686711488184320, 1543346464989591815196927753626827356586628370923520], []),
   ([5352178847647349553968572385729466637121585152, 1784059615882449851322857461811868920478433280, 19823044271129213278598097444210046765386891788288, 12515535714236849653627306902677674550460996911104, 1543347897817916003324906005059284566686711488184320, 1432828324188127978251432457210100083117260800], []),
   ([5352178847647349553968572385729466637121585152, 3568119231764899702645714923917597716643151872, 26857951393420174327051710191458364352877289275392, 26492574546713463070433557790345868862156743639040, 473529831006352637869633993261239183145816515674112, 93538959285243764739532367200542440512818174230528], []),
   ([39962935395766876669632007163753183833543933952, 28544953854119197621165719388989902727654932480, 18197410806286218650785647248142843645555376128, 6065805416944648681159738289877169305930432512, 2928780039301757426881394462242302295394605858816, 5754289329732655627557905912130063731783630848], []),
   ([39962935395766876669632007163753183833543933952, 11417981541647679048466287774763281105889001472, 18197410806286218650785647248142843645555376128, 12131605389341569969625908958265674339624943616, 1907073316032721174553698360788489719060438712320, 1884145361014020021823946692346263981780809809920], []),
   ([39962935395766876669632007163753183833543933952, 28544953854119197621165719388989902727654932480, 68508079815994707822832243205125932846464106496, 22835968530474282279216607273447549269314633728, 1907073316032721174553698360788489719060438712320, 22927955018701152729751668442225737279628902400], []),
   ([319703483166135013357056057793099581848629018624, 319703483166135013357056057156686910549735243776, 68508079815994707822832243205125932846464106496, 45672111285520425543615635931678383577149472768, 1907073316032721174553698360788489719060438712320, 1884145361014020021823946692346263981780809809920], []),
   ([319703483166135013357056057793099581848629018624, 319703483166135013357056057156686910549735243776, 19823044271129213278598097444210046765386891788288, 12515535714236849653627306902677674550460996911104, 1777277347739414519109554426229514681513223728922624, 93627461185680143020097116231688962313460452950016], []),
   ([319703483166135013357056057793099581848629018624, 319703483166135013357056057156686910549735243776, 26857951393420174327051710191458364352877289275392, 26492574546713463070433557790345868862156743639040, 1170114753963283036225093338805029966778686655954944, 748471531593274967164571570578896728082360129552384], []),
   ([365375409332725729550921219099543633578130669568, 365375409332725729550921208179070754913983135744, 26857951393420174327051710191458364352877289275392, 365376846706711256618152401112495490720545636352, 1907073316032721174553698360788489719060438712320, 1884145361014020021823946692346263981780809809920], []),
   ([5115255730658160213712897013676785788250115538944, 3653754093327257295509212081790707549139831357440, 19823044271129213278598097444210046765386891788288, 12515535714236849653627306902677674550460996911104, 1170114753963283036225093338805029966778686655954944, 421643222370008069060521768226133238696326526402560], []),
   ([5115255730658160213712897013676785788250115538944, 1461501637330902918203684931886078239110284181504, 19823044271129213278598097444210046765386891788288, 7307508556892363624970790541532372214925894877184, 1907073316032721174553698360788489719060438712320, 1884145361014020021823946692346263981780809809920], []),
   ([5115255730658160213712897013676785788250115538944, 3653754093327257295509212081790707549139831357440, 26857951393420174327051710191458364352877289275392, 26492574546713463070433557790345868862156743639040, 2928780039301757426881394462242302295394605858816, 2923025749972024771253836556330172231662822227968], []),
   ([40922045845265281709703175353838315177837093455392, 29230032746618058364073696654325660393118650859520, 19823044271129213278598097444210046765386891788288, 7307508556892363624970790541532372214925894877184, 473529831006352637869633993261239183145816515674112, 379990871721108873130101626060696742632998341443584], []),
   ([40922045845265281709703175353838315177837093455392, 11692013098647223345629478699512654784718442595872, 19823044271129213278598097444210046765386891788288, 12515535714236849653627306902677674550460996911104, 222148427294277286450859880996756047701380469620736, 11692191515561734001986074264356382925477031968768], []),
   ([40922045845265281709703175353838315177837093455392, 29230032746618058364073696654325660393118650859520, 26857951393420174327051710191458364352877289275392, 26492574546713463070433557790345868862156743639040, 222148427294277286450859880996756047701380469620736, 210456235778715552448873806732399664775903437651968], []),
   ([327376366762122253677625402679784484783642057506816, 140304157183766680147553743940763169886969524125696, 1170114753963283036225093338805029966778686655954944, 421643222370008069060521768226133238696326526402560, 1543347897817916003324906005059284566686711488184320, 1543346464989591815196927753626827356586628370923520], []),
   ([327376366762122253677625402679784484783642057506816, 140304157183766680147553743940763169886969524125696, 1777277347739414519109554426229514681513223728922624, 93627461185680143020097116231688962313460452950016, 473529831006352637869633993261239183145816515674112, 93538959285243764739532367200542440512818174230528], []),
   ([327376366762122253677625402679784484783642057506816, 187072209578355573530071658739021314896672533381120, 1777277347739414519109554426229514681513223728922624, 1683649886553734376089457309997825719199763275972608, 222148427294277286450859880996756047701380469620736, 210456235778715552448873806732399664775903437651968], []),
   ([2619010934096978029421003221136634719175842384054402, 1870722095783555735300716585876842265159593655009280, 1170114753963283036225093338805029966778686655954944, 421643222370008069060521768226133238696326526402560, 473529831006352637869633993261239183145816515674112, 379990871721108873130101626060696742632998341443584], []),
   ([2619010934096978029421003221136634719175842384054402, 748288838313422294120286635259792454016248729045122, 1170114753963283036225093338805029966778686655954944, 748471531593274967164571570578896728082360129552384, 748288894175628660540886922781592356167674660651008, 748288882936777162485486456256424969181006951088128], []),
   ([2619010934096978029421003221136634719175842384054402, 1870722095783555735300716585876842265159593655009280, 1777277347739414519109554426229514681513223728922624, 1683649886553734376089457309997825719199763275972608, 1543347897817916003324906005059284566686711488184320, 1543346464989591815196927753626827356586628370923520], [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem shape : basic pool = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem large : clique pool mainRows = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem checkNoFour : check 4 [] pool = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem tests : checkPoints pool 0 proofRows = true := by decide +kernel

end CrossingDesign11

open CrossingDesign11

theorem Conjectures.TriangleLogSaving.Jy11 : (open scoped Classical in
let test3 := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card
let noFour := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ¬ ∃ W ∈ H.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
    ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ D, m x
let crossOn := fun S U V : Finset ℕ =>
  (S ∩ U ∩ V).Nonempty ∧ ((S ∩ U) \ V).Nonempty ∧
  ((S ∩ V) \ U).Nonempty ∧ (S \ (U ∪ V)).Nonempty
let D := Finset.range 171
let S := Finset.range 80
∃ H : Finset (Finset ℕ), H ⊆ D.powerset ∧ H.card = 175 ∧
  (∀ U ∈ H, Even (U ∩ S).card) ∧ test3 D H ∧ noFour D H ∧
  ∃ K ∈ H.powersetCard 13, ∀ U ∈ K, ∀ V ∈ K, U ≠ V → crossOn S U V) := by
  exact CrossingDesign11.assemble pool mainRows proofRows shape large tests checkNoFour
