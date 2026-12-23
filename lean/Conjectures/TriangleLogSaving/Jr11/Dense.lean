import Conjectures.TriangleLogSaving.Jr11.Inverse

/- SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.TriangleLogSaving.Je02.Dense, goldbach-proofs,
SHA256 dcba56cdaffc3832d60fa04e285b63faacf8e6e28e12c59f77a6af94d22b394b,
based in turn on Je01 by carl-joseph-lee. This version changes the
geometry, uses a variable number of children per parent, and adds
extra coordinate equations for nested pairs. All tables are new. -/

namespace JR11Frame
open Finset
open Puncture (I V steps heads bias pos width high high_eq upper_bit bil small normal vol)

-- A base 2^128 digit for each possible erasure. Each of the four
-- integer sums is encoded once and shared across all triples.
def lanes (l : Fin 4) : ℤ :=
  (List.range 175).foldr (fun r t => vec r l + 2^128*t) 0

def upper (r : ℕ) (l : Fin 4) : ℤ := (lanes l + high r)/(2*high r)
def tailD (r : ℕ) (l : Fin 4) : ℤ :=
  lanes l - 2*high r * upper r l - width r * vec r l

def digitOK (r : ℕ) : Prop :=
  heads.testBit (pos r) = true ∧
  high r + width r ≤ bias % (2*high r) ∧
  bias % (2*high r) ≤ high r + 2*width r ∧
  ∀ l : Fin 4, |tailD r l| * 2^90 ≤ width r
instance (r : ℕ) : Decidable (digitOK r) := by unfold digitOK;infer_instance

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma digit_valid : ∀ r : Fin 175, digitOK r := by decide +kernel

def both (a : V) : ℕ :=
  (bias + 2*bil a lanes).toNat &&& (bias - 2*bil a lanes).toNat &&& heads
def signedOK (a : V) : Prop :=
  small a ∧ 0 ≤ bias + 2*bil a lanes ∧ 0 ≤ bias - 2*bil a lanes
instance (a : V) : Decidable (signedOK a) := by unfold signedOK;infer_instance

lemma no_carry {r : ℕ} (h : digitOK r) {a : V} (ha : small a) :
    |2*bil a (tailD r)| ≤ width r := by
  have he (i) : |a i * tailD r i| * 8 ≤ width r := by
    rw [abs_mul]
    have hh := mul_le_mul_of_nonneg_right (ha i) (abs_nonneg (tailD r i))
    linarith [h.2.2.2 i,abs_nonneg (tailD r i)]
  have hb (i) := abs_le.mp (show |a i*tailD r i| ≤ width r / 8 from
    (Int.le_ediv_iff_mul_le (by decide : (0:ℤ)<8)).mpr (he i))
  unfold bil
  rw [abs_le]
  constructor <;> linarith [hb 0,hb 1,hb 2,hb 3,Int.emod_nonneg (width r) (by decide : (8:ℤ) ≠ 0),
    Int.emod_add_mul_ediv (width r) 8]


-- The two packed integers use the same positive bias. If the dot
-- product in lane r vanishes, the signed lower digits can move the
-- residue by at most one unit of that lane, so both high bits are set.
-- Only this implication is required for a certificate of independence.
lemma zero_bit {r : ℕ} (hr : r ∈ I) {a : V} (ha : signedOK a)
    (hz : bil a (vec r) = 0) : (both a).testBit (pos r) = true := by
  have h : digitOK r := digit_valid ⟨_,mem_range.mp hr⟩
  have eq : bil a lanes = bil a (tailD r) + 2*high r*bil a (upper r) := by
    calc
      _ = bil a (tailD r) + 2*high r*bil a (upper r) + width r*bil a (vec r) := by
        unfold bil tailD; ring
      _ = _ := by rw [hz,mul_zero,add_zero]
  have hq := Int.emod_add_mul_ediv bias (2*high r)
  have hd := abs_le.mp (no_carry h ha.1)
  have hh : 3*width r < high r := by
    rw [high_eq]
    exact mul_lt_mul_of_pos_right (by decide) (by unfold width; positivity)
  have hp : high r = 2^(pos r) := rfl
  have L : (bias + 2*bil a lanes).toNat.testBit (pos r) = true := by
    apply upper_bit (y:=bias % (2*high r) + 2*bil a (tailD r))
      (h:=bias/(2*high r)+2*bil a (upper r)) ha.2.1
    · rw [← hp,eq];linear_combination -hq
    · rw [← hp];linarith [h.2.1]
    · rw [← hp];linarith [h.2.2.1]
  have M : (bias - 2*bil a lanes).toNat.testBit (pos r) = true := by
    apply upper_bit (y:=bias % (2*high r) - 2*bil a (tailD r))
      (h:=bias/(2*high r)-2*bil a (upper r)) ha.2.2
    · rw [← hp,eq];linear_combination -hq
    · rw [← hp];linarith [h.2.1]
    · rw [← hp];linarith [h.2.2.1]
  rw [both,Nat.testBit_and,Nat.testBit_and,L,M,h.1]
  rfl


-- Four-dimensional alternating form. The three groups of rows give
-- three vectors. Test their normal on every possible omitted row.
def bundle (i : ℕ) (u : Bool) : Finset ℕ := if u then {i,label i} else {i}
def bindVec (F : ℕ → V) (i : ℕ) (u : Bool) : V :=
  if u then F i + F (label i) else F i
def bv (i : ℕ) (u : Bool) := bindVec vec i u

/- If a child and its parent are both balanced then the portion of
the parent outside the child has no mass. The corresponding coordinate
of the left inverse supplies one extra equation in this case. -/
def alt (x : ℕ) (t : Fin 4) (i : ℕ) (l : Fin 4) : ℤ :=
  if l = t then adj x i else vec i l

def band (i : ℕ) (u : Bool) (x : ℕ) : Prop :=
  u = true ∧ x ∈ R (label i) ∧ x ∉ R i
instance (i : ℕ) (u : Bool) (x : ℕ) : Decidable (band i u x) := by
  unfold band
  infer_instance

def nonzero (F : ℕ → V) (i j k : ℕ) (u v w : Bool) (r : ℕ) : Prop :=
  vol (bindVec F i u) (bindVec F j v) (bindVec F k w) (F r) ≠ 0

instance (F : ℕ → V) (i j k : ℕ) (u v w : Bool) (r : ℕ) :
    Decidable (nonzero F i j k u v w r) := by
  unfold nonzero
  infer_instance

def columnOK (i j k : ℕ) (u v w : Bool) (r : ℕ) : Prop :=
  r ∈ bundle i u ∪ bundle j v ∪ bundle k w ∨
    nonzero vec i j k u v w r ∨
      ∃ x : Fin 171, (band i u x ∨ band j v x ∨ band k w x) ∧
        ∃ t : Fin 4, nonzero (alt x t) i j k u v w r
instance (i j k : ℕ) (u v w : Bool) (r : ℕ) :
    Decidable (columnOK i j k u v w r) := by
  unfold columnOK
  infer_instance

def useful (i j k : ℕ) (u v w : Bool) (F : ℕ → V) : Prop :=
  F = vec ∨ ∃ x : Fin 171, (band i u x ∨ band j v x ∨ band k w x) ∧
    ∃ t : Fin 4, F = alt x t

def token (i : ℕ) (u : Bool) : ℕ := if u then 2^pos i ||| 2^pos (label i) else 2^pos i
def lineOK (a : V) (z : ℕ) := decide (signedOK a) && ((both a ||| z) == z)
def choices (i : ℕ) := if i < 28 then [false] else [false,true]
def tcheck (i j k : ℕ) :=
  (choices i).all fun u => (choices j).all fun v => (choices k).all fun w =>
    lineOK (normal (bv i u) (bv j v) (bv k w))
      (token i u ||| token j v ||| token k w) ||
      decide (∀ r : Fin 175, columnOK i j k u v w r)
def later (i j : ℕ) : Bool := decide (label i < label j) && ((rb i &&& rb j) != 0)
def rootTest (i : ℕ) : Bool :=
  let a := (List.range 175).filter (later i)
  a.all fun j => a.all fun k => !(later j k) || tcheck i j k

lemma token_ok {i r : ℕ} {u : Bool} :
    (token i u).testBit (pos r) = true ↔ r ∈ bundle i u := by
  have inj : Function.Injective pos := by intro x y h; unfold pos at h;omega
  cases u <;> simp only [token,bundle,Nat.testBit_two_pow,Nat.testBit_or,inj.eq_iff,
    Bool.false_eq_true,↓reduceIte,decide_eq_true_eq,Bool.or_eq_true,mem_insert,mem_singleton] <;> omega

lemma later_ok {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I)
    (hs : label i < label j) (hm : ¬ Disjoint (R i) (R j)) : later i j = true := by
  obtain ⟨x,hi',hj'⟩ := not_disjoint_iff.mp hm
  have he : (rb i &&& rb j).testBit x = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,bit hi,bit hj]
    exact ⟨hi',hj'⟩
  have hn : rb i &&& rb j ≠ 0 := by intro h; simp [h] at he
  simp [later,hs,hn]

lemma choice {i : ℕ} {u : Bool} (hu : u = true → 28 ≤ i) : u ∈ choices i := by
  unfold choices
  split <;> cases u <;> simp_all
  omega

lemma nonsing (tested : ∀ {a : ℕ}, a < 175 → rootTest a = true) {i j k r : ℕ} {u v w : Bool} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (ij : label i < label j) (jk : label j < label k)
    (p : ¬ Disjoint (R i) (R j)) (q : ¬ Disjoint (R i) (R k)) (s : ¬ Disjoint (R j) (R k))
    (hu : u = true → 28 ≤ i) (hv : v = true → 28 ≤ j) (hw : w = true → 28 ≤ k)
    (hr : r ∈ I) (ho : r ∉ bundle i u ∪ bundle j v ∪ bundle k w) :
    ∃ F, useful i j k u v w F ∧ nonzero F i j k u v w r := by
  have p1 := later_ok hi hj ij p
  have p2 := later_ok hi hk (ij.trans jk) q
  have p3 := later_ok hj hk jk s
  have h : tcheck i j k = true := by
    have ha := tested (mem_range.mp hi)
    unfold rootTest at ha
    have e := List.all_eq_true.mp (List.all_eq_true.mp ha j
      (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hj),p1⟩)) k
      (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hk),p2⟩)
    simpa [p3] using e
  have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h u (choice hu)) v
    (choice hv)) w (choice hw)
  rcases Bool.or_eq_true_iff.mp e with e|e
  case inr =>
    have ok : columnOK i j k u v w r := of_decide_eq_true e ⟨r,mem_range.mp hr⟩
    rcases ok with h|h|⟨x,h,t,ok⟩
    · exact (ho h).elim
    · exact ⟨vec,Or.inl rfl,h⟩
    · exact ⟨alt x t,Or.inr ⟨x,h,t,rfl⟩,ok⟩
  refine ⟨vec,Or.inl rfl,?_⟩
  change vol (bv i u) (bv j v) (bv k w) (vec r) ≠ 0
  simp only [lineOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  intro he
  have h0 := zero_bit hr e.1 he
  have t := congrArg (fun z : ℕ => z.testBit (pos r) = true) e.2
  simp only [Nat.testBit_or,Bool.or_eq_true,h0,token_ok,true_or] at t
  exact ho (by simpa only [mem_union] using (Iff.of_eq t).mp trivial)

end JR11Frame
