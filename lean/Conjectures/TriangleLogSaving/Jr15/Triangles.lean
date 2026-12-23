import Conjectures.TriangleLogSaving.Jr15.Packed
import Conjectures.TriangleLogSaving.Jr15.Base

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset
open Puncture (V bil normal minor)

/- Evaluate a number once and pass the literal on. -/
def force (x : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.casesOn (motive := fun _ => Bool) x (f 0) (fun n => f (Nat.succ n))

lemma force_eq (x : ℕ) (f : ℕ → Bool) : force x f = f x := by cases x <;> rfl

def neg : ℕ := 4176838372
def bitOf (r : ℕ) : ℕ := Nat.pow 2 (Nat.add (Nat.mul 136 r) 99)
def low3 : ℕ := Nat.lor (bitOf 0) (Nat.lor (bitOf 1) (bitOf 2))

/- The number of rows above a, and sums of residues over the segments of a. -/
def dep (a : ℕ) : ℕ := if a < 287 then 0 else if up a < 287 then 1 else 2
def levels (a : ℕ) : List ℕ :=
  bif Nat.blt a 287 then [0] else bif Nat.blt (upN a) 287 then [0,1] else [0,1,2]
def pk (a k j : ℕ) : ℕ := match k with
  | 0 => rc a j
  | 1 => Nat.add (rc a j) (rc (upN a) j)
  | _ => Nat.add (Nat.add (rc a j) (rc (upN a) j)) (rc (paN a) j)

/- Marks of the rows of a segment, together with the excused row. -/
def exMark (e : ℕ) : ℕ := match e with
  | 0 => 0
  | e+1 => bitOf e
def sm (a k : ℕ) : ℕ := match k with
  | 0 => bitOf a
  | 1 => Nat.lor (bitOf a) (bitOf (upN a))
  | _ => Nat.lor (Nat.lor (Nat.lor (bitOf a) (bitOf (upN a))) (bitOf (paN a))) (exMark (exN a))
def bridge (a k : ℕ) : ℕ := match k with
  | 0 => bif Nat.beq a 4 then bitOf 3 else 0
  | 1 => 0
  | _ => bif Nat.beq (exN a) 5 then bitOf 3 else 0
def xm (a k : ℕ) : ℕ := Nat.lor (Nat.land (sm a k) low3) (bridge a k)

def sub2 (x y z t : ℕ) : ℕ := Nat.add (Nat.mul x t) (Nat.mul neg (Nat.mul y z))
def det3 (a b c d e f g h k : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul a (sub2 e f h k)) (Nat.mul neg (Nat.mul b (sub2 d f g k))))
    (Nat.mul c (sub2 d e g h))

def n0 (a b c : ℕ → ℕ) : ℕ :=
  Nat.mod (det3 (a 1) (a 2) (a 3) (b 1) (b 2) (b 3) (c 1) (c 2) (c 3)) qNat
def n1 (a b c : ℕ → ℕ) : ℕ :=
  Nat.mod (Nat.mul neg (det3 (a 0) (a 2) (a 3) (b 0) (b 2) (b 3) (c 0) (c 2) (c 3))) qNat
def n2 (a b c : ℕ → ℕ) : ℕ :=
  Nat.mod (det3 (a 0) (a 1) (a 3) (b 0) (b 1) (b 3) (c 0) (c 1) (c 3)) qNat
def n3 (a b c : ℕ → ℕ) : ℕ :=
  Nat.mod (Nat.mul neg (det3 (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) (c 0) (c 1) (c 2))) qNat

def words (p q s t x m : ℕ) : Bool :=
  Nat.beq (Nat.gcd t qNat) 1 &&
  force (Nat.add (Nat.add (Nat.mul p lane0) (Nat.mul q lane1)) (Nat.mul s lane2)) fun z =>
    test z (Nat.lor (bitOf 4) x) &&
      force (Nat.add z (Nat.mul t lane3)) fun y => test y (Nat.lor (bitOf 4) m)

def option (a b c : ℕ → ℕ) (x m : ℕ) : Bool :=
  force (n0 a b c) fun p => force (n1 a b c) fun q => force (n2 a b c) fun s =>
    force (n3 a b c) fun t => words p q s t x m

def tcheck (i j k : ℕ) : Bool :=
  (levels i).all fun u => (levels j).all fun v => (levels k).all fun w =>
    option (pk i u) (pk j v) (pk k w) (Nat.lor (Nat.lor (xm i u) (xm j v)) (xm k w))
      (Nat.lor (Nat.lor (sm i u) (sm j v)) (sm k w))

/- Rows that share a point with row i, as a bit mask, and a loop over the bits of a mask. -/
def nbList : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.lor (cb x) (nbList xs)
def nb (i : ℕ) : ℕ := nbList (rows i)

/- Check f on lo + j for all bits j < 2 ^ d of m. -/
def scanBits (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, _ => force lo f
  | d+1, lo, m =>
      force (Nat.mod m (Nat.pow 2 (Nat.pow 2 d))) (fun a => Nat.beq a 0 || scanBits f d lo a) &&
      force (Nat.shiftRight m (Nat.pow 2 d)) (fun a => Nat.beq a 0 ||
        scanBits f d (Nat.add lo (Nat.pow 2 d)) a)

def rootTest (i : ℕ) : Bool :=
  force (nb i) fun m => Nat.beq m 0 || scanBits (fun j => Nat.ble (paN j) (paN i) ||
    force (Nat.land m (nb j)) fun l => Nat.beq l 0 ||
      scanBits (fun k => Nat.ble (paN k) (paN j) || tcheck i j k) 12 0 l) 12 0 m

/- ---------- meaning of the test ---------- -/

def X (n v : V) : ℤ := n 0 * v 0 + n 1 * v 1 + n 2 * v 2
def Y (n v : V) : ℤ := n 3 * v 3

/- The sum of the potentials over the first k + 1 rows a, up a, par a. -/
def bv (a k : ℕ) : V := match k with
  | 0 => vec a
  | 1 => vec a + vec (up a)
  | _ => vec a + vec (up a) + vec (par a)

def InSeg (a k e : ℕ) : Prop := e = a ∨ (1 ≤ k ∧ e = up a) ∨ (2 ≤ k ∧ e = par a)
def Exc (a k e : ℕ) : Prop := 2 ≤ k ∧ exN a = e + 1
def On (a k e : ℕ) : Prop := InSeg a k e ∨ Exc a k e
def Bridge (a k : ℕ) : Prop := (k = 0 ∧ a = 4) ∨ Exc a k 4

lemma nb_spec {i j x : ℕ} (hx : x ∈ R i) (hj : j ∈ C x) : (nb i).testBit j = true := by
  unfold nb R at *
  rw [List.mem_toFinset] at hx
  generalize rows i = l at hx
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    change ((cb y) ||| (nbList l)).testBit j = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hx with rfl|h
    · exact .inl ((cbit _ _).mpr hj)
    · exact .inr (ih h)

lemma scanBits_spec {f : ℕ → Bool} {d lo m : ℕ} (h : scanBits f d lo m = true) :
    ∀ j < 2 ^ d, m.testBit j = true → f (lo + j) = true := by
  induction d generalizing lo m with
  | zero =>
    intro j hj _
    rw [scanBits,force_eq] at h
    have : j = 0 := by simpa using hj
    simpa [this] using h
  | succ d ih =>
    intro j hj hm
    rw [scanBits,force_eq,force_eq,Bool.and_eq_true] at h
    obtain ⟨h1,h2⟩ := h
    by_cases hd : j < 2 ^ d
    · have hb : (m % 2 ^ 2 ^ d).testBit j = true := by
        rw [Nat.testBit_mod_two_pow]; simp [hd,hm]
      rcases Bool.or_eq_true_iff.mp h1 with h|h
      · have h0 : m % 2 ^ 2 ^ d = 0 := Nat.eq_of_beq_eq_true h
        rw [h0] at hb
        simp at hb
      · exact ih h j hd hb
    · have hb : (m >>> 2 ^ d).testBit (j - 2 ^ d) = true := by
        rw [Nat.testBit_shiftRight,Nat.add_sub_of_le (by omega)]
        exact hm
      rcases Bool.or_eq_true_iff.mp h2 with h|h
      · have h0 : m >>> 2 ^ d = 0 := Nat.eq_of_beq_eq_true h
        rw [h0] at hb
        simp at hb
      · have hh := ih h (j - 2 ^ d) (by rw [pow_succ] at hj; omega) hb
        have e : Nat.add lo (Nat.pow 2 d) + (j - 2 ^ d) = lo + j := by
          change lo + 2 ^ d + (j - 2 ^ d) = lo + j
          omega
        rwa [e] at hh

lemma I_lt {r : ℕ} (h : r ∈ I) : r < 2962 := mem_range.mp h

lemma touching {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (h : ¬ Disjoint (R i) (R j)) :
    (nb i).testBit j = true := by
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
  exact nb_spec hx (row_col hj hy).2

lemma tested {i j k : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (p : par i < par j) (q : par j < par k)
    (a : ¬ Disjoint (R i) (R j)) (b : ¬ Disjoint (R j) (R k))
    (c : ¬ Disjoint (R i) (R k)) (h : rootTest i = true) : tcheck i j k = true := by
  have b1 := touching hi hj a
  have b2 := touching hj hk b
  have b3 := touching hi hk c
  rw [rootTest,force_eq] at h
  rcases Bool.or_eq_true_iff.mp h with h|h
  · rw [Nat.eq_of_beq_eq_true h] at b1
    simp at b1
  have h1 := scanBits_spec h j ((I_lt hj).trans (by decide)) b1
  rw [Nat.zero_add,(row_facts (I_lt hi)).parE,(row_facts (I_lt hj)).parE,force_eq] at h1
  rcases Bool.or_eq_true_iff.mp h1 with h|h
  · exact absurd (Nat.ble_eq.mp h) p.not_ge
  have hb : (Nat.land (nb i) (nb j)).testBit k = true := by
    change (nb i &&& nb j).testBit k = true
    rw [Nat.testBit_and,b2,b3]; rfl
  rcases Bool.or_eq_true_iff.mp h with h|h
  · rw [Nat.eq_of_beq_eq_true h] at hb
    simp at hb
  have h2 := scanBits_spec h k ((I_lt hk).trans (by decide)) hb
  rw [Nat.zero_add,(row_facts (I_lt hk)).parE] at h2
  rcases Bool.or_eq_true_iff.mp h2 with h|h
  · exact absurd (Nat.ble_eq.mp h) q.not_ge
  exact h

lemma level_mem {a u : ℕ} (ha : a < 2962) (hu : u ≤ dep a) : u ∈ levels a := by
  unfold levels
  rw [(row_facts ha).upE]
  unfold dep at hu
  by_cases h1 : a < 287
  · rw [ite_eq_left h1] at hu
    rw [Nat.blt_eq.mpr h1]
    simp only [Bool.cond_true,List.mem_singleton]
    omega
  rw [ite_eq_right h1] at hu
  rw [Bool.eq_false_iff.mpr (fun h => h1 (Nat.blt_eq.mp h))]
  by_cases h2 : up a < 287
  · rw [ite_eq_left h2] at hu
    rw [Nat.blt_eq.mpr h2]
    simp only [Bool.cond_true,Bool.cond_false,List.mem_cons,List.not_mem_nil]
    omega
  · rw [ite_eq_right h2] at hu
    rw [Bool.eq_false_iff.mpr (fun h => h2 (Nat.blt_eq.mp h))]
    simp only [Bool.cond_false,List.mem_cons,List.not_mem_nil]
    omega

lemma neg_cast : (neg : ZMod qNat) = -1 := by
  apply eq_neg_of_add_eq_zero_left
  have h := ZMod.natCast_self qNat
  rwa [show qNat = neg + 1 from rfl,Nat.cast_add,Nat.cast_one] at h

lemma up_lt_all {a : ℕ} (ha : a < 2962) : up a < 2962 := I_lt (up_valid (mem_range.mpr ha))
lemma par_lt_all {a : ℕ} (ha : a < 2962) : par a < 2962 :=
  (par_lt (mem_range.mpr ha)).trans (by decide)

lemma pk_cast {a : ℕ} (ha : a < 2962) (k : ℕ) (j : Fin 4) :
    (pk a k j.val : ZMod qNat) = (bv a k j : ℤ) := by
  have h0 := rc_cast ha j
  have h1 := rc_cast (up_lt_all ha) j
  have h2 := rc_cast (par_lt_all ha) j
  match k with
  | 0 => exact h0
  | 1 =>
    change ((rc a j.val + rc (upN a) j.val : ℕ) : ZMod qNat) = ((vec a j + vec (up a) j : ℤ) : ZMod qNat)
    rw [(row_facts ha).upE,Nat.cast_add,Int.cast_add,h0,h1]
  | k+2 =>
    change ((rc a j.val + rc (upN a) j.val + rc (paN a) j.val : ℕ) : ZMod qNat) =
      ((vec a j + vec (up a) j + vec (par a) j : ℤ) : ZMod qNat)
    rw [(row_facts ha).upE,(row_facts ha).parE,Nat.cast_add,Nat.cast_add,Int.cast_add,
      Int.cast_add,h0,h1,h2]

lemma det3_eq (a b c d e f g h k : ℕ) : det3 a b c d e f g h k =
    a*(e*k + neg*(f*h)) + neg*(b*(d*k + neg*(f*g))) + c*(d*h + neg*(e*g)) := rfl

section
variable {f g h : ℕ → ℕ} {a b c : V}

set_option maxHeartbeats 1000000 in
lemma n_cast (hf : ∀ j : Fin 4, (f j.val : ZMod qNat) = (a j : ℤ))
    (hg : ∀ j : Fin 4, (g j.val : ZMod qNat) = (b j : ℤ))
    (hh : ∀ j : Fin 4, (h j.val : ZMod qNat) = (c j : ℤ)) :
    (n0 f g h : ZMod qNat) = (normal a b c 0 : ℤ) ∧
    (n1 f g h : ZMod qNat) = (normal a b c 1 : ℤ) ∧
    (n2 f g h : ZMod qNat) = (normal a b c 2 : ℤ) ∧
    (n3 f g h : ZMod qNat) = (normal a b c 3 : ℤ) := by
  have f0 : (f 0 : ZMod qNat) = _ := hf 0
  have f1 : (f 1 : ZMod qNat) = _ := hf 1
  have f2 : (f 2 : ZMod qNat) = _ := hf 2
  have f3 : (f 3 : ZMod qNat) = _ := hf 3
  have g0 : (g 0 : ZMod qNat) = _ := hg 0
  have g1 : (g 1 : ZMod qNat) = _ := hg 1
  have g2 : (g 2 : ZMod qNat) = _ := hg 2
  have g3 : (g 3 : ZMod qNat) = _ := hg 3
  have h0 : (h 0 : ZMod qNat) = _ := hh 0
  have h1 : (h 1 : ZMod qNat) = _ := hh 1
  have h2 : (h 2 : ZMod qNat) = _ := hh 2
  have h3 : (h 3 : ZMod qNat) = _ := hh 3
  refine ⟨?_,?_,?_,?_⟩
  · change ((det3 _ _ _ _ _ _ _ _ _ % qNat : ℕ) : ZMod qNat) = _
    rw [ZMod.natCast_mod,det3_eq]
    simp only [normal,minor,Nat.cast_add,Nat.cast_mul,neg_cast,f1,f2,f3,g1,g2,g3,h1,h2,h3,
      Matrix.cons_val_zero]
    push_cast
    ring
  · change ((neg * det3 _ _ _ _ _ _ _ _ _ % qNat : ℕ) : ZMod qNat) = _
    rw [ZMod.natCast_mod,det3_eq]
    simp only [normal,minor,Nat.cast_add,Nat.cast_mul,neg_cast,f0,f2,f3,g0,g2,g3,h0,h2,h3,
      Matrix.cons_val_one,Matrix.cons_val_zero]
    push_cast
    ring
  · change ((det3 _ _ _ _ _ _ _ _ _ % qNat : ℕ) : ZMod qNat) = _
    rw [ZMod.natCast_mod,det3_eq]
    simp only [normal,minor,Nat.cast_add,Nat.cast_mul,neg_cast,f0,f1,f3,g0,g1,g3,h0,h1,h3,
      Matrix.cons_val]
    push_cast
    ring
  · change ((neg * det3 _ _ _ _ _ _ _ _ _ % qNat : ℕ) : ZMod qNat) = _
    rw [ZMod.natCast_mod,det3_eq]
    simp only [normal,minor,Nat.cast_add,Nat.cast_mul,neg_cast,f0,f1,f2,g0,g1,g2,h0,h1,h2,
      Matrix.cons_val]
    push_cast
    ring
end

lemma to_nat {z : ℤ} {c : ℕ} (h : (c : ZMod qNat) = (z : ZMod qNat)) (hd : modulus ∣ z) :
    qNat ∣ c := by
  rw [← ZMod.natCast_eq_zero_iff,h]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd

/- One word test: p, q, s, t are the residues of the vector n. -/
lemma sum_bit {n : V} {p q s t e m : ℕ} (he : e < 2962)
    (hp : p < qNat) (hq : q < qNat) (hs : s < qNat) (ht : t < qNat)
    (cp : (p : ZMod qNat) = (n 0 : ℤ)) (cq : (q : ZMod qNat) = (n 1 : ℤ))
    (cs : (s : ZMod qNat) = (n 2 : ℤ)) (ct : (t : ZMod qNat) = (n 3 : ℤ))
    (h : test (p*lane0 + q*lane1 + s*lane2 + t*lane3) m = true)
    (hd : modulus ∣ X n (vec e) + Y n (vec e)) : m.testBit (loc e) = true := by
  refine good_test he h (good_blend he hp hq hs ht) (to_nat ?_ hd) ?_
  · have c0 : (rc e 0 : ZMod qNat) = _ := rc_cast he 0
    have c1 : (rc e 1 : ZMod qNat) = _ := rc_cast he 1
    have c2 : (rc e 2 : ZMod qNat) = _ := rc_cast he 2
    have c3 : (rc e 3 : ZMod qNat) = _ := rc_cast he 3
    simp only [X,Y,Nat.cast_add,Nat.cast_mul,Int.cast_add,Int.cast_mul,cp,cq,cs,ct,c0,c1,c2,c3]
  · have := Nat.mul_le_mul hp.le (rc_lt he (show 0 < 4 by decide)).le
    have := Nat.mul_le_mul hq.le (rc_lt he (show 1 < 4 by decide)).le
    have := Nat.mul_le_mul hs.le (rc_lt he (show 2 < 4 by decide)).le
    have := Nat.mul_le_mul ht.le (rc_lt he (show 3 < 4 by decide)).le
    omega

lemma bit_at {i r : ℕ} : (bitOf i).testBit (loc r) = true ↔ i = r := by
  change (2 ^ (136 * i + 99)).testBit (loc r) = true ↔ _
  rw [Nat.testBit_two_pow,decide_eq_true_eq]
  unfold loc
  omega

lemma low3_at {r : ℕ} (h : low3.testBit (loc r) = true) : r < 3 := by
  change (bitOf 0 ||| (bitOf 1 ||| bitOf 2)).testBit (loc r) = true at h
  simp only [Nat.testBit_or,Bool.or_eq_true,bit_at] at h
  omega

lemma ex_at {x r : ℕ} (h : (exMark x).testBit (loc r) = true) : x = r + 1 := by
  cases x with
  | zero => simp [exMark] at h
  | succ x => rw [bit_at.mp h]

lemma sm_at {a k e : ℕ} (ha : a < 2962) (h : (sm a k).testBit (loc e) = true) : On a k e := by
  match k with
  | 0 => exact .inl (.inl (bit_at.mp h).symm)
  | 1 =>
    change (bitOf a ||| bitOf (upN a)).testBit (loc e) = true at h
    rw [(row_facts ha).upE] at h
    simp only [Nat.testBit_or,Bool.or_eq_true,bit_at] at h
    rcases h with h|h
    · exact .inl (.inl h.symm)
    · exact .inl (.inr (.inl ⟨le_rfl,h.symm⟩))
  | k+2 =>
    change (bitOf a ||| bitOf (upN a) ||| bitOf (paN a) ||| exMark (exN a)).testBit (loc e) = true at h
    rw [(row_facts ha).upE,(row_facts ha).parE] at h
    simp only [Nat.testBit_or,Bool.or_eq_true,bit_at] at h
    rcases h with ((h|h)|h)|h
    · exact .inl (.inl h.symm)
    · exact .inl (.inr (.inl ⟨by omega,h.symm⟩))
    · exact .inl (.inr (.inr ⟨by omega,h.symm⟩))
    · exact .inr ⟨by omega,ex_at h⟩

lemma bridge_at {a k e : ℕ} (h : (bridge a k).testBit (loc e) = true) : e = 3 ∧ Bridge a k := by
  match k with
  | 0 =>
    change (bif Nat.beq a 4 then bitOf 3 else 0).testBit (loc e) = true at h
    cases hb : Nat.beq a 4
    · simp [hb] at h
    · rw [hb,Bool.cond_true] at h
      exact ⟨(bit_at.mp h).symm,.inl ⟨rfl,Nat.eq_of_beq_eq_true hb⟩⟩
  | 1 => simp [bridge] at h
  | k+2 =>
    change (bif Nat.beq (exN a) 5 then bitOf 3 else 0).testBit (loc e) = true at h
    cases hb : Nat.beq (exN a) 5
    · simp [hb] at h
    · rw [hb,Bool.cond_true] at h
      exact ⟨(bit_at.mp h).symm,.inr ⟨by omega,Nat.eq_of_beq_eq_true hb⟩⟩

lemma xm_at {a k e : ℕ} (ha : a < 2962) (h : (xm a k).testBit (loc e) = true) :
    (e < 3 ∧ On a k e) ∨ (e = 3 ∧ Bridge a k) := by
  change (sm a k &&& low3 ||| bridge a k).testBit (loc e) = true at h
  rw [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at h
  exact h.imp (fun h => ⟨low3_at h.2,sm_at ha h.1⟩) bridge_at

lemma residues {a b c u v w e : ℕ} (h : tcheck a b c = true)
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hu : u ≤ dep a) (hv : v ≤ dep b) (hw : w ≤ dep c)
    (he : e ∈ I) (h4 : e ≠ 4) :
    let n := normal (bv a u) (bv b v) (bv c w)
    ((e < 3 → ¬ On a u e ∧ ¬ On b v e ∧ ¬ On c w e) →
      (e = 3 → ¬ Bridge a u ∧ ¬ Bridge b v ∧ ¬ Bridge c w) → ¬ modulus ∣ X n (vec e)) ∧
    (3 ≤ e → ¬ modulus ∣ Y n (vec e)) ∧
    (¬ On a u e → ¬ On b v e → ¬ On c w e → ¬ modulus ∣ X n (vec e) + Y n (vec e)) := by
  intro n
  have ha := I_lt ha
  have hb := I_lt hb
  have hc := I_lt hc
  have he := I_lt he
  have ho := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h u
    (level_mem ha hu)) v (level_mem hb hv)) w (level_mem hc hw)
  rw [option,force_eq,force_eq,force_eq,force_eq,words,force_eq,force_eq] at ho
  obtain ⟨hg,ho⟩ := Bool.and_eq_true_iff.mp ho
  obtain ⟨t1,t2⟩ := Bool.and_eq_true_iff.mp ho
  obtain ⟨c0,c1,c2,c3⟩ := n_cast (pk_cast ha u) (pk_cast hb v) (pk_cast hc w)
  have hq : 0 < qNat := by decide
  have l0 : n0 (pk a u) (pk b v) (pk c w) < qNat := Nat.mod_lt _ hq
  have l1 : n1 (pk a u) (pk b v) (pk c w) < qNat := Nat.mod_lt _ hq
  have l2 : n2 (pk a u) (pk b v) (pk c w) < qNat := Nat.mod_lt _ hq
  have l3 : n3 (pk a u) (pk b v) (pk c w) < qNat := Nat.mod_lt _ hq
  generalize n0 (pk a u) (pk b v) (pk c w) = p at *
  generalize n1 (pk a u) (pk b v) (pk c w) = q at *
  generalize n2 (pk a u) (pk b v) (pk c w) = s at *
  generalize n3 (pk a u) (pk b v) (pk c w) = t at *
  change test (p*lane0 + q*lane1 + s*lane2) (bitOf 4 ||| (xm a u ||| xm b v ||| xm c w)) = true at t1
  change test (p*lane0 + q*lane1 + s*lane2 + t*lane3)
    (bitOf 4 ||| (sm a u ||| sm b v ||| sm c w)) = true at t2
  refine ⟨fun h1 h2 hd => ?_,fun h3 hd => ?_,fun h1 h2 h3 hd => ?_⟩
  · have hm := sum_bit (n := ![n 0,n 1,n 2,0]) (t := 0) he l0 l1 l2 hq c0 c1 c2 (by simp)
      (by simpa using t1) (by simpa [X,Y] using hd)
    simp only [Nat.testBit_or,Bool.or_eq_true,bit_at] at hm
    rcases hm with hm|(hm|hm)|hm
    · exact h4 hm.symm
    · rcases xm_at ha hm with ⟨i,j⟩|⟨i,j⟩
      · exact (h1 i).1 j
      · exact (h2 i).1 j
    · rcases xm_at hb hm with ⟨i,j⟩|⟨i,j⟩
      · exact (h1 i).2.1 j
      · exact (h2 i).2.1 j
    · rcases xm_at hc hm with ⟨i,j⟩|⟨i,j⟩
      · exact (h1 i).2.2 j
      · exact (h2 i).2.2 j
  · have hcop : Nat.Coprime qNat t := (Nat.coprime_comm).mp (Nat.eq_of_beq_eq_true hg)
    have hdiv : qNat ∣ t * rc e 3 := by
      refine to_nat ?_ hd
      have r3 : (rc e 3 : ZMod qNat) = _ := rc_cast he 3
      simp only [Y,Nat.cast_mul,Int.cast_mul,r3]
      rw [c3]
    exact (row_facts he).last h3 h4
      (Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hdiv) (rc_lt he (by decide)))
  · have hm := sum_bit (n := n) he l0 l1 l2 l3 c0 c1 c2 c3 t2 hd
    simp only [Nat.testBit_or,Bool.or_eq_true,bit_at] at hm
    rcases hm with hm|(hm|hm)|hm
    · exact h4 hm.symm
    · exact h1 (sm_at ha hm)
    · exact h2 (sm_at hb hm)
    · exact h3 (sm_at hc hm)

end TLS09.J15
