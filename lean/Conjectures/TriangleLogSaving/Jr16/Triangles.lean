import Conjectures.TriangleLogSaving.Jr16.Packed
import Conjectures.TriangleLogSaving.Jr16.Vocab
import Conjectures.TriangleLogSaving.Je09.Triangles

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset
open Puncture (V normal minor)

/- Everything below computes with residues in natural numbers. The number
neg stands for minus one. Both block parities are tested together, since
they share the first three coordinates of every row. -/
def neg : ℕ := 124358512

def pk (a : ℕ) (u : Bool) (j : ℕ) : ℕ := if u then rc a j + rc (par a) j else rc a j

def det3 (a b c d e f g h k : ℕ) : ℕ :=
  a*(e*k + neg*(f*h)) + neg*(b*(d*k + neg*(f*g))) + c*(d*h + neg*(e*g))

def stopA : ℕ := stopBit 4 ||| stopBit 70 ||| stopBit 84 ||| stopBit 98
def stopB : ℕ := stopBit 4 ||| stopBit 0 ||| stopBit 1 ||| stopBit 2
def nextMark (t : ℕ) : ℕ :=
  if t = 4 then stopBit 3 else if t = 70 ∨ t = 84 ∨ t = 98 then stopBit t else 0
def stop3 (a b c : ℕ) : ℕ := stopBit a ||| stopBit b ||| stopBit c

def lastTest (n : ℕ) : Bool :=
  Nat.beq (Nat.gcd n qNat) 1 || (test (n*laneA) stopA && test (n*laneB) stopB)

def wordX (n m k : ℕ) : ℕ := n*laneX + m*laneY + k*laneZ

def evenTest (x n s t : ℕ) : Bool :=
  test x (stopBit 4) && test (x + n*laneA) (s ||| stopA) && test (x + n*laneB) (stopB ||| t)

def oddTest (x n s t : ℕ) : Bool :=
  test x t && test (x + n*laneB) (s ||| stopB) && test (x + n*laneA) stopA

def n0 (a b c : ℕ → ℕ) (j : ℕ) : ℕ :=
  det3 (a 1) (a 2) (a j) (b 1) (b 2) (b j) (c 1) (c 2) (c j) % qNat
def n1 (a b c : ℕ → ℕ) (j : ℕ) : ℕ :=
  neg * det3 (a 0) (a 2) (a j) (b 0) (b 2) (b j) (c 0) (c 2) (c j) % qNat
def n2 (a b c : ℕ → ℕ) (j : ℕ) : ℕ :=
  det3 (a 0) (a 1) (a j) (b 0) (b 1) (b j) (c 0) (c 1) (c j) % qNat
def n3 (a b c : ℕ → ℕ) : ℕ :=
  neg * det3 (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) (c 0) (c 1) (c 2) % qNat

def option3 (i j k : ℕ) (a b c : ℕ → ℕ) : Bool :=
  lastTest (n3 a b c) &&
  evenTest (wordX (n0 a b c 3) (n1 a b c 3) (n2 a b c 3)) (n3 a b c) (stop3 i j k)
    (nextMark i ||| nextMark j ||| nextMark k) &&
  oddTest (wordX (n0 a b c 4) (n1 a b c 4) (n2 a b c 4)) (n3 a b c) (stop3 i j k)
    (firstSet i j k)

def tcheckAll (i j k : ℕ) : Bool :=
  Nat.blt i 1131 && Nat.blt j 1131 && Nat.blt k 1131 &&
  (choices i).all fun u => (choices j).all fun v => (choices k).all fun w =>
    option3 i j k (pk i u) (pk j v) (pk k w)

def rootAll (i : ℕ) : Bool :=
  (ahead i).all fun j => (ahead j).all fun k =>
    Nat.beq (rb i &&& rb k) 0 || tcheckAll i j k

/- Both parities at once. -/
def tcheck (a b c : ℕ) : Bool := tcheckAll a b c
def rootTest (r : ℕ) : Bool := rootAll r

lemma tested {a b c : ℕ} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I)
    (p : par a < par b) (q : par b < par c)
    (h1 : ¬ Disjoint (R a) (R b)) (h2 : ¬ Disjoint (R b) (R c)) (h3 : ¬ Disjoint (R a) (R c))
    (h : rootTest a = true) : tcheck a b c = true := by
  have e1 := List.all_eq_true.mp h b (next_row ha hb h1 p)
  have e2 := List.all_eq_true.mp e1 c (next_row hb hc h2 q)
  refine (Bool.or_eq_true_iff.mp e2).resolve_left ?_
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h3
  intro h0
  have he : (rb a &&& rb c).testBit x = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,bit,bit]
    exact ⟨hx,hy⟩
  rw [Nat.eq_of_beq_eq_true h0] at he
  simp at he

lemma neg_cast : (neg : ZMod qNat) = -1 := by
  apply eq_neg_of_add_eq_zero_left
  have h := ZMod.natCast_self qNat
  rwa [show qNat = neg + 1 from rfl,Nat.cast_add,Nat.cast_one] at h

lemma int_res {n : ℕ} {z : ℤ} (h : (n : ℤ) = z % 124358513) :
    (n : ZMod qNat) = (z : ZMod qNat) := by
  rw [← Int.cast_natCast,h]
  exact ZMod.intCast_mod z qNat

lemma int_res_lt {n : ℕ} {z : ℤ} (h : (n : ℤ) = z % 124358513) : n < qNat := by
  have := Int.emod_lt_of_pos z (by decide : (0:ℤ) < 124358513)
  change n < 124358513
  omega

/- The slot of the residue table used by block i for its last coordinate. -/
def slot (i : ℕ) : ℕ := if i % 2 = 0 then 3 else 4

lemma row_cast {r : ℕ} (hr : r < 1131) (i : ℕ) :
    (rc r 0 : ZMod qNat) = (tvec i r 0 : ℤ) ∧ (rc r 1 : ZMod qNat) = (tvec i r 1 : ℤ) ∧
    (rc r 2 : ZMod qNat) = (tvec i r 2 : ℤ) ∧ (rc r (slot i) : ZMod qNat) = (tvec i r 3 : ℤ) := by
  obtain ⟨_,h0,h1,h2,h3,h4⟩ := res_ok hr
  unfold tvec slot
  split
  · exact ⟨int_res h0,int_res h1,int_res h2,int_res h3⟩
  · exact ⟨int_res h0,int_res h1,int_res h2,int_res h4⟩

lemma pk_cast {r : ℕ} (hr : r < 1131) (i : ℕ) (u : Bool) :
    (pk r u 0 : ZMod qNat) = (bv i r u 0 : ℤ) ∧ (pk r u 1 : ZMod qNat) = (bv i r u 1 : ℤ) ∧
    (pk r u 2 : ZMod qNat) = (bv i r u 2 : ℤ) ∧
    (pk r u (slot i) : ZMod qNat) = (bv i r u 3 : ℤ) := by
  have h := row_cast hr i
  have hp : par r < 1131 := (par_lt (mem_range.mpr hr)).trans (by decide)
  have g := row_cast hp i
  cases u
  · exact h
  · simp only [pk,bv,if_true,Pi.add_apply,Nat.cast_add,Int.cast_add,h.1,h.2.1,h.2.2.1,h.2.2.2,
      g.1,g.2.1,g.2.2.1,g.2.2.2,and_self]

section
variable {f g h : ℕ → ℕ} {a b c : V} {s : ℕ}

lemma n_cast
    (hf : (f 0 : ZMod qNat) = (a 0 : ℤ) ∧ (f 1 : ZMod qNat) = (a 1 : ℤ) ∧
      (f 2 : ZMod qNat) = (a 2 : ℤ) ∧ (f s : ZMod qNat) = (a 3 : ℤ))
    (hg : (g 0 : ZMod qNat) = (b 0 : ℤ) ∧ (g 1 : ZMod qNat) = (b 1 : ℤ) ∧
      (g 2 : ZMod qNat) = (b 2 : ℤ) ∧ (g s : ZMod qNat) = (b 3 : ℤ))
    (hh : (h 0 : ZMod qNat) = (c 0 : ℤ) ∧ (h 1 : ZMod qNat) = (c 1 : ℤ) ∧
      (h 2 : ZMod qNat) = (c 2 : ℤ) ∧ (h s : ZMod qNat) = (c 3 : ℤ)) :
    (n0 f g h s : ZMod qNat) = (normal a b c 0 : ℤ) ∧
    (n1 f g h s : ZMod qNat) = (normal a b c 1 : ℤ) ∧
    (n2 f g h s : ZMod qNat) = (normal a b c 2 : ℤ) ∧
    (n3 f g h : ZMod qNat) = (normal a b c 3 : ℤ) := by
  obtain ⟨f0,f1,f2,f3⟩ := hf
  obtain ⟨g0,g1,g2,g3⟩ := hg
  obtain ⟨h0,h1,h2,h3⟩ := hh
  refine ⟨?_,?_,?_,?_⟩
  · simp [n0,normal,minor,det3,neg_cast,f1,f2,f3,g1,g2,g3,h1,h2,h3]
    try ring
  · simp [n1,normal,minor,det3,neg_cast,f0,f2,f3,g0,g2,g3,h0,h2,h3]
    try ring
  · simp [n2,normal,minor,det3,neg_cast,f0,f1,f3,g0,g1,g3,h0,h1,h3]
    try ring
  · simp [n3,normal,minor,det3,neg_cast,f0,f1,f2,g0,g1,g2,h0,h1,h2]
    try ring
end

def LaneOf (j w : ℕ) : Prop := ∀ r < 1131, laneAt w (rc r (slot j)) r

lemma laneA_of {j : ℕ} (h : j % 2 = 0) : LaneOf j laneA := fun r hr => by
  rw [slot,if_pos h]; exact (res_ok hr).1.2.2.2.1
lemma laneB_of {j : ℕ} (h : j % 2 = 1) : LaneOf j laneB := fun r hr => by
  rw [slot,if_neg (by omega)]; exact (res_ok hr).1.2.2.2.2

lemma rc_lt {r : ℕ} (hr : r < 1131) (j : ℕ) :
    rc r 0 < qNat ∧ rc r 1 < qNat ∧ rc r 2 < qNat ∧ rc r (slot j) < qNat := by
  obtain ⟨_,h0,h1,h2,h3,h4⟩ := res_ok hr
  refine ⟨int_res_lt h0,int_res_lt h1,int_res_lt h2,?_⟩
  unfold slot
  split
  · exact int_res_lt h3
  · exact int_res_lt h4

lemma to_nat {z : ℤ} {c : ℕ} (h : (c : ZMod qNat) = (z : ZMod qNat)) (hd : modulus ∣ z) :
    qNat ∣ c := by
  rw [← ZMod.natCast_eq_zero_iff,h]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd

/- The meaning of one word test: w is the lane of the last coordinate in
block j, and p, q, s, t are the residues of the normal vector n. -/
lemma sum_bit {n : V} {p q s t e j w m : ℕ} (he : e < 1131)
    (hp : p < qNat) (hq : q < qNat) (hs : s < qNat) (ht : t < qNat)
    (cp : (p : ZMod qNat) = (n 0 : ℤ)) (cq : (q : ZMod qNat) = (n 1 : ℤ))
    (cs : (s : ZMod qNat) = (n 2 : ℤ)) (ct : (t : ZMod qNat) = (n 3 : ℤ))
    (hl : LaneOf j w) (h : test (wordX p q s + t*w) m = true)
    (hd : modulus ∣ X n (tvec j e) + Y n (tvec j e)) : m.testBit (loc e) = true := by
  have hr := (res_ok he).1
  have hg := good_blend hr.1 hr.2.1 hr.2.2.1 (hl e he) hp hq hs ht
  refine good_test he h hg (to_nat ?_ hd) ?_
  · obtain ⟨c0,c1,c2,c3⟩ := row_cast he j
    simp only [X,Y,Nat.cast_add,Nat.cast_mul,Int.cast_add,Int.cast_mul,cp,cq,cs,ct,c0,c1,c2,c3]
  · obtain ⟨b0,b1,b2,b3⟩ := rc_lt he j
    have := Nat.mul_le_mul hp.le b0.le
    have := Nat.mul_le_mul hq.le b1.le
    have := Nat.mul_le_mul hs.le b2.le
    have := Nat.mul_le_mul ht.le b3.le
    omega

lemma first_bit {n : V} {p q s e j m : ℕ} (he : e < 1131)
    (hp : p < qNat) (hq : q < qNat) (hs : s < qNat)
    (cp : (p : ZMod qNat) = (n 0 : ℤ)) (cq : (q : ZMod qNat) = (n 1 : ℤ))
    (cs : (s : ZMod qNat) = (n 2 : ℤ)) (h : test (wordX p q s) m = true)
    (hd : modulus ∣ X n (tvec j e)) : m.testBit (loc e) = true := by
  have hw : LaneOf j (if j % 2 = 0 then laneA else laneB) := by
    split
    · exact laneA_of ‹_›
    · exact laneB_of (by omega)
  apply sum_bit (n := ![n 0,n 1,n 2,0]) (t := 0) (j := j) he hp hq hs (by decide) cp cq cs
    (by simp) hw (by simpa using h)
  simpa [X,Y] using hd

lemma last_bit {n : V} {t e j w m : ℕ} (he : e < 1131) (ht : t < qNat)
    (ct : (t : ZMod qNat) = (n 3 : ℤ)) (hl : LaneOf j w) (h : test (t*w) m = true)
    (hd : modulus ∣ Y n (tvec j e)) : m.testBit (loc e) = true := by
  apply sum_bit (n := ![0,0,0,n 3]) (p := 0) (q := 0) (s := 0) (j := j) he (by decide) (by decide)
    (by decide) ht (by simp) (by simp) (by simp) ct hl (by simpa [wordX] using h)
  simpa [X,Y] using hd

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma last_nonzero : ∀ e : Fin 1131, (outPort 0 e.val ∨ rc e.val 3 ≠ 0) ∧
    (outPort 1 e.val ∨ rc e.val 4 ≠ 0) := by decide +kernel

lemma stopA_at {e : ℕ} (h : stopA.testBit (loc e) = true) : outPort 0 e := by
  simp only [stopA,Nat.testBit_or,Bool.or_eq_true,stop_at] at h
  unfold outPort
  omega

lemma stopB_at {e : ℕ} (h : stopB.testBit (loc e) = true) : outPort 1 e := by
  simp only [stopB,Nat.testBit_or,Bool.or_eq_true,stop_at] at h
  unfold outPort
  omega

lemma stop3_at {a b c e : ℕ} (h : (stop3 a b c).testBit (loc e) = true) : ¬ Avoid a b c e := by
  simp only [stop3,Nat.testBit_or,Bool.or_eq_true,stop_at] at h
  unfold Avoid
  omega

lemma nextMark_at {t e : ℕ} (h : (nextMark t).testBit (loc e) = true) :
    outPort 0 t ∧ back e = t := by
  unfold nextMark at h
  split at h
  · have := stop_at.mp h
    subst this
    subst t
    exact ⟨by unfold outPort; omega,rfl⟩
  split at h
  · have := stop_at.mp h
    subst this
    refine ⟨by unfold outPort; omega,?_⟩
    unfold back
    split <;> omega
  simp at h

lemma last_test {n : V} {t e : ℕ} (he : e < 1131) (ht : t < qNat)
    (ct : (t : ZMod qNat) = (n 3 : ℤ)) (h : lastTest t = true) :
    (¬ outPort 0 e → ¬ modulus ∣ Y n (vecA e)) ∧ (¬ outPort 1 e → ¬ modulus ∣ Y n (vecB e)) := by
  rcases Bool.or_eq_true_iff.mp h with h|h
  · have hg : Nat.Coprime qNat t := (Nat.coprime_comm).mp (Nat.eq_of_beq_eq_true h)
    have key (j : ℕ) (h0 : rc e (slot j) ≠ 0) : ¬ modulus ∣ Y n (tvec j e) := by
      intro hd
      have hq : qNat ∣ t * rc e (slot j) := by
        refine to_nat ?_ hd
        simp only [Y,Nat.cast_mul,Int.cast_mul,ct,(row_cast he j).2.2.2]
      exact h0 (Nat.eq_zero_of_dvd_of_lt (hg.dvd_of_dvd_mul_left hq) (rc_lt he j).2.2.2)
    have hz := last_nonzero ⟨e,he⟩
    exact ⟨fun ho => key 0 (hz.1.resolve_left ho),fun ho => key 1 (hz.2.resolve_left ho)⟩
  · obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨fun ho hd => ho (stopA_at (last_bit (j := 0) he ht ct (laneA_of rfl) h1 hd)),
      fun ho hd => ho (stopB_at (last_bit (j := 1) he ht ct (laneB_of rfl) h2 hd))⟩

lemma residues_split {i a b c e : ℕ} {u v w : Bool} (ht : tcheck a b c = true)
    (hu : u = true → 140 ≤ a) (hv : v = true → 140 ≤ b) (hw : w = true → 140 ≤ c) (he : e ∈ I) :
    let n := normal (bv i a u) (bv i b v) (bv i c w)
    (e ≠ 4 → (i % 2 = 1 → e < 3 → Avoid a b c e) → (i % 2 = 1 → e = 3 → Avoid a b c 4) →
      ¬ modulus ∣ X n (vecA e)) ∧
    (¬ outPort 0 e → ¬ modulus ∣ Y n (vecA e)) ∧
    (¬ outPort 1 e → ¬ modulus ∣ Y n (vecB e)) ∧
    (¬ outPort i e → Avoid a b c e → ¬ modulus ∣ X n (tvec i e) + Y n (tvec i e)) ∧
    (i % 2 = 0 → ¬ outPort 1 e → (outPort 0 (back e) → Avoid a b c (back e)) →
      ¬ modulus ∣ X n (vecB e) + Y n (vecB e)) ∧
    (i % 2 = 1 → ¬ outPort 0 e → ¬ modulus ∣ X n (vecA e) + Y n (vecA e)) := by
  intro n
  simp only [tcheck,tcheckAll,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,ht⟩ := ht
  have ha : a < 1131 := Nat.blt_eq.mp ha
  have hb : b < 1131 := Nat.blt_eq.mp hb
  have hc : c < 1131 := Nat.blt_eq.mp hc
  have he : e < 1131 := mem_range.mp he
  have ho := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ht u
    (choice hu)) v (choice hv)) w (choice hw)
  simp only [option3,Bool.and_eq_true] at ho
  obtain ⟨⟨h1,h2⟩,h3⟩ := ho
  obtain ⟨c0,c1,c2,c3⟩ := n_cast (pk_cast ha i u) (pk_cast hb i v) (pk_cast hc i w)
  have hq : 0 < qNat := by decide
  have l0 : n0 (pk a u) (pk b v) (pk c w) (slot i) < qNat := Nat.mod_lt _ hq
  have l1 : n1 (pk a u) (pk b v) (pk c w) (slot i) < qNat := Nat.mod_lt _ hq
  have l2 : n2 (pk a u) (pk b v) (pk c w) (slot i) < qNat := Nat.mod_lt _ hq
  have l3 : n3 (pk a u) (pk b v) (pk c w) < qNat := Nat.mod_lt _ hq
  have hl := last_test (n := n) he l3 c3 h1
  rcases Nat.mod_two_eq_zero_or_one i with hi|hi
  · have es : slot i = 3 := if_pos hi
    rw [es] at c0 c1 c2 l0 l1 l2
    simp only [evenTest,Bool.and_eq_true] at h2
    obtain ⟨⟨t1,t2⟩,t3⟩ := h2
    refine ⟨fun h4 _ _ hd => ?_,hl.1,hl.2,fun hn hav hd => ?_,fun _ hn hav hd => ?_,
      fun h => by omega⟩
    · exact h4 (stop_at.mp (first_bit (n := n) (j := 0) he l0 l1 l2 c0 c1 c2 t1 hd)).symm
    · have hb := sum_bit (n := n) he l0 l1 l2 l3 c0 c1 c2 c3 (laneA_of hi) t2 hd
      rw [Nat.testBit_or,Bool.or_eq_true] at hb
      rcases hb with hb|hb
      · exact stop3_at hb hav
      · apply hn
        have := stopA_at hb
        unfold outPort at this ⊢
        omega
    · have hb := sum_bit (n := n) (j := 1) he l0 l1 l2 l3 c0 c1 c2 c3 (laneB_of rfl) t3 hd
      simp only [Nat.testBit_or,Bool.or_eq_true] at hb
      rcases hb with hb|(hb|hb)|hb
      · exact hn (stopB_at hb)
      all_goals
        obtain ⟨hp,hk⟩ := nextMark_at hb
        have hx := hav (hk ▸ hp)
        unfold Avoid at hx
        omega
  · have es : slot i = 4 := if_neg (by omega)
    rw [es] at c0 c1 c2 l0 l1 l2
    simp only [oddTest,Bool.and_eq_true] at h3
    obtain ⟨⟨t1,t2⟩,t3⟩ := h3
    refine ⟨fun h4 hx hy hd => ?_,hl.1,hl.2,fun hn hav hd => ?_,fun h => by omega,
      fun _ hn hd => ?_⟩
    · have hb := first_bit (n := n) (j := 0) he l0 l1 l2 c0 c1 c2 t1 hd
      simp only [firstSet,Nat.testBit_or,Bool.or_eq_true,stop_at] at hb
      rcases hb with ((hb|hb)|hb)|hb
      · exact h4 hb.symm
      all_goals
        rcases mark_at hb with ⟨h',h''⟩|⟨h',h''⟩
        · have hz := hx hi h'
          unfold Avoid at hz
          omega
        · have hz := hy hi h'
          unfold Avoid at hz
          omega
    · have hb := sum_bit (n := n) he l0 l1 l2 l3 c0 c1 c2 c3 (laneB_of hi) t2 hd
      rw [Nat.testBit_or,Bool.or_eq_true] at hb
      rcases hb with hb|hb
      · exact stop3_at hb hav
      · apply hn
        have := stopB_at hb
        unfold outPort at this ⊢
        omega
    · exact hn (stopA_at (sum_bit (n := n) (j := 0) he l0 l1 l2 l3 c0 c1 c2 c3 (laneA_of rfl) t3 hd))

lemma out_mod (j e : ℕ) : outPort j e ↔ outPort (j % 2) e := by
  unfold outPort
  omega

lemma X_table (n : V) (j e : ℕ) : X n (tvec j e) = X n (vecA e) := by
  unfold tvec
  split
  · rfl
  · unfold X vecA vecB
    rw [table_low beta alpha e 0 (by decide),table_low beta alpha e 1 (by decide),
      table_low beta alpha e 2 (by decide)]

lemma residues {a b c e : ℕ} {u v w : Bool} (i : ℕ) (h : tcheck a b c = true)
    (hu : u = true → 140 ≤ a) (hv : v = true → 140 ≤ b) (hw : w = true → 140 ≤ c)
    (he : e ∈ I) {n : V} (hn : n = normal (bv i a u) (bv i b v) (bv i c w)) :
    (∀ j, ¬ outPort j e → ¬ modulus ∣ Y n (tvec j e)) ∧
    (∀ j, e ≠ 4 → (i % 2 = 1 → e < 3 → Avoid a b c e) → (i % 2 = 1 → e = 3 → Avoid a b c 4) →
      ¬ modulus ∣ X n (tvec j e)) ∧
    (¬ outPort i e → Avoid a b c e → ¬ modulus ∣ X n (tvec i e) + Y n (tvec i e)) ∧
    (∀ j, j % 2 ≠ i % 2 → ¬ outPort j e → (i % 2 = 0 → inPort j e → Avoid a b c (back e)) →
      ¬ modulus ∣ X n (tvec j e) + Y n (tvec j e)) := by
  subst hn
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := residues_split (i := i) h hu hv hw he
  refine ⟨fun j ho => ?_,fun j => ?_,h4,fun j hj ho hx => ?_⟩
  · rw [out_mod] at ho
    rcases Nat.mod_two_eq_zero_or_one j with hm|hm
    · rw [hm] at ho
      rw [show tvec j e = vecA e from ite_eq_left hm]
      exact h2 ho
    · rw [hm] at ho
      rw [show tvec j e = vecB e from ite_eq_right (by omega)]
      exact h3 ho
  · rw [X_table]
    exact h1
  · rw [out_mod] at ho
    rcases Nat.mod_two_eq_zero_or_one j with hm|hm
    · rw [hm] at ho
      rw [show tvec j e = vecA e from ite_eq_left hm]
      exact h6 (by omega) ho
    · rw [hm] at ho
      rw [show tvec j e = vecB e from ite_eq_right (by omega)]
      refine h5 (by omega) ho (fun hp => hx (by omega) ?_)
      unfold outPort back at hp
      unfold outPort at ho
      unfold inPort
      split at hp <;> omega

end TLS09.J16
