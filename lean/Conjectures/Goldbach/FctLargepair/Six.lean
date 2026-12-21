import Mathlib
import Conjectures.Erdos.Oai14Beal.EdwardsPart01
import Conjectures.Goldbach.FctQuartic.Part5Base
import Conjectures.Goldbach.FctLargepair.Heights

/-
SPDX-License-Identifier: Apache-2.0
Bounds and finite certificates for the primitive equation with powers 2,j,k.
The comparison and mask arguments adapt the registered FctQuartic and
OpenAI NumberTheory Beal and OrderTriple constructions to these signatures.
All arithmetic checks use closed natural number expressions.
-/

-- JoinedBool
namespace LargePairReview

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma joinedBool {p q : Bool} : ((p && q) = true) ↔ p = true ∧ q = true := by
  cases p <;> cases q <;> decide

end LargePairReview

-- SixthCheck
noncomputable section
namespace LargePairReview.SixthCheck
open OAI.NumberTheory.Beal

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def step (d : Bool) : ℕ := Bool.rec 2 8 d
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def shift (d : Bool) (a : ℕ) : ℕ := (Bool.rec (motive:=fun _ => ℕ) 32 4096 d).mul (a.pow 5)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def read (d : Bool) (t : ℕ) : ℤ := (step d : ℤ) * ((t:ℤ)-16384)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def mods : List ℕ := [7,9,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def initial (d : Bool) (a : ℕ) : ℕ :=
  Bool.rec (((Pair.low (16384+a)) ^^^ (Pair.low (16385-a))) &&&
    Pair.copies 2 16385 2) (Pair.low 32769) d

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def mask (d : Bool) (a q : ℕ) : ℕ :=
  Pair.basic 3 5 q (step d) ((step d).mul 16384) 32769 (shift d a)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def reject (a t : ℕ) : Bool :=
  t.beq 16384 || a.gcd ((t.sub 16384).add ((16384:ℕ).sub t)) != 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def row (d : Bool) (a : ℕ) : Bool :=
  Pair.allBits (reject a) 16 0 (Pair.sift (mask d a) mods (initial d a))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def test (i : ℕ) : Bool :=
  let a := (i.mul 2).add 1
  row false a && row true a

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def block (s : ℕ) : Bool := (List.range' (s*64) 64).all test

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def Certified : Prop := ∀ s : ℕ, s < 128 → block s = true

section
variable {a b t z : ℕ} {d : Bool}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma initial_bit (ha : a ≤ 16384) (hb : 0 < b) (hB : b ≤ 16384)
    (ht : t = 16384-b ∨ t = 16384+b) (ho : d=false → b< a ∧ Odd b) :
    (initial d a).testBit t := by
  cases d
  · obtain ⟨hlt,hodd⟩ := ho rfl
    have h2 := Nat.odd_iff.mp hodd
    change (((Pair.low (16384+a)) ^^^ (Pair.low (16385-a))) &&&
      Pair.copies 2 16385 2).testBit t = true
    rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_xor]
    constructor
    · have h₁ : t < 16384+a := by omega
      have h₂ : ¬ t < 16385-a := by omega
      rw [Pair.testBit_low h₁,Pair.low_eq,Nat.testBit_two_pow_sub_one,
        decide_eq_false h₂] <;> decide
    · rw [Pair.copies_bit (q:=2) (n:=16385) (w:=2) (k:=t)
        (by decide) (by decide) (by omega),show t % 2 = 1 by omega] <;> decide
  · exact Pair.testBit_low (by omega : t < 32769)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma row_ok (c : Certified) (ha : Odd a) (hA : a ≤ 16384) (d : Bool) :
    row d a = true := by
  obtain ⟨i,rfl⟩ := ha
  have hi : i < 8192 := by omega
  have h := c (i/64) (by omega)
  unfold block at h
  have hm : i ∈ List.range' (i/64*64) 64 := by
    exact List.mem_range'.mpr ⟨i % 64,by omega,by omega⟩
  have hx := List.all_eq_true.mp h i hm
  unfold test at hx
  obtain ⟨h0,h1⟩ := LargePairReview.joinedBool.mp hx
  rw [Nat.mul_comm 2 i]
  cases d
  · exact h0
  · exact h1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma exclude (c : Certified) (ha : Odd a) (hA : a ≤ 16384)
    (hb : 0 < b) (hB : b ≤ 16384) (hab : Nat.Coprime a b)
    (ht : t = 16384-b ∨ t = 16384+b) (ho : d=false → b< a ∧ Odd b)
    (hp : Pair.HasPower 3 5 (shift d a) (read d t)) : False := by
  have hn : ∀ q ∈ mods, 0 < q := by decide
  have hm (q : ℕ) (hq : q ∈ mods) : (mask d a q).testBit t := by
    unfold mask
    apply Pair.basic_bit' hp (hn q hq) (by omega : t < 32769)
    change ((read d t : ℤ) : ZMod q) = (step d:ZMod q) * t - ((step d * 16384:ℕ):ZMod q)
    unfold read
    push_cast
    ring
  have hbit := Pair.sift_bit (f:=mask d a) (l:=mods) hm (initial_bit hA hb hB ht ho)
  have hr₀ := row_ok c ha hA d
  unfold row at hr₀
  have hr := Pair.allBits_ok hr₀ hbit
  have hne : t.beq 16384 = false := by rw [← Bool.not_eq_true,Nat.beq_eq]; omega
  have hb' : t-16384+(16384-t)=b := by omega
  rw [zero_add] at hr
  change (t.beq 16384 || a.gcd (t-16384+(16384-t)) != 1) = true at hr
  simp [hne,hb',hab.gcd_eq_one] at hr

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma read_left (d : Bool) (hB : b ≤ 16384) :
    read d (16384-b) = -((step d:ℤ)*b) := by
  unfold read
  rw [Nat.cast_sub hB]
  push_cast
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma read_right (d : Bool) (b : ℕ) :
    read d (16384+b) = (step d:ℤ)*b := by
  unfold read
  push_cast
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem odd (c : Certified) (a b z : ℕ) (ha : Odd a) (hb : Odd b) (hlt : b< a)
    (hA : a ≤ 16384) (hB : b ≤ 16384) (_hz : 0 < z) (hab : Nat.Coprime a b)
    (he : a^5+b^5=2*z^3 ∨ a^5=2*z^3+b^5) : False := by
  have hp : 0 < b := by have := Nat.odd_iff.mp hb; omega
  have ho : false=false → b< a ∧ Odd b := fun _ => ⟨hlt,hb⟩
  rcases he with h|h
  · refine exclude (d:=false) (t:=16384-b) c ha hA hp hB hab (.inl rfl) ho ⟨4*z,?_⟩
    rw [read_left false hB]
    have hi : (a:ℤ)^5+(b:ℤ)^5=2*(z:ℤ)^3 := by exact_mod_cast h
    have hh : (shift false a:ℤ) - (-((step false:ℤ)*b))^5 = (((4*z)^3:ℕ):ℤ) := by
      change ((32*a^5:ℕ):ℤ)-(-(((2:ℕ):ℤ)*b))^5 = _
      push_cast
      linear_combination 32*hi
    rw [hh,Int.natAbs_natCast]
  · refine exclude (d:=false) (t:=16384+b) c ha hA hp hB hab (.inr rfl) ho ⟨4*z,?_⟩
    rw [read_right]
    have hi : (a:ℤ)^5=2*(z:ℤ)^3+(b:ℤ)^5 := by exact_mod_cast h
    have hh : (shift false a:ℤ) - ((step false:ℤ)*b)^5 = (((4*z)^3:ℕ):ℤ) := by
      change ((32*a^5:ℕ):ℤ)-(((2:ℕ):ℤ)*b)^5 = _
      push_cast
      linear_combination 32*hi
    rw [hh,Int.natAbs_natCast]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem dyadic (c : Certified) (a b z : ℕ) (ha : Odd a) (hb : 0 < b)
    (hA : a ≤ 16384) (hB : b ≤ 16384) (_hz : 0 < z) (hab : Nat.Coprime a b)
    (he : a^5+8*b^5=z^3 ∨ a^5=z^3+8*b^5 ∨ 8*b^5=z^3+a^5) : False := by
  have ho : true=false → b< a ∧ Odd b := by simp
  rcases he with h|h|h
  · refine exclude (d:=true) (t:=16384-b) c ha hA hb hB hab (.inl rfl) ho ⟨16*z,?_⟩
    rw [read_left true hB]
    have hi : (a:ℤ)^5+8*(b:ℤ)^5=(z:ℤ)^3 := by exact_mod_cast h
    have hh : (shift true a:ℤ) - (-((step true:ℤ)*b))^5 = (((16*z)^3:ℕ):ℤ) := by
      change ((4096*a^5:ℕ):ℤ)-(-(((8:ℕ):ℤ)*b))^5 = _
      push_cast
      linear_combination 4096*hi
    rw [hh,Int.natAbs_natCast]
  · refine exclude (d:=true) (t:=16384+b) c ha hA hb hB hab (.inr rfl) ho ⟨16*z,?_⟩
    rw [read_right]
    have hi : (a:ℤ)^5=(z:ℤ)^3+8*(b:ℤ)^5 := by exact_mod_cast h
    have hh : (shift true a:ℤ) - ((step true:ℤ)*b)^5 = (((16*z)^3:ℕ):ℤ) := by
      change ((4096*a^5:ℕ):ℤ)-(((8:ℕ):ℤ)*b)^5 = _
      push_cast
      linear_combination 4096*hi
    rw [hh,Int.natAbs_natCast]
  · refine exclude (d:=true) (t:=16384+b) c ha hA hb hB hab (.inr rfl) ho ⟨16*z,?_⟩
    rw [read_right]
    have hi : 8*(b:ℤ)^5=(z:ℤ)^3+(a:ℤ)^5 := by exact_mod_cast h
    have hh : (shift true a:ℤ) - ((step true:ℤ)*b)^5 = -(((16*z)^3:ℕ):ℤ) := by
      change ((4096*a^5:ℕ):ℤ)-(((8:ℕ):ℤ)*b)^5 = _
      push_cast
      linear_combination -4096*hi
    rw [hh,Int.natAbs_neg,Int.natAbs_natCast]

end
end LargePairReview.SixthCheck
end

-- SixthBlocks
namespace LargePairReview.SixthCheck
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot000 : block 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot001 : block 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot002 : block 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot003 : block 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot004 : block 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot005 : block 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot006 : block 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot007 : block 7 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot008 : block 8 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot009 : block 9 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot010 : block 10 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot011 : block 11 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot012 : block 12 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot013 : block 13 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot014 : block 14 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot015 : block 15 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot016 : block 16 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot017 : block 17 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot018 : block 18 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot019 : block 19 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot020 : block 20 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot021 : block 21 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot022 : block 22 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot023 : block 23 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot024 : block 24 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot025 : block 25 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot026 : block 26 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot027 : block 27 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot028 : block 28 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot029 : block 29 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot030 : block 30 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot031 : block 31 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot032 : block 32 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot033 : block 33 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot034 : block 34 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot035 : block 35 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot036 : block 36 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot037 : block 37 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot038 : block 38 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot039 : block 39 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot040 : block 40 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot041 : block 41 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot042 : block 42 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot043 : block 43 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot044 : block 44 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot045 : block 45 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot046 : block 46 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot047 : block 47 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot048 : block 48 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot049 : block 49 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot050 : block 50 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot051 : block 51 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot052 : block 52 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot053 : block 53 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot054 : block 54 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot055 : block 55 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot056 : block 56 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot057 : block 57 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot058 : block 58 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot059 : block 59 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot060 : block 60 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot061 : block 61 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot062 : block 62 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot063 : block 63 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot064 : block 64 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot065 : block 65 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot066 : block 66 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot067 : block 67 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot068 : block 68 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot069 : block 69 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot070 : block 70 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot071 : block 71 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot072 : block 72 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot073 : block 73 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot074 : block 74 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot075 : block 75 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot076 : block 76 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot077 : block 77 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot078 : block 78 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot079 : block 79 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot080 : block 80 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot081 : block 81 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot082 : block 82 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot083 : block 83 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot084 : block 84 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot085 : block 85 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot086 : block 86 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot087 : block 87 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot088 : block 88 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot089 : block 89 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot090 : block 90 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot091 : block 91 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot092 : block 92 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot093 : block 93 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot094 : block 94 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot095 : block 95 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot096 : block 96 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot097 : block 97 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot098 : block 98 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot099 : block 99 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot100 : block 100 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot101 : block 101 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot102 : block 102 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot103 : block 103 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot104 : block 104 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot105 : block 105 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot106 : block 106 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot107 : block 107 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot108 : block 108 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot109 : block 109 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot110 : block 110 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot111 : block 111 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot112 : block 112 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot113 : block 113 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot114 : block 114 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot115 : block 115 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot116 : block 116 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot117 : block 117 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot118 : block 118 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot119 : block 119 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot120 : block 120 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot121 : block 121 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot122 : block 122 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot123 : block 123 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot124 : block 124 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot125 : block 125 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot126 : block 126 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot127 : block 127 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem certified : Certified := by
  intro s hs
  interval_cases s
  · exact slot000
  · exact slot001
  · exact slot002
  · exact slot003
  · exact slot004
  · exact slot005
  · exact slot006
  · exact slot007
  · exact slot008
  · exact slot009
  · exact slot010
  · exact slot011
  · exact slot012
  · exact slot013
  · exact slot014
  · exact slot015
  · exact slot016
  · exact slot017
  · exact slot018
  · exact slot019
  · exact slot020
  · exact slot021
  · exact slot022
  · exact slot023
  · exact slot024
  · exact slot025
  · exact slot026
  · exact slot027
  · exact slot028
  · exact slot029
  · exact slot030
  · exact slot031
  · exact slot032
  · exact slot033
  · exact slot034
  · exact slot035
  · exact slot036
  · exact slot037
  · exact slot038
  · exact slot039
  · exact slot040
  · exact slot041
  · exact slot042
  · exact slot043
  · exact slot044
  · exact slot045
  · exact slot046
  · exact slot047
  · exact slot048
  · exact slot049
  · exact slot050
  · exact slot051
  · exact slot052
  · exact slot053
  · exact slot054
  · exact slot055
  · exact slot056
  · exact slot057
  · exact slot058
  · exact slot059
  · exact slot060
  · exact slot061
  · exact slot062
  · exact slot063
  · exact slot064
  · exact slot065
  · exact slot066
  · exact slot067
  · exact slot068
  · exact slot069
  · exact slot070
  · exact slot071
  · exact slot072
  · exact slot073
  · exact slot074
  · exact slot075
  · exact slot076
  · exact slot077
  · exact slot078
  · exact slot079
  · exact slot080
  · exact slot081
  · exact slot082
  · exact slot083
  · exact slot084
  · exact slot085
  · exact slot086
  · exact slot087
  · exact slot088
  · exact slot089
  · exact slot090
  · exact slot091
  · exact slot092
  · exact slot093
  · exact slot094
  · exact slot095
  · exact slot096
  · exact slot097
  · exact slot098
  · exact slot099
  · exact slot100
  · exact slot101
  · exact slot102
  · exact slot103
  · exact slot104
  · exact slot105
  · exact slot106
  · exact slot107
  · exact slot108
  · exact slot109
  · exact slot110
  · exact slot111
  · exact slot112
  · exact slot113
  · exact slot114
  · exact slot115
  · exact slot116
  · exact slot117
  · exact slot118
  · exact slot119
  · exact slot120
  · exact slot121
  · exact slot122
  · exact slot123
  · exact slot124
  · exact slot125
  · exact slot126
  · exact slot127
end LargePairReview.SixthCheck

-- SixthFinish
namespace LargePairReview

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem sixthSmall : SixthSmall :=
  ⟨SixthCheck.odd SixthCheck.certified, SixthCheck.dyadic SixthCheck.certified⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem sixth_larger_excluded {x y z : ℕ} (hx : 1 < x) (hy : 1 < y)
    (hz : 1 < z) (hxy : Nat.Coprime x y) (hxz : Nat.Coprime x z)
    (hyz : Nat.Coprime y z) (he : Eqn x y z 5 6) (hc : y^5 < z^6) : False :=
  sixth_larger sixthSmall hx hy hz hxy hxz hyz he hc

end LargePairReview

-- PowerMasks
noncomputable section
namespace LargePairReview.PowerMasks
open OAI.NumberTheory.Beal

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def Fits (i c A B : ℕ) (sub : Bool) : Prop :=
  ∀ q : ℕ, 0 < q → ∃ v : ZMod q,
    (if sub then (A : ZMod q) - B else (A : ZMod q) + B) = c * v^i

variable {i j c d A B x a b len q : ℕ} {sub : Bool}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem fitsSum (h : A+B=c*x^i) : Fits i c A B false := by
  intro q _
  refine ⟨x,?_⟩
  change (A:ZMod q)+B = (c:ZMod q)*x^i
  simpa using congrArg (fun t : ℕ => (t:ZMod q)) h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem fitsDiff (h : A=c*x^i+B) : Fits i c A B true := by
  intro q _
  refine ⟨x,?_⟩
  change (A:ZMod q)-B = (c:ZMod q)*x^i
  rw [sub_eq_iff_eq_add]
  simpa using congrArg (fun t : ℕ => (t:ZMod q)) h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem fitsRev (h : B=c*x^3+A) : Fits 3 c A B true := by
  intro q _
  refine ⟨-(x:ZMod q),?_⟩
  change (A:ZMod q)-B = (c:ZMod q)*(-(x:ZMod q))^3
  rw [h]
  push_cast
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def column (i c q : ℕ) : ℕ :=
  Pair.unionBits q fun u => Nat.shiftLeft 1 ((((c.mul (u.pow i)).mod q).mul q))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rot (q v : ℕ) (sub : Bool) : ℕ :=
  if sub then q - v % q else q - (q - v % q) % q

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def entries (i j c d q : ℕ) (sub : Bool) : ℕ :=
  let f := column i c q
  let w := f ||| (f <<< (q*q))
  Pair.unionBits q fun u =>
    w >>> (rot q (d*u^j) sub * q - u)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def tiles (i j c d q A : ℕ) (sub : Bool) : ℕ :=
  (entries i j c d q sub >>> ((A % q)*q)) &&& Pair.low q

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def bits (i j c d len A : ℕ) (sub : Bool) (q : ℕ) : ℕ :=
  Pair.copies q (len/q+1) (tiles i j c d q A sub)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma column_hit {u v : ℕ} (hu : u< q)
    (hv : (v : ZMod q) = c*(u:ZMod q)^i) :
    (column i c q).testBit (v % q*q) := by
  unfold column
  apply Pair.unionBit hu
  have he : v % q = c*u^i % q := by
    have hv' : (v:ZMod q) = ((c*u^i:ℕ):ZMod q) := by simpa using hv
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hv'
  change ((1:ℕ) <<< (c*u^i % q*q)).testBit (v % q*q) = true
  rw [he,Nat.one_shiftLeft]
  exact Nat.testBit_two_pow_self

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma twice {v : ℕ} (hq : 0< q) (h : v< q+q)
    (hr : ∃ w : ZMod q, (v : ZMod q) = c*w^i) :
    (column i c q ||| (column i c q <<< (q*q))).testBit (v*q) := by
  letI : NeZero q := ⟨hq.ne'⟩
  obtain ⟨w,hw⟩ := hr
  have hbit := column_hit (c:=c) (v:=v) (i:=i)
    (ZMod.val_lt w) (by rw [ZMod.natCast_zmod_val,hw])
  rw [Nat.testBit_or,Bool.or_eq_true]
  by_cases hl : v < q
  · rw [Nat.mod_eq_of_lt hl] at hbit
    exact .inl hbit
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hl)
  rw [Nat.add_mod_left,Nat.mod_eq_of_lt (show r < q by omega)] at hbit
  right
  rw [add_mul]
  exact Pair.shift_test hbit

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma tiles_bit (hf : Fits i c A (d*b^j) sub) (hq : 0< q) :
    (tiles i j c d q A sub).testBit (b % q) := by
  let r := b % q
  let u := d*r^j
  let h := rot q u sub
  let z := A % q
  have hr : r < q := Nat.mod_lt _ hq
  have hz : z < q := Nat.mod_lt _ hq
  have hd : 1 ≤ h ∧ h ≤ q := by
    have ha := Nat.mod_lt u hq
    have hb := Nat.mod_lt (q-u % q) hq
    dsimp [h,rot]
    split <;> omega
  have hm : r ≤ h*q := calc
    r ≤ q := hr.le
    _ = 1*q := (one_mul _).symm
    _ ≤ h*q := Nat.mul_le_mul_right q hd.1
  change ((entries i j c d q sub >>> (z*q)) &&& Pair.low q).testBit r = true
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight]
  refine ⟨?_, Pair.testBit_low hr⟩
  unfold entries
  apply Pair.unionBit hr
  change ((column i c q ||| (column i c q <<< (q*q))) >>> (h*q-r)).testBit (z*q+r) = true
  rw [Nat.testBit_shiftRight,show h*q-r+(z*q+r) = (z+h)*q by rw [add_mul]; omega]
  apply twice (v:=z+h) hq (by omega)
  obtain ⟨w,hw⟩ := hf q hq
  refine ⟨w,?_⟩
  rw [← hw,Nat.cast_add]
  have hv : (u:ZMod q) = d*(b:ZMod q)^j := by simp [u,r]
  have hu : (z:ZMod q) = A := by simp [z]
  rw [hu]
  cases sub
  · change (A:ZMod q) + ((q-(q-u % q) % q:ℕ):ZMod q) = (A:ZMod q)+(d*b^j:ℕ)
    rw [Nat.cast_sub (Nat.mod_lt _ hq).le,ZMod.natCast_mod,
      Nat.cast_sub (Nat.mod_lt _ hq).le,ZMod.natCast_mod]
    simp [hv]
  · change (A:ZMod q) + ((q-u % q:ℕ):ZMod q) = (A:ZMod q)-(d*b^j:ℕ)
    rw [Nat.cast_sub (Nat.mod_lt _ hq).le,ZMod.natCast_mod]
    simp [hv,sub_eq_add_neg]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem bits_hit (hf : Fits i c A (d*b^j) sub) (hq : 0< q) (hb : b < len) :
    (bits i j c d len A sub q).testBit b := by
  have hs : b < q*(len/q+1) := by
    rw [mul_add,mul_one]
    have := Nat.mod_add_div len q
    have := Nat.mod_lt len hq
    omega
  have hl : tiles i j c d q A sub ≤ Pair.low q := Nat.and_le_right
  rw [Pair.low_eq] at hl
  have he : tiles i j c d q A sub < 2^q := by have := Nat.two_pow_pos q; omega
  rw [bits,Pair.copies_bit hq he hs]
  exact tiles_bit hf hq

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def check (i j c d len A a mask : ℕ) (mods : List ℕ) (sub : Bool) : Bool :=
  Pair.allBits (fun b => a.gcd b != 1) 24 0
    (Pair.sift (bits i j c d len A sub) mods mask)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def row (i j c d len A a mask : ℕ) (mods : List ℕ) : Bool :=
  check i j c d len A a mask mods false && check i j c d len A a mask mods true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem excludes {m : ℕ} {mods : List ℕ}
    (hm : ∀ q ∈ mods, 0< q) (hr : row i j c d len A a m mods = true)
    (hp : Nat.Coprime a b) (hb : b< len) (ht : m.testBit b)
    (hf : Fits i c A (d*b^j) sub) : False := by
  have hc : check i j c d len A a m mods sub = true := by
    obtain ⟨h₀,h₁⟩ := LargePairReview.joinedBool.mp hr
    cases sub
    · exact h₀
    · exact h₁
  have hk := Pair.sift_bit (f:=bits i j c d len A sub) (l:=mods)
    (fun q hq => bits_hit hf (hm q hq) hb) ht
  unfold check at hc
  have he := Pair.allBits_ok hc hk
  simp [hp.gcd_eq_one] at he

end LargePairReview.PowerMasks
end

-- AllSixChecks
noncomputable section
namespace LargePairReview.AllSix
open OAI.NumberTheory.Beal PowerMasks

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def sq : List ℕ := [64,9,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,
  73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,181]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def cu : List ℕ := [9,7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma sq_pos : ∀ q ∈ sq, 0< q := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma cu_pos : ∀ q ∈ cu, 0< q := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def cap (p n d : ℕ) : ℕ := Pair.bisect p (n/d) 16 0 + 1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def dc (p : ℕ) := cap p (2^113) 1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def oc (p : ℕ) := cap p (2^127) 1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def ac (p : ℕ) := cap p (2^133) 1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def coeff (p : ℕ) := 2^(p-2)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def bc (p : ℕ) := cap p (2^133) (coeff p)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def dm := Pair.low 467088 ^^^ Pair.low 2
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def om (a : ℕ) := Pair.low a &&& Pair.copies 2 a 2
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def bm (p : ℕ) := Pair.low (bc p) ^^^ Pair.low 1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def directRow (p a : ℕ) := row 2 6 1 1 467088 (a^p) a dm sq
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def oddRow (p a : ℕ) :=
  ((a % 2).beq 0 || row 3 p 2 1 a (a^p) a (om a) cu)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def dyadicRow (p a : ℕ) :=
  ((a % 2).beq 0 || row 3 p 1 (coeff p) (bc p) (a^p) a (bm p) cu)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def directTest (p : ℕ) : Bool :=
  decide (2^113 < (dc p)^p) && (List.range' 2 (dc p-2)).all (directRow p)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def oddTest (p : ℕ) : Bool :=
  decide (2^127 < (oc p)^p) && (List.range' 3 (oc p-3)).all (oddRow p)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def dyadicTest (p : ℕ) : Bool :=
  decide (2^133 < (ac p)^p) && decide (2^133 < coeff p * (bc p)^p) &&
    (List.range' 1 (ac p-1)).all (dyadicRow p)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def test (p : ℕ) : Bool := directTest p && oddTest p && dyadicTest p
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def Certified : Prop := ∀ p : ℕ, 11≤ p → p≤135 → test p = true

variable {p b a : ℕ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma inrow {f : ℕ → Bool} {L U : ℕ}
    (r : (List.range' L (U-L)).all f = true) (ha : L ≤ a) (ht : a < U) : f a = true :=
  List.all_eq_true.mp r a (List.mem_range'.mpr ⟨a-L,by omega,by omega⟩)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma strict {d b t n p : ℕ} (h : n < d*t^p) (hb : d*b^p ≤ n) : b < t := by
  by_contra! hn
  exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_left d (Nat.pow_le_pow_left hn p)).trans hb)) h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma plain {b t n p : ℕ} (h : n < t^p) (hb : b^p ≤ n) : b < t := by
  by_contra! hn
  exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_left hn p).trans hb)) h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma positive_bit {U L : ℕ} (hl : L ≤ b) (hu : b < U) :
    (Pair.low U ^^^ Pair.low L).testBit b := by
  rw [Nat.testBit_xor,Pair.testBit_low hu,Pair.low_eq,Nat.testBit_two_pow_sub_one,
    decide_eq_false (Nat.not_lt.mpr hl)] <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma odd_bit (hb : Odd b) (h : b< a) : (om a).testBit b := by
  have ho := Nat.odd_iff.mp hb
  rw [om,Nat.testBit_and,Bool.and_eq_true]
  refine ⟨Pair.testBit_low h,?_⟩
  rw [Pair.copies_bit (q:=2) (n:=a) (w:=2) (k:=b) (by decide) (by decide)
    (by omega),show b % 2 = 1 by omega] <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma odd_gate {v : Bool} (ha : Odd a) (h : ((a % 2).beq 0 || v) = true) : v = true := by
  have hn := Nat.odd_iff.mp ha
  have he : (a % 2).beq 0 = false := by rw [← Bool.not_eq_true,Nat.beq_eq]; omega
  simpa [he] using h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem direct (c : Certified) (p x y z : ℕ) (hl : 11≤ p) (hu : p≤113)
    (hx : 1< x) (hy : 1< y) (hz : 1< z) (cp : Nat.Coprime y z)
    (ord : y^6 ≤ z^p) (bd : z^p ≤ 2^113) (e : Eqn x y z 6 p) : False := by
  have ht := (LargePairReview.joinedBool.mp (LargePairReview.joinedBool.mp (c p hl (by omega))).1).1
  obtain ⟨hq,hr⟩ := LargePairReview.joinedBool.mp ht
  have hr' := inrow hr hz (plain (of_decide_eq_true hq) bd)
  have hy' := plain (show 2^113 < (467088:ℕ)^6 by decide) (ord.trans bd)
  have hi : dm.testBit y := positive_bit hy hy'
  unfold directRow at hr'
  rcases e with e|e|e
  · exact excludes sq_pos hr' cp.symm hy' hi
      (fitsDiff (x:=x) (by simpa using e.symm))
  · have hpos : 0< x^2 := by positivity
    omega
  · exact excludes sq_pos hr' cp.symm hy' hi
      (fitsSum (x:=x) (by simpa [Nat.add_comm] using e))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem odd (c : Certified) (p a b y : ℕ) (hl : 11≤ p) (hu : p≤80)
    (ha : Odd a) (hb : Odd b) (_ : 1< y) (cp : Nat.Coprime a b)
    (lt : b^p < a^p) (bd : a^p ≤ 2^127)
    (e : a^p + b^p = 2*y^3 ∨ a^p = 2*y^3+b^p) : False := by
  have ht := (LargePairReview.joinedBool.mp (LargePairReview.joinedBool.mp (c p hl (by omega))).1).2
  obtain ⟨hq,hr⟩ := LargePairReview.joinedBool.mp ht
  have hab : b< a := by
    by_contra! hn
    exact (Nat.pow_le_pow_left hn p).not_gt lt
  have lo : 3≤ a := by have h₁ := Nat.odd_iff.mp ha; have h₂ := Nat.odd_iff.mp hb; omega
  have hr' := inrow hr lo (plain (of_decide_eq_true hq) bd)
  unfold oddRow at hr'
  have hrow := odd_gate ha hr'
  have hi := odd_bit hb hab
  rcases e with e|e
  · exact excludes cu_pos hrow cp hab hi (fitsSum (x:=y) (by simpa using e))
  · exact excludes cu_pos hrow cp hab hi (fitsDiff (x:=y) (by simpa using e))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem dyadic (c : Certified) (p a b y : ℕ) (hl : 11≤ p) (hu : p≤135)
    (ha : Odd a) (hb : 0< b) (_ : 1< y) (cp : Nat.Coprime a b)
    (bd : max (a^p) (2^(p-2)*b^p) ≤ 2^133)
    (e : a^p+2^(p-2)*b^p = y^3 ∨ a^p = y^3+2^(p-2)*b^p ∨
         2^(p-2)*b^p = y^3+a^p) : False := by
  have ht := (LargePairReview.joinedBool.mp (c p hl hu)).2
  obtain ⟨hq,hr⟩ := LargePairReview.joinedBool.mp ht
  obtain ⟨hq₁,hq₂⟩ := LargePairReview.joinedBool.mp hq
  obtain ⟨ha',hb'⟩ := max_le_iff.mp bd
  have lo : 1≤ a := by have := Nat.odd_iff.mp ha; omega
  have hr' := inrow hr lo (plain (of_decide_eq_true hq₁) ha')
  unfold dyadicRow at hr'
  have hrow := odd_gate ha hr'
  have bl : b < bc p := strict (of_decide_eq_true hq₂) hb'
  have hi : (bm p).testBit b := positive_bit hb bl
  rcases e with e|e|e
  · exact excludes cu_pos hrow cp bl hi (fitsSum (x:=y) (by simpa [coeff] using e))
  · exact excludes cu_pos hrow cp bl hi (fitsDiff (x:=y) (by simpa [coeff] using e))
  · exact excludes cu_pos hrow cp bl hi (fitsRev (x:=y) (by simpa [coeff] using e))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checked (c : Certified) : SixthFull := ⟨direct c, odd c, dyadic c⟩

end LargePairReview.AllSix
end

-- SixSlots
noncomputable section
namespace LargePairReview.AllSix

set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
def span (L U : ℕ) (f : ℕ → Bool) : Bool := (List.range' L (U-L)).all f

set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
lemma join {L U M : ℕ} {f : ℕ → Bool}
    (ha : span L M f = true) (hb : span M U f = true) : span L U f = true := by
  unfold span at *
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨j,hj,he⟩ := List.mem_range'.mp hx
  by_cases h : x< M
  · exact inrow ha (by omega) h
  · exact inrow hb (by omega) (by omega)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc011at0002 : span 2 98 (directRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc011at0098 : span 98 194 (directRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc011at0194 : span 194 290 (directRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc011at0290 : span 290 386 (directRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc011at0386 : span 386 482 (directRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc011at0482 : span 482 578 (directRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc011at0578 : span 578 674 (directRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc011at0674 : span 674 770 (directRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc011at0770 : span 770 866 (directRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc011at0866 : span 866 962 (directRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc011at0962 : span 962 1058 (directRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc011at1058 : span 1058 1154 (directRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc011at1154 : span 1154 (dc 11) (directRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem oc011at0003 : span 3 387 (oddRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem oc011at0387 : span 387 771 (oddRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem oc011at0771 : span 771 1155 (oddRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem oc011at1155 : span 1155 1539 (oddRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem oc011at1539 : span 1539 1923 (oddRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem oc011at1923 : span 1923 2307 (oddRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem oc011at2307 : span 2307 2691 (oddRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem oc011at2691 : span 2691 (oc 11) (oddRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac011at0001 : span 1 385 (dyadicRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac011at0385 : span 385 769 (dyadicRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac011at0769 : span 769 1153 (dyadicRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac011at1153 : span 1153 1537 (dyadicRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac011at1537 : span 1537 1921 (dyadicRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac011at1921 : span 1921 2305 (dyadicRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac011at2305 : span 2305 2689 (dyadicRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac011at2689 : span 2689 3073 (dyadicRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac011at3073 : span 3073 3457 (dyadicRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac011at3457 : span 3457 3841 (dyadicRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac011at3841 : span 3841 4225 (dyadicRow 11) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac011at4225 : span 4225 (ac 11) (dyadicRow 11) = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test011 : test 11 = true := by
  unfold test directTest oddTest dyadicTest
  refine LargePairReview.joinedBool.mpr ⟨LargePairReview.joinedBool.mpr ⟨?_,?_⟩,?_⟩
  · exact LargePairReview.joinedBool.mpr ⟨by decide,(join (join (join (join (join (join (join (join (join (join (join (join dc011at0002 dc011at0098) dc011at0194) dc011at0290) dc011at0386) dc011at0482) dc011at0578) dc011at0674) dc011at0770) dc011at0866) dc011at0962) dc011at1058) dc011at1154)⟩
  · exact LargePairReview.joinedBool.mpr ⟨by decide,(join (join (join (join (join (join (join oc011at0003 oc011at0387) oc011at0771) oc011at1155) oc011at1539) oc011at1923) oc011at2307) oc011at2691)⟩
  · exact LargePairReview.joinedBool.mpr ⟨by decide,(join (join (join (join (join (join (join (join (join (join (join ac011at0001 ac011at0385) ac011at0769) ac011at1153) ac011at1537) ac011at1921) ac011at2305) ac011at2689) ac011at3073) ac011at3457) ac011at3841) ac011at4225)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc012at0002 : span 2 98 (directRow 12) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc012at0098 : span 98 194 (directRow 12) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc012at0194 : span 194 290 (directRow 12) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc012at0290 : span 290 386 (directRow 12) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc012at0386 : span 386 482 (directRow 12) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc012at0482 : span 482 578 (directRow 12) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc012at0578 : span 578 674 (directRow 12) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc012at0674 : span 674 (dc 12) (directRow 12) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem oc012at0003 : span 3 387 (oddRow 12) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem oc012at0387 : span 387 771 (oddRow 12) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem oc012at0771 : span 771 1155 (oddRow 12) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem oc012at1155 : span 1155 (oc 12) (oddRow 12) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac012at0001 : span 1 385 (dyadicRow 12) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac012at0385 : span 385 769 (dyadicRow 12) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac012at0769 : span 769 1153 (dyadicRow 12) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac012at1153 : span 1153 1537 (dyadicRow 12) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac012at1537 : span 1537 1921 (dyadicRow 12) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac012at1921 : span 1921 (ac 12) (dyadicRow 12) = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test012 : test 12 = true := by
  unfold test directTest oddTest dyadicTest
  refine LargePairReview.joinedBool.mpr ⟨LargePairReview.joinedBool.mpr ⟨?_,?_⟩,?_⟩
  · exact LargePairReview.joinedBool.mpr ⟨by decide,(join (join (join (join (join (join (join dc012at0002 dc012at0098) dc012at0194) dc012at0290) dc012at0386) dc012at0482) dc012at0578) dc012at0674)⟩
  · exact LargePairReview.joinedBool.mpr ⟨by decide,(join (join (join oc012at0003 oc012at0387) oc012at0771) oc012at1155)⟩
  · exact LargePairReview.joinedBool.mpr ⟨by decide,(join (join (join (join (join ac012at0001 ac012at0385) ac012at0769) ac012at1153) ac012at1537) ac012at1921)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc013at0002 : span 2 98 (directRow 13) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc013at0098 : span 98 194 (directRow 13) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc013at0194 : span 194 290 (directRow 13) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc013at0290 : span 290 386 (directRow 13) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc013at0386 : span 386 (dc 13) (directRow 13) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem oc013at0003 : span 3 387 (oddRow 13) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem oc013at0387 : span 387 771 (oddRow 13) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem oc013at0771 : span 771 (oc 13) (oddRow 13) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac013at0001 : span 1 385 (dyadicRow 13) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac013at0385 : span 385 769 (dyadicRow 13) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac013at0769 : span 769 1153 (dyadicRow 13) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac013at1153 : span 1153 (ac 13) (dyadicRow 13) = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test013 : test 13 = true := by
  unfold test directTest oddTest dyadicTest
  refine LargePairReview.joinedBool.mpr ⟨LargePairReview.joinedBool.mpr ⟨?_,?_⟩,?_⟩
  · exact LargePairReview.joinedBool.mpr ⟨by decide,(join (join (join (join dc013at0002 dc013at0098) dc013at0194) dc013at0290) dc013at0386)⟩
  · exact LargePairReview.joinedBool.mpr ⟨by decide,(join (join oc013at0003 oc013at0387) oc013at0771)⟩
  · exact LargePairReview.joinedBool.mpr ⟨by decide,(join (join (join ac013at0001 ac013at0385) ac013at0769) ac013at1153)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc014at0002 : span 2 98 (directRow 14) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc014at0098 : span 98 194 (directRow 14) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc014at0194 : span 194 (dc 14) (directRow 14) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem oc014at0003 : span 3 387 (oddRow 14) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem oc014at0387 : span 387 (oc 14) (oddRow 14) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac014at0001 : span 1 385 (dyadicRow 14) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac014at0385 : span 385 (ac 14) (dyadicRow 14) = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test014 : test 14 = true := by
  unfold test directTest oddTest dyadicTest
  refine LargePairReview.joinedBool.mpr ⟨LargePairReview.joinedBool.mpr ⟨?_,?_⟩,?_⟩
  · exact LargePairReview.joinedBool.mpr ⟨by decide,(join (join dc014at0002 dc014at0098) dc014at0194)⟩
  · exact LargePairReview.joinedBool.mpr ⟨by decide,(join oc014at0003 oc014at0387)⟩
  · exact LargePairReview.joinedBool.mpr ⟨by decide,(join ac014at0001 ac014at0385)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc015at0002 : span 2 98 (directRow 15) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc015at0098 : span 98 (dc 15) (directRow 15) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem oc015at0003 : span 3 (oc 15) (oddRow 15) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac015at0001 : span 1 385 (dyadicRow 15) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac015at0385 : span 385 (ac 15) (dyadicRow 15) = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test015 : test 15 = true := by
  unfold test directTest oddTest dyadicTest
  refine LargePairReview.joinedBool.mpr ⟨LargePairReview.joinedBool.mpr ⟨?_,?_⟩,?_⟩
  · exact LargePairReview.joinedBool.mpr ⟨by decide,(join dc015at0002 dc015at0098)⟩
  · exact LargePairReview.joinedBool.mpr ⟨by decide,oc015at0003⟩
  · exact LargePairReview.joinedBool.mpr ⟨by decide,(join ac015at0001 ac015at0385)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc016at0002 : span 2 98 (directRow 16) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc016at0098 : span 98 (dc 16) (directRow 16) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem oc016at0003 : span 3 (oc 16) (oddRow 16) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac016at0001 : span 1 (ac 16) (dyadicRow 16) = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test016 : test 16 = true := by
  unfold test directTest oddTest dyadicTest
  refine LargePairReview.joinedBool.mpr ⟨LargePairReview.joinedBool.mpr ⟨?_,?_⟩,?_⟩
  · exact LargePairReview.joinedBool.mpr ⟨by decide,(join dc016at0002 dc016at0098)⟩
  · exact LargePairReview.joinedBool.mpr ⟨by decide,oc016at0003⟩
  · exact LargePairReview.joinedBool.mpr ⟨by decide,ac016at0001⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc017at0002 : span 2 98 (directRow 17) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc017at0098 : span 98 (dc 17) (directRow 17) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem oc017at0003 : span 3 (oc 17) (oddRow 17) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac017at0001 : span 1 (ac 17) (dyadicRow 17) = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test017 : test 17 = true := by
  unfold test directTest oddTest dyadicTest
  refine LargePairReview.joinedBool.mpr ⟨LargePairReview.joinedBool.mpr ⟨?_,?_⟩,?_⟩
  · exact LargePairReview.joinedBool.mpr ⟨by decide,(join dc017at0002 dc017at0098)⟩
  · exact LargePairReview.joinedBool.mpr ⟨by decide,oc017at0003⟩
  · exact LargePairReview.joinedBool.mpr ⟨by decide,ac017at0001⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem dc018at0002 : span 2 (dc 18) (directRow 18) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem oc018at0003 : span 3 (oc 18) (oddRow 18) = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem ac018at0001 : span 1 (ac 18) (dyadicRow 18) = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test018 : test 18 = true := by
  unfold test directTest oddTest dyadicTest
  refine LargePairReview.joinedBool.mpr ⟨LargePairReview.joinedBool.mpr ⟨?_,?_⟩,?_⟩
  · exact LargePairReview.joinedBool.mpr ⟨by decide,dc018at0002⟩
  · exact LargePairReview.joinedBool.mpr ⟨by decide,oc018at0003⟩
  · exact LargePairReview.joinedBool.mpr ⟨by decide,ac018at0001⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test019 : test 19 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test020 : test 20 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test021 : test 21 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test022 : test 22 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test023 : test 23 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test024 : test 24 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test025 : test 25 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test026 : test 26 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test027 : test 27 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test028 : test 28 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test029 : test 29 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test030 : test 30 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test031 : test 31 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test032 : test 32 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test033 : test 33 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test034 : test 34 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test035 : test 35 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test036 : test 36 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test037 : test 37 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test038 : test 38 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test039 : test 39 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test040 : test 40 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test041 : test 41 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test042 : test 42 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test043 : test 43 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test044 : test 44 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test045 : test 45 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test046 : test 46 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test047 : test 47 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test048 : test 48 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test049 : test 49 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test050 : test 50 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test051 : test 51 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test052 : test 52 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test053 : test 53 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test054 : test 54 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test055 : test 55 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test056 : test 56 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test057 : test 57 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test058 : test 58 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test059 : test 59 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test060 : test 60 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test061 : test 61 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test062 : test 62 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test063 : test 63 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test064 : test 64 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test065 : test 65 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test066 : test 66 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test067 : test 67 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test068 : test 68 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test069 : test 69 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test070 : test 70 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test071 : test 71 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test072 : test 72 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test073 : test 73 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test074 : test 74 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test075 : test 75 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test076 : test 76 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test077 : test 77 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test078 : test 78 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test079 : test 79 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test080 : test 80 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test081 : test 81 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test082 : test 82 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test083 : test 83 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test084 : test 84 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test085 : test 85 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test086 : test 86 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test087 : test 87 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test088 : test 88 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test089 : test 89 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test090 : test 90 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test091 : test 91 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test092 : test 92 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test093 : test 93 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test094 : test 94 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test095 : test 95 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test096 : test 96 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test097 : test 97 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test098 : test 98 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test099 : test 99 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test100 : test 100 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test101 : test 101 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test102 : test 102 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test103 : test 103 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test104 : test 104 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test105 : test 105 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test106 : test 106 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test107 : test 107 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test108 : test 108 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test109 : test 109 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test110 : test 110 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test111 : test 111 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test112 : test 112 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test113 : test 113 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test114 : test 114 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test115 : test 115 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test116 : test 116 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test117 : test 117 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test118 : test 118 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test119 : test 119 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test120 : test 120 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test121 : test 121 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test122 : test 122 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test123 : test 123 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test124 : test 124 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test125 : test 125 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test126 : test 126 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test127 : test 127 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test128 : test 128 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test129 : test 129 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test130 : test 130 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test131 : test 131 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test132 : test 132 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test133 : test 133 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test134 : test 134 = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem test135 : test 135 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem certified : Certified := by
  intro p hl hu
  interval_cases p
  · exact test011
  · exact test012
  · exact test013
  · exact test014
  · exact test015
  · exact test016
  · exact test017
  · exact test018
  · exact test019
  · exact test020
  · exact test021
  · exact test022
  · exact test023
  · exact test024
  · exact test025
  · exact test026
  · exact test027
  · exact test028
  · exact test029
  · exact test030
  · exact test031
  · exact test032
  · exact test033
  · exact test034
  · exact test035
  · exact test036
  · exact test037
  · exact test038
  · exact test039
  · exact test040
  · exact test041
  · exact test042
  · exact test043
  · exact test044
  · exact test045
  · exact test046
  · exact test047
  · exact test048
  · exact test049
  · exact test050
  · exact test051
  · exact test052
  · exact test053
  · exact test054
  · exact test055
  · exact test056
  · exact test057
  · exact test058
  · exact test059
  · exact test060
  · exact test061
  · exact test062
  · exact test063
  · exact test064
  · exact test065
  · exact test066
  · exact test067
  · exact test068
  · exact test069
  · exact test070
  · exact test071
  · exact test072
  · exact test073
  · exact test074
  · exact test075
  · exact test076
  · exact test077
  · exact test078
  · exact test079
  · exact test080
  · exact test081
  · exact test082
  · exact test083
  · exact test084
  · exact test085
  · exact test086
  · exact test087
  · exact test088
  · exact test089
  · exact test090
  · exact test091
  · exact test092
  · exact test093
  · exact test094
  · exact test095
  · exact test096
  · exact test097
  · exact test098
  · exact test099
  · exact test100
  · exact test101
  · exact test102
  · exact test103
  · exact test104
  · exact test105
  · exact test106
  · exact test107
  · exact test108
  · exact test109
  · exact test110
  · exact test111
  · exact test112
  · exact test113
  · exact test114
  · exact test115
  · exact test116
  · exact test117
  · exact test118
  · exact test119
  · exact test120
  · exact test121
  · exact test122
  · exact test123
  · exact test124
  · exact test125
  · exact test126
  · exact test127
  · exact test128
  · exact test129
  · exact test130
  · exact test131
  · exact test132
  · exact test133
  · exact test134
  · exact test135

set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem sixthFull : SixthFull := checked certified

end LargePairReview.AllSix
end

-- GaussianCheck
noncomputable section
namespace LargePairReview.Gauss
open FctQuarticProof OAI.NumberTheory.Beal

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def cubes (q : ℕ) : ℕ :=
  Pair.unionBits q fun t => Nat.shiftLeft 1 (t^3 % q)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def residue (a b q : ℕ) : ℕ :=
  (5*b*(a^2+(q-b^2 % q))^2 + (q-(4*b^5) % q)) % q

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def pattern (q b : ℕ) : ℕ :=
  (Pair.unionBits q fun a =>
    (((cubes q >>> residue a b q) &&& 1) <<< a)) &&& Pair.low q

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rows (b q : ℕ) : ℕ :=
  Pair.copies q (3327/q+1) (pattern q (b % q))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def check (b : ℕ) : Bool :=
  Pair.allBits (fun a => a.gcd b != 1) 12 0
    (Pair.sift (rows b) AllSix.cu (Pair.low 3327 ^^^ Pair.low 1))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def block (n : ℕ) : Bool := (List.range' (1+128*n) 128).all check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def Verified : Prop := ∀ n : ℕ, n<26 → block n = true

variable {a b q x y z : ℕ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma cubes_hit (hq : 0< q) (u : ZMod q) (he : (x : ZMod q) = u^3) :
    (cubes q).testBit (x % q) := by
  letI : NeZero q := ⟨hq.ne'⟩
  have h : x % q=u.val^3 % q := by
    have hz : (x:ZMod q) = ((u.val^3 : ℕ):ZMod q) := by simp [he]
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hz
  unfold cubes
  apply Pair.unionBit (ZMod.val_lt u)
  change ((1:ℕ) <<< (u.val^3 % q)).testBit (x % q) = true
  rw [h,Nat.one_shiftLeft]
  exact Nat.testBit_two_pow_self

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma pattern_hit (hq : 0< q) {v : ℤ}
    (h : (b:ℤ)*(5*((a:ℤ)^2-b^2)^2-4*b^4)=v^3) :
    (pattern q (b % q)).testBit (a % q) := by
  let u := a % q
  let w := b % q
  have he : (residue u w q:ZMod q)=(v:ZMod q)^3 := by
    have hw := Nat.mod_lt (w^2) hq
    have hw' := Nat.mod_lt (4*w^5) hq
    unfold residue
    rw [ZMod.natCast_mod,Nat.cast_add,Nat.cast_sub hw'.le,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_add,Nat.cast_sub hw.le]
    have hv := congrArg (fun t : ℤ => (t:ZMod q)) h
    push_cast at hv
    simp only [u,w,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_mod,ZMod.natCast_self,
       Nat.cast_ofNat]
    rw [← hv]
    ring
  have he' := cubes_hit hq (x:=residue u w q) (v:ZMod q) he
  unfold residue at he'
  rw [Nat.mod_mod] at he'
  rw [pattern,Nat.testBit_and,Bool.and_eq_true]
  refine ⟨?_,Pair.testBit_low (Nat.mod_lt _ hq)⟩
  apply Pair.unionBit (Nat.mod_lt a hq)
  change (((cubes q >>> residue u w q) &&& 1) <<< u).testBit (u+0) = true
  apply Pair.shift_test
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight,add_zero]
  exact ⟨he',by decide⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma rejected (ok : Verified) (ha : 0< a) (hb : 0< b) (hu : a<3327) (hv : b<3327)
    (hc : Nat.Coprime a b) {v : ℤ}
    (h : (b:ℤ)*(5*((a:ℤ)^2-b^2)^2-4*b^4)=v^3) : False := by
  have hf (q : ℕ) (hq : q∈AllSix.cu) : (rows b q).testBit a := by
    have hp := AllSix.cu_pos q hq
    have hs : a < q*(3327/q+1) := by
      rw [mul_add,mul_one]
      have := Nat.mod_add_div 3327 q
      have := Nat.mod_lt 3327 hp
      omega
    have hl : pattern q (b % q) ≤ Pair.low q := Nat.and_le_right
    rw [Pair.low_eq] at hl
    have he : pattern q (b % q) < 2^q := by have := Nat.two_pow_pos q; omega
    rw [rows,Pair.copies_bit hp he hs]
    exact pattern_hit hp h
  have hg := Pair.sift_bit (f:=rows b) (l:=AllSix.cu) hf (AllSix.positive_bit ha hu)
  have hr := ok ((b-1)/128) (by omega)
  have hm : b ∈ List.range' (1+128*((b-1)/128)) 128 :=
    List.mem_range'.mpr ⟨(b-1) % 128,by omega,by omega⟩
  have hh := List.all_eq_true.mp hr b hm
  unfold check at hh
  have he := Pair.allBits_ok hh hg
  simp [hc.gcd_eq_one] at he

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma odd_fifth (hc : Nat.Coprime x z) (he : x^2+z^6=y^5) : Odd y := by
  have hxy : Nat.Coprime (x^2) (y^5) := by
    rw [←he,Nat.coprime_self_add_right]
    exact hc.pow 2 6
  rw [Nat.odd_iff]
  by_contra hy
  have hd : 2 ∣ y := by omega
  have hd4 : 4 ∣ y^5 := (pow_dvd_pow_of_dvd hd 2).trans (Nat.pow_dvd_pow y (by decide : 2≤5))
  have hx2 : Odd (x^2) := Nat.coprime_two_left.mp
    (Nat.Coprime.of_dvd_left ((by decide : 2 ∣ 4).trans hd4) hxy.symm)
  have hx : x % 2=1 := by
    have h := Nat.odd_iff.mp hx2
    rw [Nat.pow_mod] at h
    by_contra h'
    rw [show x % 2=0 by omega] at h
    contradiction
  have hu := Nat.mod_eq_zero_of_dvd hd4
  rw [←he,show z^6=(z^3)^2 by ring,Nat.add_mod,FctCube8.Bruin.sq_mod4,
    FctCube8.Bruin.sq_mod4,hx] at hu
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem root (hc : Nat.Coprime x z) (he : x^2+z^6=y^5) :
    ∃ w : GaussianInt, (w^5).re=x ∧ (w^5).im=(z:ℤ)^3 ∧ Zsqrtd.norm w=y := by
  let A : GaussianInt := ⟨x,(z:ℤ)^3⟩
  have hn : Zsqrtd.norm A = (y:ℤ)^5 := by
    have h : (x:ℤ)^2 + (z:ℤ)^6=(y:ℤ)^5 := by exact_mod_cast he
    rw [←h]
    simp only [A,Zsqrtd.norm_def]
    ring
  have hp : A * star A=(y:GaussianInt)^5 := by
    rw [← Zsqrtd.norm_eq_mul_conj, hn, Int.cast_pow, Int.cast_natCast]
  have hs : A + star A=((2*x:ℕ):GaussianInt) := by ext <;> simp [A,two_mul]
  have hxy : Nat.Coprime x (y^5) := by
    apply Nat.Coprime.of_dvd_left (show x ∣ x^2 by rw [sq]; exact dvd_mul_right x x)
    rw [←he,Nat.coprime_self_add_right]
    exact hc.pow 2 6
  have hco : Nat.Coprime (2*x) (y^5) :=
    ((Nat.coprime_two_left.mpr (odd_fifth hc he)).pow_right 5).mul_left hxy
  have hi : IsCoprime (A+star A) (A*star A) := by
    rw [hs,hp,←Nat.cast_pow]
    exact hco.cast
  have hi' : IsCoprime A (star A) := by
    apply IsCoprime.of_add_mul_left_left (z:=1)
    simpa using hi.of_mul_right_right
  obtain ⟨w,e,hw⟩ := exists_associated_pow_of_mul_eq_pow' hi' hp
  let u := w*(e:GaussianInt)
  have hu : u^5=A := by
    have he4 : (e:GaussianInt)^5=e := by
      rw [show (5:ℕ)=4+1 by rfl,pow_succ,FctCube8.Bruin.unit_four,one_mul]
    unfold u
    rw [mul_pow,he4,hw]
  refine ⟨u,by rw [hu],by rw [hu],?_⟩
  apply (show Odd (5:ℕ) by decide).pow_injective
  change (Zsqrtd.normMonoidHom u)^5 = (y : ℤ)^5
  rw [←map_pow,hu]
  exact hn

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem excluded (ok : Verified) (hy : 1< y) (hc : Nat.Coprime x z)
    (e : x^2+z^6=y^5) (bd : y^5<2^117) : False := by
  obtain ⟨w,hw,hz,hn⟩ := root hc e
  have hg : IsCoprime (w^5).re (w^5).im := by
    rw [hw,hz]
    exact (show IsCoprime (x:ℤ) (z:ℤ) from hc.cast).pow_right
  have hc' := gaussian_coprime w 5 (by decide) hg
  have hs : 1 < w.re^2+w.im^2 := by
    have he : w.re^2+w.im^2=(y:ℤ) := by
      rw [←hn]
      simp only [Zsqrtd.norm_def]
      ring
    rw [he]
    exact_mod_cast hy
  have hu := Int.natAbs_pos.mpr (coord_nonzero hc' hs)
  have hv := Int.natAbs_pos.mpr (coord_nonzero hc'.symm (by rw [add_comm]; exact hs))
  have ha : (w.re.natAbs:ℤ)^2=w.re^2 := by
    rw [Int.natCast_natAbs,sq_abs]
  have hb : (w.im.natAbs:ℤ)^2=w.im^2 := by
    rw [Int.natCast_natAbs,sq_abs]
  have hsum : w.re.natAbs^2+w.im.natAbs^2=y := by
    have hr : (w.re.natAbs:ℤ)^2+(w.im.natAbs:ℤ)^2=y := by
      rw [ha,hb,←hn]
      simp only [Zsqrtd.norm_def]
      ring
    exact_mod_cast hr
  have hcap : y < 3327^2 := AllSix.plain
    (show (3327^2)^5 > (2:ℕ)^117-1 by decide) (by omega : y^5 ≤ 2^117-1)
  have hu' : w.re.natAbs < 3327 :=
    AllSix.plain (t:=3327) (n:=3327^2-1) (p:=2) (by decide) (by omega)
  have hv' : w.im.natAbs < 3327 :=
    AllSix.plain (t:=3327) (n:=3327^2-1) (p:=2) (by decide) (by omega)
  have hp : Nat.Coprime w.re.natAbs w.im.natAbs := Int.isCoprime_iff_gcd_eq_one.mp hc'
  rw [fifth_im] at hz
  have he : w.im * (5*(w.re^2-w.im^2)^2-4*w.im^4)=(z:ℤ)^3 := by
    rw [←hz]
    ring
  rcases le_or_gt 0 w.im with h|h
  · apply rejected (v:=z) ok hu hv hu' hv' hp
    rw [ha,hb,Int.natCast_natAbs,abs_of_nonneg h]
    exact he
  · apply rejected (v:=-(z:ℤ)) ok hu hv hu' hv' hp
    rw [ha,hb,Int.natCast_natAbs,abs_of_neg h]
    linear_combination -he

end LargePairReview.Gauss
end

-- GaussianSlots
namespace LargePairReview.Gauss

set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot00 : block 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot01 : block 1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot02 : block 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot03 : block 3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot04 : block 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot05 : block 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot06 : block 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot07 : block 7 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot08 : block 8 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot09 : block 9 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot10 : block 10 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot11 : block 11 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot12 : block 12 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot13 : block 13 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot14 : block 14 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot15 : block 15 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot16 : block 16 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot17 : block 17 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot18 : block 18 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot19 : block 19 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot20 : block 20 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot21 : block 21 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot22 : block 22 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot23 : block 23 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot24 : block 24 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot25 : block 25 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem verified : Verified := by
  intro n hn
  interval_cases n
  · exact slot00
  · exact slot01
  · exact slot02
  · exact slot03
  · exact slot04
  · exact slot05
  · exact slot06
  · exact slot07
  · exact slot08
  · exact slot09
  · exact slot10
  · exact slot11
  · exact slot12
  · exact slot13
  · exact slot14
  · exact slot15
  · exact slot16
  · exact slot17
  · exact slot18
  · exact slot19
  · exact slot20
  · exact slot21
  · exact slot22
  · exact slot23
  · exact slot24
  · exact slot25
end LargePairReview.Gauss

-- Full56
namespace LargePairReview
open Quartic.OrderFive

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma sum_56 {x y z : ℕ} (hx : 1< x) (hy : 1< y) (hz : 1< z)
    (hxz : Nat.Coprime x z) (he : y^5+z^6=x^2) (hm : x^2<2^117) : False := by
  have hx3 : 0 < z^3 := by positivity
  have hp : 0 < y^5 := by positivity
  have h6 : (z^3)^2=z^6 := by ring
  have hl : z^3 < x := by
    by_contra! hn
    have hh := Nat.pow_le_pow_left hn 2
    omega
  have bx : x < 2^59 :=
    AllSix.plain (show 2^117-1 < ((2:ℕ)^59)^2 by decide) (by omega)
  have hs : x+z^3 < 2^70 := by omega
  rcases FctQuarticProof.split_diff (by omega : 0< x) hx3 hy (by decide : 5≤5)
      (hxz.pow_right 3) (by omega) with
    ⟨a,b,hab,ha,hb,hplus,hminus,_⟩ | ⟨a,b,hab,ha,hyab,hpair⟩
  · have hba : b< a := by
      by_contra! hn
      have hh := Nat.pow_le_pow_left hn 5
      omega
    exact sixthSmall.odd a b z ha hb hba (SixthUpper.base_bound (by omega))
      (SixthUpper.base_bound (by omega)) (by omega) hab (by omega)
  · have hb : 0 < b := by
      by_contra! h0
      rw [show b=0 by omega,mul_zero] at hyab
      omega
    rw [show (2:ℕ)^(5-1)=16 by decide] at hpair
    exact sixthSmall.dyadic a b z ha hb (SixthUpper.base_bound (by omega))
      (SixthUpper.base_bound (by omega)) (by omega) hab (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem full_56 : Cut 5 6 := by
  intro x y z hx hy hz hxy hxz hyz he
  have h := fifth_primitive hx hy hz hxy hxz hyz he
  exfalso
  rcases lt_or_ge (y^5) (z^6) with hs|hs
  · exact sixth_larger_excluded hx hy hz hxy hxz hyz he hs
  have hm := fifth_dominates (by omega) (by omega) (by decide) h hs
  rcases he with e|e|e
  · have hp : 0 < x^2 := by positivity
    omega
  · exact Gauss.excluded Gauss.verified hy hxz e (by omega)
  · exact sum_56 hx hy hz hxz e (by omega)

end LargePairReview
