import Conjectures.TriangleLogSaving.Je01

-- The inverse of the unpunctured design, the 128-bit layout and the
-- high-bit test are from carl-joseph-lee's verified JE01 proof.
-- Here the four deleted positions and the determinants being certified differ.
open Finset Puncture
namespace TwoHoles

def deleted : Finset ℕ := {105,107,117,158}
def D := I \ deleted
def row (i : ℕ) := R i ∩ D
def H := I.image row

def gap (l : Fin 4) := [105,107,117,158].getD l.val 0
def v (i : ℕ) (l : Fin 4) : ℤ := adj (gap l) i
def packed (l : Fin 4) : ℤ := (List.range 175).foldr (fun i n => v i l + 2^128*n) 0
def quot (r : ℕ) (l : Fin 4) := (packed l + high r)/(2*high r)
def rest (r : ℕ) (l : Fin 4) := packed l - 2*high r * quot r l - width r * v r l

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
lemma tail_bound : ∀ r : Fin 175, ∀ l : Fin 4, |rest r l| * 2^90 ≤ width r := by
  decide +kernel

lemma no_spill {r : ℕ} (hr : r ∈ I) {a : V} (ha : small a) :
    |2 * bil a (rest r)| ≤ width r := by
  have le (l : Fin 4) : |a l * rest r l| * 8 ≤ width r := by
    rw [abs_mul]
    have g := mul_le_mul_of_nonneg_right (ha l) (abs_nonneg (rest r l))
    have h : |rest r l| * 2^90 ≤ width r := tail_bound ⟨r,mem_range.mp hr⟩ l
    linarith only [g,h,abs_nonneg (rest r l)]
  have e (l : Fin 4) := abs_le.mp (show |a l * rest r l| ≤ width r / 8 from
    (Int.le_ediv_iff_mul_le (by decide : (0:ℤ) < 8)).mpr (le l))
  unfold bil
  rw [abs_le]
  constructor <;> linarith only [e 0,e 1,e 2,e 3,Int.emod_nonneg (width r) (by decide : (8:ℤ) ≠ 0),
    Int.emod_add_mul_ediv (width r) 8]

def mask4 (a : V) := (bias + 2*bil a packed).toNat &&& (bias - 2*bil a packed).toNat &&& heads
def safe (a : V) : Prop := small a ∧ 0 ≤ bias + 2*bil a packed ∧ 0 ≤ bias - 2*bil a packed
instance (a : V) : Decidable (safe a) := by unfold safe; infer_instance

-- A zero dot product sets the high bit in both signed copies.
lemma zero_mark {r : ℕ} (hr : r ∈ I) {a : V} (ha : safe a)
    (hz : bil a (v r) = 0) : (mask4 a).testBit (pos r) = true := by
  have h : digitOK r := digit_valid ⟨r,mem_range.mp hr⟩
  have eq : bil a packed = bil a (rest r) + 2*high r*bil a (quot r) := by
    calc
      _ = bil a (rest r) + 2*high r*bil a (quot r) + width r * bil a (v r) := by
        unfold bil rest; ring
      _ = _ := by rw [hz,mul_zero,add_zero]
  have hq := Int.emod_add_mul_ediv bias (2*high r)
  have hd := abs_le.mp (no_spill hr ha.1)
  have hh : 3*width r < high r := by
    rw [high_eq]
    exact mul_lt_mul_of_pos_right (by decide) (by unfold width; positivity)
  have hp : high r = 2^(pos r) := rfl
  have L : (bias + 2*bil a packed).toNat.testBit (pos r) = true := by
    apply upper_bit (y:=bias % (2*high r) + 2*bil a (rest r))
      (h:=bias/(2*high r)+2*bil a (quot r)) ha.2.1
    · rw [← hp,eq]; linear_combination -hq
    · rw [← hp]; linarith only [h.2.1,hd]
    · rw [← hp]; linarith only [h.2.2.1,hd,hh]
  have M : (bias - 2*bil a packed).toNat.testBit (pos r) = true := by
    apply upper_bit (y:=bias % (2*high r) - 2*bil a (rest r))
      (h:=bias/(2*high r)-2*bil a (quot r)) ha.2.2
    · rw [← hp,eq]; linear_combination -hq
    · rw [← hp]; linarith only [h.2.1,hd]
    · rw [← hp]; linarith only [h.2.2.1,hd,hh]
  rw [mask4,Nat.testBit_and,Nat.testBit_and,L,M,h.1]
  rfl

def checkLine (a : V) (exception : ℕ) :=
  decide (safe a) && ((mask4 a ||| exception) == exception)

lemma checked {a : V} {z r : ℕ} (ok : checkLine a z = true) (hr : r ∈ I)
    (zero : bil a (v r) = 0) : z.testBit (pos r) = true := by
  rw [checkLine,Bool.and_eq_true] at ok
  obtain ⟨s,t⟩ := ok
  have mark := zero_mark hr (of_decide_eq_true s) zero
  have e : mask4 a ||| z = z := beq_iff_eq.mp t
  rw [← e,Nat.testBit_or,mark]
  rfl

def flag (i : ℕ) := token i false
lemma flag_iff {i r : ℕ} : (flag i).testBit (pos r) = true ↔ r = i := by
  rw [flag,token_ok]
  simp [bundle]

def basis : V := ![0,0,0,1]
def checkPair (i j : ℕ) :=
  checkLine (normal (v i) (v j) basis) (flag i ||| flag j)

def checkRoot (i : ℕ) :=
  (List.range 175).all fun j => decide (j ≤ i) || checkPair i j

def checkTri (i j k : ℕ) :=
  checkLine (normal (v i) (v j) (v k))
    (flag i ||| flag j ||| flag k ||| flag 77 ||| flag 174)

def checkStars (i : ℕ) : Bool :=
  let js := (List.range 175).filter (later i)
  js.all fun j => js.all fun k => !(later j k) || checkTri i j k

end TwoHoles
