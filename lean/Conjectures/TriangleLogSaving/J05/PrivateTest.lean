import Conjectures.TriangleLogSaving.J05.Support

namespace JFive
open Finset

def merge (l : List ℕ) (f : ℕ → ℕ) := (l.map f).foldr (· ||| ·) 0
def mask (x : ℕ) : ℕ := merge (tops x) fun i => 2^i
def rivals (x i : ℕ) := merge (supp i) fun y => if x == y then 0 else mask y
def free (x i : ℕ) := (2^179-1) ^^^ rivals x i
def options (x p : ℕ) := (col x).filter fun i => (free x i).testBit p
def first (x p : ℕ) := merge (options x p) (free x)

def twice (x p q : ℕ) := ((options x p).filter fun i => (free x i).testBit q).length ≥ 2

def target (p : ℕ) := (p+98) % 179
def prior (p : ℕ) := (p+81) % 179
def testLocal (x p : ℕ) : Bool :=
  (first x p ||| 2^(target p) ||| 2^(prior p) == 2^179-1) &&
  (x == p || decide (2 ≤ ((options x p).filter fun i => (free x i).testBit (target p)).length)) &&
  (x == prior p || decide (2 ≤ ((options x p).filter fun i => (free x i).testBit (prior p)).length))

def privateB (x : ℕ) := (tops x).all (testLocal x)

lemma merge_bit (l : List ℕ) (f : ℕ → ℕ) (p : ℕ) :
    (merge l f).testBit p = true ↔ ∃ i ∈ l, (f i).testBit p = true := by
  induction l with
  | nil => simp [merge]
  | cons a l ih =>
    change (f a ||| merge l f).testBit p = true ↔ _
    simp only [Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons]
    grind

lemma mask_bit (x p : ℕ) : (mask x).testBit p = true ↔ p ∈ tops x := by
  simp [mask,merge_bit,Nat.testBit_two_pow]

lemma free_ok {x i p y : ℕ} (h : (free x i).testBit p = true)
    (hy : y < 951) (hi : i ∈ col y) (hp : p ∈ tops y) : y = x := by
  by_contra ne
  have hs : (rivals x i).testBit p = true := by
    rw [rivals,merge_bit]
    exact ⟨y,covers hy hi,by simp [Ne.symm ne,mask_bit,hp]⟩
  have lt := top_bound hp
  rw [free,Nat.testBit_xor,hs,Nat.testBit_two_pow_sub_one] at h
  simp [lt] at h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
theorem check_sample : check 20 privateB = true := by decide +kernel

end JFive
