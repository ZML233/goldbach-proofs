import Conjectures.TriangleLogSaving.Jr15.Board
import Conjectures.TriangleLogSaving.Jr15.Coord
import Conjectures.TriangleLogSaving.Jr15.Res
import Conjectures.TriangleLogSaving.Jr15.Lane0
import Conjectures.TriangleLogSaving.Jr15.Lane1
import Conjectures.TriangleLogSaving.Jr15.Lane2
import Conjectures.TriangleLogSaving.Jr15.Lane3

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset
open Puncture (V)

/- The potential vectors of the rows. -/
def vec (r : ℕ) : V := fun j => (co r j.val : ℤ) - (potOff j.val : ℤ)

def qNat : ℕ := 4176838373
def T : ℕ := 2 ^ 99
def F : ℕ := 2 ^ 66
def mult : ℕ := 151747624282352067146
def unitWord : ℕ := (2 ^ (136 * 2962) - 1) / (2 ^ 136 - 1)
def bias : ℕ := unitWord * (T - F)
def heads : ℕ := unitWord * T
def loc (r : ℕ) : ℕ := 136 * r + 99
def slotAt (r : ℕ) : ℕ := 2 ^ (136 * r)
def low (w r : ℕ) : ℕ := w % slotAt r
def field (w r : ℕ) : ℕ := (w >>> (136 * r)) % 2 ^ 136
def lane (j : ℕ) : ℕ := match j with
  | 0 => lane0
  | 1 => lane1
  | 2 => lane2
  | _ => lane3
def offp (j : ℕ) : ℕ := qNat * (potOff j / qNat + 1) - potOff j

def laneRule (r j : ℕ) : Bool :=
  Nat.beq (field (lane j) r) (mult * rc r j) &&
  Nat.blt (low (lane j) r * 8 * qNat) (slotAt r) &&
  Nat.beq ((co r j + offp j) % qNat) (rc r j)

/- The words, the residues and the small tables agree with the board and the potential. -/
def rowRule (r : ℕ) : Bool :=
  heads.testBit (loc r) && Nat.beq (field bias r) (T - F) && Nat.blt (low bias r * 2) (slotAt r) &&
  laneRule r 0 && laneRule r 1 && laneRule r 2 && laneRule r 3 &&
  Nat.beq (upN r) (up r) && Nat.beq (paN r) (par r) &&
  (Nat.ble r 2 || Nat.beq r 4 || !Nat.beq (rc r 3) 0)

/- Check f on lo, ..., lo + n - 1. -/
def upto (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, lo => f lo && upto f n (lo+1)

lemma upto_spec {f : ℕ → Bool} {n lo : ℕ} (h : upto f n lo = true) :
    ∀ i, lo ≤ i → i < lo + n → f i = true := by
  induction n generalizing lo with
  | zero => intro i h1 h2; omega
  | succ n ih =>
    rw [upto,Bool.and_eq_true] at h
    intro i h1 h2
    rcases h1.eq_or_lt with rfl|h1
    · exact h.1
    · exact ih h.2 i h1 (by omega)

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma row_ok0 : upto rowRule 300 0 = true := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma row_ok1 : upto rowRule 300 300 = true := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma row_ok2 : upto rowRule 300 600 = true := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma row_ok3 : upto rowRule 300 900 = true := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma row_ok4 : upto rowRule 300 1200 = true := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma row_ok5 : upto rowRule 300 1500 = true := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma row_ok6 : upto rowRule 300 1800 = true := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma row_ok7 : upto rowRule 300 2100 = true := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma row_ok8 : upto rowRule 300 2400 = true := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma row_ok9 : upto rowRule 262 2700 = true := by decide +kernel

lemma row_ok {r : ℕ} (hr : r < 2962) : rowRule r = true := by
  by_cases h0 : r < 300
  · exact upto_spec row_ok0 r (by omega) (by omega)
  by_cases h1 : r < 600
  · exact upto_spec row_ok1 r (by omega) (by omega)
  by_cases h2 : r < 900
  · exact upto_spec row_ok2 r (by omega) (by omega)
  by_cases h3 : r < 1200
  · exact upto_spec row_ok3 r (by omega) (by omega)
  by_cases h4 : r < 1500
  · exact upto_spec row_ok4 r (by omega) (by omega)
  by_cases h5 : r < 1800
  · exact upto_spec row_ok5 r (by omega) (by omega)
  by_cases h6 : r < 2100
  · exact upto_spec row_ok6 r (by omega) (by omega)
  by_cases h7 : r < 2400
  · exact upto_spec row_ok7 r (by omega) (by omega)
  by_cases h8 : r < 2700
  · exact upto_spec row_ok8 r (by omega) (by omega)
  exact upto_spec row_ok9 r (by omega) (by omega)

end TLS09.J15
