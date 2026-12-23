import Conjectures.TriangleLogSaving.Jr14.Lanes0
import Conjectures.TriangleLogSaving.Jr14.Lanes1
import Conjectures.TriangleLogSaving.Jr14.Potential

/- SPDX-License-Identifier: Apache-2.0
The recovery strategy and some finite set lemmas are adapted from the community
proof Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The tile, certificates and chain construction are new. -/

namespace TLS14
open Finset

def qNat : ℕ := 124358513
def T : ℕ := 2 ^ 86
def F : ℕ := 2 ^ 56
def mult : ℕ := 622162894914450024
def unitWord : ℕ := (2 ^ (128 * 1133) - 1) / (2 ^ 128 - 1)
def bias : ℕ := unitWord * (T - F)
def heads : ℕ := unitWord * T
def loc (r : ℕ) := 128 * r + 86
def place (r : ℕ) := 2 ^ (128 * r)
def low (w r : ℕ) := w &&& (2 ^ (128 * r) - 1)
def words : Fin 4 → ℕ := ![lane0,lane1,lane2,lane3]

def part (z : ℤ) := (z % modulus).toNat

def encoded (w d r : ℕ) : Prop :=
  (w >>> (128 * r)) % (2 ^ 128) = d

def laneRule (r : ℕ) : Prop :=
  heads.testBit (loc r) = true ∧
  encoded bias (T-F) r ∧ low bias r * 2 < place r ∧
  ∀ j : Fin 4, encoded (words j) (mult * part (vec r j)) r ∧
    low (words j) r * 8 * qNat < place r

instance (w d r : ℕ) : Decidable (encoded w d r) := by unfold encoded; infer_instance
instance (r : ℕ) : Decidable (laneRule r) := by unfold laneRule; infer_instance

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16384 in
lemma packed_ok0 : ∀ z : Fin 100, laneRule (0 + z.val) := by decide +kernel

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16384 in
lemma packed_ok1 : ∀ z : Fin 100, laneRule (100 + z.val) := by decide +kernel

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16384 in
lemma packed_ok2 : ∀ z : Fin 100, laneRule (200 + z.val) := by decide +kernel

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16384 in
lemma packed_ok3 : ∀ z : Fin 100, laneRule (300 + z.val) := by decide +kernel

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16384 in
lemma packed_ok4 : ∀ z : Fin 100, laneRule (400 + z.val) := by decide +kernel

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16384 in
lemma packed_ok5 : ∀ z : Fin 100, laneRule (500 + z.val) := by decide +kernel

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16384 in
lemma packed_ok6 : ∀ z : Fin 100, laneRule (600 + z.val) := by decide +kernel

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16384 in
lemma packed_ok7 : ∀ z : Fin 100, laneRule (700 + z.val) := by decide +kernel

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16384 in
lemma packed_ok8 : ∀ z : Fin 100, laneRule (800 + z.val) := by decide +kernel

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16384 in
lemma packed_ok9 : ∀ z : Fin 100, laneRule (900 + z.val) := by decide +kernel

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16384 in
lemma packed_ok10 : ∀ z : Fin 100, laneRule (1000 + z.val) := by decide +kernel

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16384 in
lemma packed_ok11 : ∀ z : Fin 33, laneRule (1100 + z.val) := by decide +kernel

lemma packed_ok {i : ℕ} (hi : i < 1133) : laneRule i := by
  by_cases h0 : i < 100
  · have h : laneRule (0 + (i - 0)) := packed_ok0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 200
  · have h : laneRule (100 + (i - 100)) := packed_ok1 ⟨i - 100, by omega⟩
    rwa [show 100 + (i - 100) = i by omega] at h
  by_cases h2 : i < 300
  · have h : laneRule (200 + (i - 200)) := packed_ok2 ⟨i - 200, by omega⟩
    rwa [show 200 + (i - 200) = i by omega] at h
  by_cases h3 : i < 400
  · have h : laneRule (300 + (i - 300)) := packed_ok3 ⟨i - 300, by omega⟩
    rwa [show 300 + (i - 300) = i by omega] at h
  by_cases h4 : i < 500
  · have h : laneRule (400 + (i - 400)) := packed_ok4 ⟨i - 400, by omega⟩
    rwa [show 400 + (i - 400) = i by omega] at h
  by_cases h5 : i < 600
  · have h : laneRule (500 + (i - 500)) := packed_ok5 ⟨i - 500, by omega⟩
    rwa [show 500 + (i - 500) = i by omega] at h
  by_cases h6 : i < 700
  · have h : laneRule (600 + (i - 600)) := packed_ok6 ⟨i - 600, by omega⟩
    rwa [show 600 + (i - 600) = i by omega] at h
  by_cases h7 : i < 800
  · have h : laneRule (700 + (i - 700)) := packed_ok7 ⟨i - 700, by omega⟩
    rwa [show 700 + (i - 700) = i by omega] at h
  by_cases h8 : i < 900
  · have h : laneRule (800 + (i - 800)) := packed_ok8 ⟨i - 800, by omega⟩
    rwa [show 800 + (i - 800) = i by omega] at h
  by_cases h9 : i < 1000
  · have h : laneRule (900 + (i - 900)) := packed_ok9 ⟨i - 900, by omega⟩
    rwa [show 900 + (i - 900) = i by omega] at h
  by_cases h10 : i < 1100
  · have h : laneRule (1000 + (i - 1000)) := packed_ok10 ⟨i - 1000, by omega⟩
    rwa [show 1000 + (i - 1000) = i by omega] at h
  have h : laneRule (1100 + (i - 1100)) := packed_ok11 ⟨i - 1100, by omega⟩
  rwa [show 1100 + (i - 1100) = i by omega] at h

end TLS14
