import Conjectures.TriangleLogSaving.Jr15.Board

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset

def entry (x r : ℕ) : Prop := 2956 ≤ r → 2952 ≤ x

instance (x r : ℕ) : Decidable (entry x r) := by unfold entry; infer_instance

/- Sorted lists which split into consecutive pairs from one block of six. -/
def paired : ℕ → List ℕ → Bool
  | _, [] => true
  | _, [_] => false
  | lo, a :: b :: t => Nat.ble lo a && Nat.blt a b && Nat.beq (a / 6) (b / 6) && paired (b+1) t

def rowOK (r : ℕ) : Prop :=
  (∀ x ∈ rows r, x < 2958 ∧ (cb x).testBit r = true ∧ entry x r) ∧
  (∃ x ∈ rows r, r < 2956 → x < 2952) ∧
  (par r < 287 ∧ up r < 2962 ∧ up (up r) = par r ∧ par (up r) = par r ∧ (287 ≤ r → up r < r)) ∧
  (rb r &&& rb (up r) = rb r ∧ (287 ≤ r → rb r ≠ rb (up r))) ∧
  paired 0 (rows r) = true

instance (r : ℕ) : Decidable (rowOK r) := by unfold rowOK; infer_instance

def pointOK (x : ℕ) : Prop :=
  (∀ r ∈ cols x, r < 2962 ∧ (rb r).testBit x = true) ∧
  (parents x).card = 3 ∧
  (∀ r ∈ cols x, ∀ t ∈ cols x, par r = par t →
    r = t ∨ up r = t ∨ par r = t ∨ up t = r ∨ par t = r) ∧
  (∀ p ∈ cols x, p < 287 → ∀ q ∈ cols x, q < 287 → p ≠ q →
    shade p ≠ shade q ∧ (shade p + 3) % 7 ≠ shade q)

instance (x : ℕ) : Decidable (pointOK x) := by unfold pointOK; infer_instance

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma row_cert0 : ∀ z : Fin 300, rowOK (0 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma row_cert1 : ∀ z : Fin 300, rowOK (300 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma row_cert2 : ∀ z : Fin 300, rowOK (600 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma row_cert3 : ∀ z : Fin 300, rowOK (900 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma row_cert4 : ∀ z : Fin 300, rowOK (1200 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma row_cert5 : ∀ z : Fin 300, rowOK (1500 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma row_cert6 : ∀ z : Fin 300, rowOK (1800 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma row_cert7 : ∀ z : Fin 300, rowOK (2100 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma row_cert8 : ∀ z : Fin 300, rowOK (2400 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma row_cert9 : ∀ z : Fin 262, rowOK (2700 + z.val) := by decide +kernel

lemma row_cert {i : ℕ} (hi : i < 2962) : rowOK i := by
  by_cases h0 : i < 300
  · have h : rowOK (0 + (i - 0)) := row_cert0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 600
  · have h : rowOK (300 + (i - 300)) := row_cert1 ⟨i - 300, by omega⟩
    rwa [show 300 + (i - 300) = i by omega] at h
  by_cases h2 : i < 900
  · have h : rowOK (600 + (i - 600)) := row_cert2 ⟨i - 600, by omega⟩
    rwa [show 600 + (i - 600) = i by omega] at h
  by_cases h3 : i < 1200
  · have h : rowOK (900 + (i - 900)) := row_cert3 ⟨i - 900, by omega⟩
    rwa [show 900 + (i - 900) = i by omega] at h
  by_cases h4 : i < 1500
  · have h : rowOK (1200 + (i - 1200)) := row_cert4 ⟨i - 1200, by omega⟩
    rwa [show 1200 + (i - 1200) = i by omega] at h
  by_cases h5 : i < 1800
  · have h : rowOK (1500 + (i - 1500)) := row_cert5 ⟨i - 1500, by omega⟩
    rwa [show 1500 + (i - 1500) = i by omega] at h
  by_cases h6 : i < 2100
  · have h : rowOK (1800 + (i - 1800)) := row_cert6 ⟨i - 1800, by omega⟩
    rwa [show 1800 + (i - 1800) = i by omega] at h
  by_cases h7 : i < 2400
  · have h : rowOK (2100 + (i - 2100)) := row_cert7 ⟨i - 2100, by omega⟩
    rwa [show 2100 + (i - 2100) = i by omega] at h
  by_cases h8 : i < 2700
  · have h : rowOK (2400 + (i - 2400)) := row_cert8 ⟨i - 2400, by omega⟩
    rwa [show 2400 + (i - 2400) = i by omega] at h
  have h : rowOK (2700 + (i - 2700)) := row_cert9 ⟨i - 2700, by omega⟩
  rwa [show 2700 + (i - 2700) = i by omega] at h

end TLS09.J15
