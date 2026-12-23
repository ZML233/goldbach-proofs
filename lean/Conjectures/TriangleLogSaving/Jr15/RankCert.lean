import Conjectures.TriangleLogSaving.Jr15.Base
import Conjectures.TriangleLogSaving.Jr15.Keys

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset

/- A pair of bit sets encodes a vector over the field with three elements.
The two bits at one location are interpreted by subtraction. -/
def minusBits (a b : ℕ) := a ^^^ (a &&& b)

def plus3 (s t : ℕ × ℕ) : ℕ × ℕ :=
  let x := minusBits s.1 s.2
  let y := minusBits s.2 s.1
  let a := minusBits t.1 t.2
  let b := minusBits t.2 t.1
  (minusBits x (a ||| b) ||| minusBits a (x ||| y) ||| (y &&& b),
   minusBits y (a ||| b) ||| minusBits b (x ||| y) ||| (x &&& a))

def combine3 : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | r :: s => plus3 (key r) (combine3 s)

def keyOK (x : ℕ) : Prop :=
  (cols x).Nodup ∧ combine3 (cols x) = (if slot x < 505 then 2^slot x else 0,0) ∧
  (slot x < 505 → chosen (slot x) = x)

instance (x : ℕ) : Decidable (keyOK x) := by unfold keyOK; infer_instance

def turnOK (x : ℕ) : Prop := slot x < 505 ∨
  ((4 ≤ via x ∧ via x < 2962) ∧
   (less x = 0 ∨ (4 ≤ less x ∧ less x < 2962 ∧ rb (less x) &&& rb (via x) = rb (less x) ∧
     (rb (less x)).testBit x = false)) ∧
   (rb (via x)).testBit x = true ∧
   ∀ y ∈ rows (via x), y = x ∨ (less x ≠ 0 ∧ (rb (less x)).testBit y = true) ∨ turn y < turn x)

instance (x : ℕ) : Decidable (turnOK x) := by unfold turnOK; infer_instance

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma key_cert0 : ∀ z : Fin 500, keyOK (0 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma key_cert1 : ∀ z : Fin 500, keyOK (500 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma key_cert2 : ∀ z : Fin 500, keyOK (1000 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma key_cert3 : ∀ z : Fin 500, keyOK (1500 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma key_cert4 : ∀ z : Fin 500, keyOK (2000 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma key_cert5 : ∀ z : Fin 458, keyOK (2500 + z.val) := by decide +kernel

lemma key_cert {i : ℕ} (hi : i < 2958) : keyOK i := by
  by_cases h0 : i < 500
  · have h : keyOK (0 + (i - 0)) := key_cert0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 1000
  · have h : keyOK (500 + (i - 500)) := key_cert1 ⟨i - 500, by omega⟩
    rwa [show 500 + (i - 500) = i by omega] at h
  by_cases h2 : i < 1500
  · have h : keyOK (1000 + (i - 1000)) := key_cert2 ⟨i - 1000, by omega⟩
    rwa [show 1000 + (i - 1000) = i by omega] at h
  by_cases h3 : i < 2000
  · have h : keyOK (1500 + (i - 1500)) := key_cert3 ⟨i - 1500, by omega⟩
    rwa [show 1500 + (i - 1500) = i by omega] at h
  by_cases h4 : i < 2500
  · have h : keyOK (2000 + (i - 2000)) := key_cert4 ⟨i - 2000, by omega⟩
    rwa [show 2000 + (i - 2000) = i by omega] at h
  have h : keyOK (2500 + (i - 2500)) := key_cert5 ⟨i - 2500, by omega⟩
  rwa [show 2500 + (i - 2500) = i by omega] at h

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma turn_cert0 : ∀ z : Fin 500, turnOK (0 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma turn_cert1 : ∀ z : Fin 500, turnOK (500 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma turn_cert2 : ∀ z : Fin 500, turnOK (1000 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma turn_cert3 : ∀ z : Fin 500, turnOK (1500 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma turn_cert4 : ∀ z : Fin 500, turnOK (2000 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma turn_cert5 : ∀ z : Fin 458, turnOK (2500 + z.val) := by decide +kernel

lemma turn_cert {i : ℕ} (hi : i < 2958) : turnOK i := by
  by_cases h0 : i < 500
  · have h : turnOK (0 + (i - 0)) := turn_cert0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 1000
  · have h : turnOK (500 + (i - 500)) := turn_cert1 ⟨i - 500, by omega⟩
    rwa [show 500 + (i - 500) = i by omega] at h
  by_cases h2 : i < 1500
  · have h : turnOK (1000 + (i - 1000)) := turn_cert2 ⟨i - 1000, by omega⟩
    rwa [show 1000 + (i - 1000) = i by omega] at h
  by_cases h3 : i < 2000
  · have h : turnOK (1500 + (i - 1500)) := turn_cert3 ⟨i - 1500, by omega⟩
    rwa [show 1500 + (i - 1500) = i by omega] at h
  by_cases h4 : i < 2500
  · have h : turnOK (2000 + (i - 2000)) := turn_cert4 ⟨i - 2000, by omega⟩
    rwa [show 2000 + (i - 2000) = i by omega] at h
  have h : turnOK (2500 + (i - 2500)) := turn_cert5 ⟨i - 2500, by omega⟩
  rwa [show 2500 + (i - 2500) = i by omega] at h

end TLS09.J15
