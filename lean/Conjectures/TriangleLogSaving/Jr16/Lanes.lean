import Conjectures.TriangleLogSaving.Je09.Packed
import Conjectures.TriangleLogSaving.Jr16.Lanes0
import Conjectures.TriangleLogSaving.Jr16.Lanes1
import Conjectures.TriangleLogSaving.Jr16.Residue
import Conjectures.TriangleLogSaving.Jr16.Potential

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset

def laneAt (w c r : ℕ) : Prop :=
  encoded w (mult * c) r ∧ low w r * 8 * qNat < place r

instance (w c r : ℕ) : Decidable (laneAt w c r) := by unfold laneAt; infer_instance

/- The residue table agrees with the potentials and with the packed words. -/
def resRule (r : ℕ) : Prop :=
  (laneAt laneX (rc r 0) r ∧ laneAt laneY (rc r 1) r ∧ laneAt laneZ (rc r 2) r ∧
    laneAt laneA (rc r 3) r ∧ laneAt laneB (rc r 4) r) ∧
  (rc r 0 : ℤ) = vecA r 0 % 124358513 ∧ (rc r 1 : ℤ) = vecA r 1 % 124358513 ∧
  (rc r 2 : ℤ) = vecA r 2 % 124358513 ∧ (rc r 3 : ℤ) = vecA r 3 % 124358513 ∧
  (rc r 4 : ℤ) = vecB r 3 % 124358513

instance (r : ℕ) : Decidable (resRule r) := by unfold resRule; infer_instance

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16384 in
lemma res_ok0 : ∀ z : Fin 100, resRule (0 + z.val) := by decide +kernel

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16384 in
lemma res_ok1 : ∀ z : Fin 100, resRule (100 + z.val) := by decide +kernel

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16384 in
lemma res_ok2 : ∀ z : Fin 100, resRule (200 + z.val) := by decide +kernel

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16384 in
lemma res_ok3 : ∀ z : Fin 100, resRule (300 + z.val) := by decide +kernel

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16384 in
lemma res_ok4 : ∀ z : Fin 100, resRule (400 + z.val) := by decide +kernel

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16384 in
lemma res_ok5 : ∀ z : Fin 100, resRule (500 + z.val) := by decide +kernel

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16384 in
lemma res_ok6 : ∀ z : Fin 100, resRule (600 + z.val) := by decide +kernel

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16384 in
lemma res_ok7 : ∀ z : Fin 100, resRule (700 + z.val) := by decide +kernel

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16384 in
lemma res_ok8 : ∀ z : Fin 100, resRule (800 + z.val) := by decide +kernel

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16384 in
lemma res_ok9 : ∀ z : Fin 100, resRule (900 + z.val) := by decide +kernel

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16384 in
lemma res_ok10 : ∀ z : Fin 100, resRule (1000 + z.val) := by decide +kernel

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16384 in
lemma res_ok11 : ∀ z : Fin 31, resRule (1100 + z.val) := by decide +kernel

lemma res_ok {i : ℕ} (hi : i < 1131) : resRule i := by
  by_cases h0 : i < 100
  · have h : resRule (0 + (i - 0)) := res_ok0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 200
  · have h : resRule (100 + (i - 100)) := res_ok1 ⟨i - 100, by omega⟩
    rwa [show 100 + (i - 100) = i by omega] at h
  by_cases h2 : i < 300
  · have h : resRule (200 + (i - 200)) := res_ok2 ⟨i - 200, by omega⟩
    rwa [show 200 + (i - 200) = i by omega] at h
  by_cases h3 : i < 400
  · have h : resRule (300 + (i - 300)) := res_ok3 ⟨i - 300, by omega⟩
    rwa [show 300 + (i - 300) = i by omega] at h
  by_cases h4 : i < 500
  · have h : resRule (400 + (i - 400)) := res_ok4 ⟨i - 400, by omega⟩
    rwa [show 400 + (i - 400) = i by omega] at h
  by_cases h5 : i < 600
  · have h : resRule (500 + (i - 500)) := res_ok5 ⟨i - 500, by omega⟩
    rwa [show 500 + (i - 500) = i by omega] at h
  by_cases h6 : i < 700
  · have h : resRule (600 + (i - 600)) := res_ok6 ⟨i - 600, by omega⟩
    rwa [show 600 + (i - 600) = i by omega] at h
  by_cases h7 : i < 800
  · have h : resRule (700 + (i - 700)) := res_ok7 ⟨i - 700, by omega⟩
    rwa [show 700 + (i - 700) = i by omega] at h
  by_cases h8 : i < 900
  · have h : resRule (800 + (i - 800)) := res_ok8 ⟨i - 800, by omega⟩
    rwa [show 800 + (i - 800) = i by omega] at h
  by_cases h9 : i < 1000
  · have h : resRule (900 + (i - 900)) := res_ok9 ⟨i - 900, by omega⟩
    rwa [show 900 + (i - 900) = i by omega] at h
  by_cases h10 : i < 1100
  · have h : resRule (1000 + (i - 1000)) := res_ok10 ⟨i - 1000, by omega⟩
    rwa [show 1000 + (i - 1000) = i by omega] at h
  have h : resRule (1100 + (i - 1100)) := res_ok11 ⟨i - 1100, by omega⟩
  rwa [show 1100 + (i - 1100) = i by omega] at h

end TLS09.J16
