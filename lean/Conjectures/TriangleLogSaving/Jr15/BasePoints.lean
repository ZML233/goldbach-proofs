import Conjectures.TriangleLogSaving.Jr15.BaseRows

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma point_cert0 : ∀ z : Fin 300, pointOK (0 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma point_cert1 : ∀ z : Fin 300, pointOK (300 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma point_cert2 : ∀ z : Fin 300, pointOK (600 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma point_cert3 : ∀ z : Fin 300, pointOK (900 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma point_cert4 : ∀ z : Fin 300, pointOK (1200 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma point_cert5 : ∀ z : Fin 300, pointOK (1500 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma point_cert6 : ∀ z : Fin 300, pointOK (1800 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma point_cert7 : ∀ z : Fin 300, pointOK (2100 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma point_cert8 : ∀ z : Fin 300, pointOK (2400 + z.val) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 65536 in
lemma point_cert9 : ∀ z : Fin 258, pointOK (2700 + z.val) := by decide +kernel

lemma point_cert {i : ℕ} (hi : i < 2958) : pointOK i := by
  by_cases h0 : i < 300
  · have h : pointOK (0 + (i - 0)) := point_cert0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 600
  · have h : pointOK (300 + (i - 300)) := point_cert1 ⟨i - 300, by omega⟩
    rwa [show 300 + (i - 300) = i by omega] at h
  by_cases h2 : i < 900
  · have h : pointOK (600 + (i - 600)) := point_cert2 ⟨i - 600, by omega⟩
    rwa [show 600 + (i - 600) = i by omega] at h
  by_cases h3 : i < 1200
  · have h : pointOK (900 + (i - 900)) := point_cert3 ⟨i - 900, by omega⟩
    rwa [show 900 + (i - 900) = i by omega] at h
  by_cases h4 : i < 1500
  · have h : pointOK (1200 + (i - 1200)) := point_cert4 ⟨i - 1200, by omega⟩
    rwa [show 1200 + (i - 1200) = i by omega] at h
  by_cases h5 : i < 1800
  · have h : pointOK (1500 + (i - 1500)) := point_cert5 ⟨i - 1500, by omega⟩
    rwa [show 1500 + (i - 1500) = i by omega] at h
  by_cases h6 : i < 2100
  · have h : pointOK (1800 + (i - 1800)) := point_cert6 ⟨i - 1800, by omega⟩
    rwa [show 1800 + (i - 1800) = i by omega] at h
  by_cases h7 : i < 2400
  · have h : pointOK (2100 + (i - 2100)) := point_cert7 ⟨i - 2100, by omega⟩
    rwa [show 2100 + (i - 2100) = i by omega] at h
  by_cases h8 : i < 2700
  · have h : pointOK (2400 + (i - 2400)) := point_cert8 ⟨i - 2400, by omega⟩
    rwa [show 2400 + (i - 2400) = i by omega] at h
  have h : pointOK (2700 + (i - 2700)) := point_cert9 ⟨i - 2700, by omega⟩
  rwa [show 2700 + (i - 2700) = i by omega] at h

end TLS09.J15
