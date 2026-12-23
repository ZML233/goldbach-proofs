import Conjectures.TriangleLogSaving.Jr11.Dense

/- SPDX-License-Identifier: Apache-2.0
The subdivision of the calculation follows Je02.Dense. The tests include
the extra coordinate equations for nested readings. -/

namespace JR11Frame

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 16384 in
lemma rootPass0 : ∀ z : Fin 4, rootTest (0 + z.val) = true := by decide +kernel

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 16384 in
lemma rootPass1 : ∀ z : Fin 4, rootTest (4 + z.val) = true := by decide +kernel

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 16384 in
lemma rootPass2 : ∀ z : Fin 4, rootTest (8 + z.val) = true := by decide +kernel

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 16384 in
lemma rootPass3 : ∀ z : Fin 4, rootTest (12 + z.val) = true := by decide +kernel

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 16384 in
lemma rootPass4 : ∀ z : Fin 4, rootTest (16 + z.val) = true := by decide +kernel

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 16384 in
lemma rootPass5 : ∀ z : Fin 4, rootTest (20 + z.val) = true := by decide +kernel

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 16384 in
lemma rootPass6 : ∀ z : Fin 4, rootTest (24 + z.val) = true := by decide +kernel

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 16384 in
lemma rootPass7 : ∀ z : Fin 24, rootTest (28 + z.val) = true := by decide +kernel

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 16384 in
lemma rootPass8 : ∀ z : Fin 24, rootTest (52 + z.val) = true := by decide +kernel

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 16384 in
lemma rootPass9 : ∀ z : Fin 24, rootTest (76 + z.val) = true := by decide +kernel

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 16384 in
lemma rootPass10 : ∀ z : Fin 14, rootTest (100 + z.val) = true := by decide +kernel

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 16384 in
lemma rootPass11 : ∀ z : Fin 12, rootTest (114 + z.val) = true := by decide +kernel

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 16384 in
lemma rootPass12 : ∀ z : Fin 12, rootTest (126 + z.val) = true := by decide +kernel

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 16384 in
lemma rootPass13 : ∀ z : Fin 12, rootTest (138 + z.val) = true := by decide +kernel

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 16384 in
lemma rootPass14 : ∀ z : Fin 12, rootTest (150 + z.val) = true := by decide +kernel

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 16384 in
lemma rootPass15 : ∀ z : Fin 13, rootTest (162 + z.val) = true := by decide +kernel

lemma rootPass {i : ℕ} (hi : i < 175) : rootTest i = true := by
  by_cases h0 : i < 4
  · have h : rootTest (0 + (i - 0)) = true := rootPass0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 8
  · have h : rootTest (4 + (i - 4)) = true := rootPass1 ⟨i - 4, by omega⟩
    rwa [show 4 + (i - 4) = i by omega] at h
  by_cases h2 : i < 12
  · have h : rootTest (8 + (i - 8)) = true := rootPass2 ⟨i - 8, by omega⟩
    rwa [show 8 + (i - 8) = i by omega] at h
  by_cases h3 : i < 16
  · have h : rootTest (12 + (i - 12)) = true := rootPass3 ⟨i - 12, by omega⟩
    rwa [show 12 + (i - 12) = i by omega] at h
  by_cases h4 : i < 20
  · have h : rootTest (16 + (i - 16)) = true := rootPass4 ⟨i - 16, by omega⟩
    rwa [show 16 + (i - 16) = i by omega] at h
  by_cases h5 : i < 24
  · have h : rootTest (20 + (i - 20)) = true := rootPass5 ⟨i - 20, by omega⟩
    rwa [show 20 + (i - 20) = i by omega] at h
  by_cases h6 : i < 28
  · have h : rootTest (24 + (i - 24)) = true := rootPass6 ⟨i - 24, by omega⟩
    rwa [show 24 + (i - 24) = i by omega] at h
  by_cases h7 : i < 52
  · have h : rootTest (28 + (i - 28)) = true := rootPass7 ⟨i - 28, by omega⟩
    rwa [show 28 + (i - 28) = i by omega] at h
  by_cases h8 : i < 76
  · have h : rootTest (52 + (i - 52)) = true := rootPass8 ⟨i - 52, by omega⟩
    rwa [show 52 + (i - 52) = i by omega] at h
  by_cases h9 : i < 100
  · have h : rootTest (76 + (i - 76)) = true := rootPass9 ⟨i - 76, by omega⟩
    rwa [show 76 + (i - 76) = i by omega] at h
  by_cases h10 : i < 114
  · have h : rootTest (100 + (i - 100)) = true := rootPass10 ⟨i - 100, by omega⟩
    rwa [show 100 + (i - 100) = i by omega] at h
  by_cases h11 : i < 126
  · have h : rootTest (114 + (i - 114)) = true := rootPass11 ⟨i - 114, by omega⟩
    rwa [show 114 + (i - 114) = i by omega] at h
  by_cases h12 : i < 138
  · have h : rootTest (126 + (i - 126)) = true := rootPass12 ⟨i - 126, by omega⟩
    rwa [show 126 + (i - 126) = i by omega] at h
  by_cases h13 : i < 150
  · have h : rootTest (138 + (i - 138)) = true := rootPass13 ⟨i - 138, by omega⟩
    rwa [show 138 + (i - 138) = i by omega] at h
  by_cases h14 : i < 162
  · have h : rootTest (150 + (i - 150)) = true := rootPass14 ⟨i - 150, by omega⟩
    rwa [show 150 + (i - 150) = i by omega] at h
  have h : rootTest (162 + (i - 162)) = true := rootPass15 ⟨i - 162, by omega⟩
  rwa [show 162 + (i - 162) = i by omega] at h

end JR11Frame
