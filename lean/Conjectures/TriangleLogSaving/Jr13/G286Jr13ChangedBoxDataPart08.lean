import Conjectures.TriangleLogSaving.Jr13.G286Jr13ChangedBoxDataPart07

namespace JR13
open Finset

theorem changedRowChecksllrlrl (x : ℕ) (hl : 21 ≤ x) (hh : x < 23) :
    safeChangedRow x = true := by
  by_cases cut : x < 22
  ·
    have hh := changedRowChecksllrlrll (⟨x - 21, by omega⟩ : Fin 1)
    rwa [show 21 + (x - 21) = x by omega] at hh
  ·
    have hh := changedRowChecksllrlrlr (⟨x - 22, by omega⟩ : Fin 1)
    rwa [show 22 + (x - 22) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksllrlrrl : ∀ x : Fin 1, safeChangedRow (23 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksllrlrrrl : ∀ x : Fin 1, safeChangedRow (24 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksllrlrrrr : ∀ x : Fin 1, safeChangedRow (25 + x.val) = true := by
  decide +kernel

theorem changedRowChecksllrlrrr (x : ℕ) (hl : 24 ≤ x) (hh : x < 26) :
    safeChangedRow x = true := by
  by_cases cut : x < 25
  ·
    have hh := changedRowChecksllrlrrrl (⟨x - 24, by omega⟩ : Fin 1)
    rwa [show 24 + (x - 24) = x by omega] at hh
  ·
    have hh := changedRowChecksllrlrrrr (⟨x - 25, by omega⟩ : Fin 1)
    rwa [show 25 + (x - 25) = x by omega] at hh

theorem changedRowChecksllrlrr (x : ℕ) (hl : 23 ≤ x) (hh : x < 26) :
    safeChangedRow x = true := by
  by_cases cut : x < 24
  ·
    have hh := changedRowChecksllrlrrl (⟨x - 23, by omega⟩ : Fin 1)
    rwa [show 23 + (x - 23) = x by omega] at hh
  ·
    exact changedRowChecksllrlrrr x (by omega) hh

theorem changedRowChecksllrlr (x : ℕ) (hl : 21 ≤ x) (hh : x < 26) :
    safeChangedRow x = true := by
  by_cases cut : x < 23
  ·
    exact changedRowChecksllrlrl x hl cut
  ·
    exact changedRowChecksllrlrr x (by omega) hh

theorem changedRowChecksllrl (x : ℕ) (hl : 17 ≤ x) (hh : x < 26) :
    safeChangedRow x = true := by
  by_cases cut : x < 21
  ·
    exact changedRowChecksllrll x hl cut
  ·
    exact changedRowChecksllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksllrrlll : ∀ x : Fin 1, safeChangedRow (26 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksllrrllr : ∀ x : Fin 1, safeChangedRow (27 + x.val) = true := by
  decide +kernel

theorem changedRowChecksllrrll (x : ℕ) (hl : 26 ≤ x) (hh : x < 28) :
    safeChangedRow x = true := by
  by_cases cut : x < 27
  ·
    have hh := changedRowChecksllrrlll (⟨x - 26, by omega⟩ : Fin 1)
    rwa [show 26 + (x - 26) = x by omega] at hh
  ·
    have hh := changedRowChecksllrrllr (⟨x - 27, by omega⟩ : Fin 1)
    rwa [show 27 + (x - 27) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksllrrlrl : ∀ x : Fin 1, safeChangedRow (28 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksllrrlrr : ∀ x : Fin 1, safeChangedRow (29 + x.val) = true := by
  decide +kernel

theorem changedRowChecksllrrlr (x : ℕ) (hl : 28 ≤ x) (hh : x < 30) :
    safeChangedRow x = true := by
  by_cases cut : x < 29
  ·
    have hh := changedRowChecksllrrlrl (⟨x - 28, by omega⟩ : Fin 1)
    rwa [show 28 + (x - 28) = x by omega] at hh
  ·
    have hh := changedRowChecksllrrlrr (⟨x - 29, by omega⟩ : Fin 1)
    rwa [show 29 + (x - 29) = x by omega] at hh

theorem changedRowChecksllrrl (x : ℕ) (hl : 26 ≤ x) (hh : x < 30) :
    safeChangedRow x = true := by
  by_cases cut : x < 28
  ·
    exact changedRowChecksllrrll x hl cut
  ·
    exact changedRowChecksllrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksllrrrll : ∀ x : Fin 1, safeChangedRow (30 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [hx,Nat.add_zero] using changedRow30

set_option maxHeartbeats 30000000 in
theorem changedRowChecksllrrrlr : ∀ x : Fin 1, safeChangedRow (31 + x.val) = true := by
  decide +kernel

end JR13
