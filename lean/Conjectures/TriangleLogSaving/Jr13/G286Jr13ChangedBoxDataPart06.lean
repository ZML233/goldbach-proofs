import Conjectures.TriangleLogSaving.Jr13.G286Jr13ChangedBoxDataPart05

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem changedRowChecksllllrlr : ∀ x : Fin 1, safeChangedRow (5 + x.val) = true := by
  decide +kernel

theorem changedRowChecksllllrl (x : ℕ) (hl : 4 ≤ x) (hh : x < 6) :
    safeChangedRow x = true := by
  by_cases cut : x < 5
  ·
    have hh := changedRowChecksllllrll (⟨x - 4, by omega⟩ : Fin 1)
    rwa [show 4 + (x - 4) = x by omega] at hh
  ·
    have hh := changedRowChecksllllrlr (⟨x - 5, by omega⟩ : Fin 1)
    rwa [show 5 + (x - 5) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksllllrrl : ∀ x : Fin 1, safeChangedRow (6 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksllllrrr : ∀ x : Fin 1, safeChangedRow (7 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [hx,Nat.add_zero] using changedRow7

theorem changedRowChecksllllrr (x : ℕ) (hl : 6 ≤ x) (hh : x < 8) :
    safeChangedRow x = true := by
  by_cases cut : x < 7
  ·
    have hh := changedRowChecksllllrrl (⟨x - 6, by omega⟩ : Fin 1)
    rwa [show 6 + (x - 6) = x by omega] at hh
  ·
    have hh := changedRowChecksllllrrr (⟨x - 7, by omega⟩ : Fin 1)
    rwa [show 7 + (x - 7) = x by omega] at hh

theorem changedRowChecksllllr (x : ℕ) (hl : 4 ≤ x) (hh : x < 8) :
    safeChangedRow x = true := by
  by_cases cut : x < 6
  ·
    exact changedRowChecksllllrl x hl cut
  ·
    exact changedRowChecksllllrr x (by omega) hh

theorem changedRowChecksllll (x : ℕ) (hl : 0 ≤ x) (hh : x < 8) :
    safeChangedRow x = true := by
  by_cases cut : x < 4
  ·
    exact changedRowCheckslllll x hl cut
  ·
    exact changedRowChecksllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslllrlll : ∀ x : Fin 1, safeChangedRow (8 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [hx,Nat.add_zero] using changedRow8

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslllrllr : ∀ x : Fin 1, safeChangedRow (9 + x.val) = true := by
  decide +kernel

theorem changedRowCheckslllrll (x : ℕ) (hl : 8 ≤ x) (hh : x < 10) :
    safeChangedRow x = true := by
  by_cases cut : x < 9
  ·
    have hh := changedRowCheckslllrlll (⟨x - 8, by omega⟩ : Fin 1)
    rwa [show 8 + (x - 8) = x by omega] at hh
  ·
    have hh := changedRowCheckslllrllr (⟨x - 9, by omega⟩ : Fin 1)
    rwa [show 9 + (x - 9) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslllrlrl : ∀ x : Fin 1, safeChangedRow (10 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslllrlrr : ∀ x : Fin 1, safeChangedRow (11 + x.val) = true := by
  decide +kernel

theorem changedRowCheckslllrlr (x : ℕ) (hl : 10 ≤ x) (hh : x < 12) :
    safeChangedRow x = true := by
  by_cases cut : x < 11
  ·
    have hh := changedRowCheckslllrlrl (⟨x - 10, by omega⟩ : Fin 1)
    rwa [show 10 + (x - 10) = x by omega] at hh
  ·
    have hh := changedRowCheckslllrlrr (⟨x - 11, by omega⟩ : Fin 1)
    rwa [show 11 + (x - 11) = x by omega] at hh

theorem changedRowCheckslllrl (x : ℕ) (hl : 8 ≤ x) (hh : x < 12) :
    safeChangedRow x = true := by
  by_cases cut : x < 10
  ·
    exact changedRowCheckslllrll x hl cut
  ·
    exact changedRowCheckslllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslllrrll : ∀ x : Fin 1, safeChangedRow (12 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslllrrlr : ∀ x : Fin 1, safeChangedRow (13 + x.val) = true := by
  decide +kernel

theorem changedRowCheckslllrrl (x : ℕ) (hl : 12 ≤ x) (hh : x < 14) :
    safeChangedRow x = true := by
  by_cases cut : x < 13
  ·
    have hh := changedRowCheckslllrrll (⟨x - 12, by omega⟩ : Fin 1)
    rwa [show 12 + (x - 12) = x by omega] at hh
  ·
    have hh := changedRowCheckslllrrlr (⟨x - 13, by omega⟩ : Fin 1)
    rwa [show 13 + (x - 13) = x by omega] at hh

end JR13
