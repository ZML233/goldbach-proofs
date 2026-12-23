import Conjectures.TriangleLogSaving.Jr13.G286Jr13ChangedBoxDataPart13

namespace JR13
open Finset

theorem changedRowChecksrllllr (x : ℕ) (hl : 72 ≤ x) (hh : x < 74) :
    safeChangedRow x = true := by
  by_cases cut : x < 73
  ·
    have hh := changedRowChecksrllllrl (⟨x - 72, by omega⟩ : Fin 1)
    rwa [show 72 + (x - 72) = x by omega] at hh
  ·
    have hh := changedRowChecksrllllrr (⟨x - 73, by omega⟩ : Fin 1)
    rwa [show 73 + (x - 73) = x by omega] at hh

theorem changedRowChecksrllll (x : ℕ) (hl : 70 ≤ x) (hh : x < 74) :
    safeChangedRow x = true := by
  by_cases cut : x < 72
  ·
    exact changedRowChecksrlllll x hl cut
  ·
    exact changedRowChecksrllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrlllrll : ∀ x : Fin 1, safeChangedRow (74 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrlllrlr : ∀ x : Fin 1, safeChangedRow (75 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrlllrl (x : ℕ) (hl : 74 ≤ x) (hh : x < 76) :
    safeChangedRow x = true := by
  by_cases cut : x < 75
  ·
    have hh := changedRowChecksrlllrll (⟨x - 74, by omega⟩ : Fin 1)
    rwa [show 74 + (x - 74) = x by omega] at hh
  ·
    have hh := changedRowChecksrlllrlr (⟨x - 75, by omega⟩ : Fin 1)
    rwa [show 75 + (x - 75) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrlllrrl : ∀ x : Fin 1, safeChangedRow (76 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrlllrrr : ∀ x : Fin 1, safeChangedRow (77 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrlllrr (x : ℕ) (hl : 76 ≤ x) (hh : x < 78) :
    safeChangedRow x = true := by
  by_cases cut : x < 77
  ·
    have hh := changedRowChecksrlllrrl (⟨x - 76, by omega⟩ : Fin 1)
    rwa [show 76 + (x - 76) = x by omega] at hh
  ·
    have hh := changedRowChecksrlllrrr (⟨x - 77, by omega⟩ : Fin 1)
    rwa [show 77 + (x - 77) = x by omega] at hh

theorem changedRowChecksrlllr (x : ℕ) (hl : 74 ≤ x) (hh : x < 78) :
    safeChangedRow x = true := by
  by_cases cut : x < 76
  ·
    exact changedRowChecksrlllrl x hl cut
  ·
    exact changedRowChecksrlllrr x (by omega) hh

theorem changedRowChecksrlll (x : ℕ) (hl : 70 ≤ x) (hh : x < 78) :
    safeChangedRow x = true := by
  by_cases cut : x < 74
  ·
    exact changedRowChecksrllll x hl cut
  ·
    exact changedRowChecksrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrllrlll : ∀ x : Fin 1, safeChangedRow (78 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrllrllr : ∀ x : Fin 1, safeChangedRow (79 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrllrll (x : ℕ) (hl : 78 ≤ x) (hh : x < 80) :
    safeChangedRow x = true := by
  by_cases cut : x < 79
  ·
    have hh := changedRowChecksrllrlll (⟨x - 78, by omega⟩ : Fin 1)
    rwa [show 78 + (x - 78) = x by omega] at hh
  ·
    have hh := changedRowChecksrllrllr (⟨x - 79, by omega⟩ : Fin 1)
    rwa [show 79 + (x - 79) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrllrlrl : ∀ x : Fin 1, safeChangedRow (80 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrllrlrr : ∀ x : Fin 1, safeChangedRow (81 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrllrlr (x : ℕ) (hl : 80 ≤ x) (hh : x < 82) :
    safeChangedRow x = true := by
  by_cases cut : x < 81
  ·
    have hh := changedRowChecksrllrlrl (⟨x - 80, by omega⟩ : Fin 1)
    rwa [show 80 + (x - 80) = x by omega] at hh
  ·
    have hh := changedRowChecksrllrlrr (⟨x - 81, by omega⟩ : Fin 1)
    rwa [show 81 + (x - 81) = x by omega] at hh

theorem changedRowChecksrllrl (x : ℕ) (hl : 78 ≤ x) (hh : x < 82) :
    safeChangedRow x = true := by
  by_cases cut : x < 80
  ·
    exact changedRowChecksrllrll x hl cut
  ·
    exact changedRowChecksrllrlr x (by omega) hh

end JR13
