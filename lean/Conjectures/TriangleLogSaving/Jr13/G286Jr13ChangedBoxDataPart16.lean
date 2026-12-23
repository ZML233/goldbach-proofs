import Conjectures.TriangleLogSaving.Jr13.G286Jr13ChangedBoxDataPart15

namespace JR13
open Finset

theorem changedRowChecksrlrll (x : ℕ) (hl : 87 ≤ x) (hh : x < 91) :
    safeChangedRow x = true := by
  by_cases cut : x < 89
  ·
    exact changedRowChecksrlrlll x hl cut
  ·
    exact changedRowChecksrlrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrlrlrll : ∀ x : Fin 1, safeChangedRow (91 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrlrlrlr : ∀ x : Fin 1, safeChangedRow (92 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrlrlrl (x : ℕ) (hl : 91 ≤ x) (hh : x < 93) :
    safeChangedRow x = true := by
  by_cases cut : x < 92
  ·
    have hh := changedRowChecksrlrlrll (⟨x - 91, by omega⟩ : Fin 1)
    rwa [show 91 + (x - 91) = x by omega] at hh
  ·
    have hh := changedRowChecksrlrlrlr (⟨x - 92, by omega⟩ : Fin 1)
    rwa [show 92 + (x - 92) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrlrlrrl : ∀ x : Fin 1, safeChangedRow (93 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrlrlrrrl : ∀ x : Fin 1, safeChangedRow (94 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrlrlrrrr : ∀ x : Fin 1, safeChangedRow (95 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrlrlrrr (x : ℕ) (hl : 94 ≤ x) (hh : x < 96) :
    safeChangedRow x = true := by
  by_cases cut : x < 95
  ·
    have hh := changedRowChecksrlrlrrrl (⟨x - 94, by omega⟩ : Fin 1)
    rwa [show 94 + (x - 94) = x by omega] at hh
  ·
    have hh := changedRowChecksrlrlrrrr (⟨x - 95, by omega⟩ : Fin 1)
    rwa [show 95 + (x - 95) = x by omega] at hh

theorem changedRowChecksrlrlrr (x : ℕ) (hl : 93 ≤ x) (hh : x < 96) :
    safeChangedRow x = true := by
  by_cases cut : x < 94
  ·
    have hh := changedRowChecksrlrlrrl (⟨x - 93, by omega⟩ : Fin 1)
    rwa [show 93 + (x - 93) = x by omega] at hh
  ·
    exact changedRowChecksrlrlrrr x (by omega) hh

theorem changedRowChecksrlrlr (x : ℕ) (hl : 91 ≤ x) (hh : x < 96) :
    safeChangedRow x = true := by
  by_cases cut : x < 93
  ·
    exact changedRowChecksrlrlrl x hl cut
  ·
    exact changedRowChecksrlrlrr x (by omega) hh

theorem changedRowChecksrlrl (x : ℕ) (hl : 87 ≤ x) (hh : x < 96) :
    safeChangedRow x = true := by
  by_cases cut : x < 91
  ·
    exact changedRowChecksrlrll x hl cut
  ·
    exact changedRowChecksrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrlrrlll : ∀ x : Fin 1, safeChangedRow (96 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrlrrllr : ∀ x : Fin 1, safeChangedRow (97 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrlrrll (x : ℕ) (hl : 96 ≤ x) (hh : x < 98) :
    safeChangedRow x = true := by
  by_cases cut : x < 97
  ·
    have hh := changedRowChecksrlrrlll (⟨x - 96, by omega⟩ : Fin 1)
    rwa [show 96 + (x - 96) = x by omega] at hh
  ·
    have hh := changedRowChecksrlrrllr (⟨x - 97, by omega⟩ : Fin 1)
    rwa [show 97 + (x - 97) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrlrrlrl : ∀ x : Fin 1, safeChangedRow (98 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrlrrlrr : ∀ x : Fin 1, safeChangedRow (99 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrlrrlr (x : ℕ) (hl : 98 ≤ x) (hh : x < 100) :
    safeChangedRow x = true := by
  by_cases cut : x < 99
  ·
    have hh := changedRowChecksrlrrlrl (⟨x - 98, by omega⟩ : Fin 1)
    rwa [show 98 + (x - 98) = x by omega] at hh
  ·
    have hh := changedRowChecksrlrrlrr (⟨x - 99, by omega⟩ : Fin 1)
    rwa [show 99 + (x - 99) = x by omega] at hh

end JR13
