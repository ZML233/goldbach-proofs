import Conjectures.TriangleLogSaving.Jr13.G286Jr13ChangedBoxDataPart09

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrllrll : ∀ x : Fin 1, safeChangedRow (39 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrllrlr : ∀ x : Fin 1, safeChangedRow (40 + x.val) = true := by
  decide +kernel

theorem changedRowCheckslrllrl (x : ℕ) (hl : 39 ≤ x) (hh : x < 41) :
    safeChangedRow x = true := by
  by_cases cut : x < 40
  ·
    have hh := changedRowCheckslrllrll (⟨x - 39, by omega⟩ : Fin 1)
    rwa [show 39 + (x - 39) = x by omega] at hh
  ·
    have hh := changedRowCheckslrllrlr (⟨x - 40, by omega⟩ : Fin 1)
    rwa [show 40 + (x - 40) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrllrrl : ∀ x : Fin 1, safeChangedRow (41 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrllrrr : ∀ x : Fin 1, safeChangedRow (42 + x.val) = true := by
  decide +kernel

theorem changedRowCheckslrllrr (x : ℕ) (hl : 41 ≤ x) (hh : x < 43) :
    safeChangedRow x = true := by
  by_cases cut : x < 42
  ·
    have hh := changedRowCheckslrllrrl (⟨x - 41, by omega⟩ : Fin 1)
    rwa [show 41 + (x - 41) = x by omega] at hh
  ·
    have hh := changedRowCheckslrllrrr (⟨x - 42, by omega⟩ : Fin 1)
    rwa [show 42 + (x - 42) = x by omega] at hh

theorem changedRowCheckslrllr (x : ℕ) (hl : 39 ≤ x) (hh : x < 43) :
    safeChangedRow x = true := by
  by_cases cut : x < 41
  ·
    exact changedRowCheckslrllrl x hl cut
  ·
    exact changedRowCheckslrllrr x (by omega) hh

theorem changedRowCheckslrll (x : ℕ) (hl : 35 ≤ x) (hh : x < 43) :
    safeChangedRow x = true := by
  by_cases cut : x < 39
  ·
    exact changedRowCheckslrlll x hl cut
  ·
    exact changedRowCheckslrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrlrlll : ∀ x : Fin 1, safeChangedRow (43 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrlrllr : ∀ x : Fin 1, safeChangedRow (44 + x.val) = true := by
  decide +kernel

theorem changedRowCheckslrlrll (x : ℕ) (hl : 43 ≤ x) (hh : x < 45) :
    safeChangedRow x = true := by
  by_cases cut : x < 44
  ·
    have hh := changedRowCheckslrlrlll (⟨x - 43, by omega⟩ : Fin 1)
    rwa [show 43 + (x - 43) = x by omega] at hh
  ·
    have hh := changedRowCheckslrlrllr (⟨x - 44, by omega⟩ : Fin 1)
    rwa [show 44 + (x - 44) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrlrlrl : ∀ x : Fin 1, safeChangedRow (45 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrlrlrr : ∀ x : Fin 1, safeChangedRow (46 + x.val) = true := by
  decide +kernel

theorem changedRowCheckslrlrlr (x : ℕ) (hl : 45 ≤ x) (hh : x < 47) :
    safeChangedRow x = true := by
  by_cases cut : x < 46
  ·
    have hh := changedRowCheckslrlrlrl (⟨x - 45, by omega⟩ : Fin 1)
    rwa [show 45 + (x - 45) = x by omega] at hh
  ·
    have hh := changedRowCheckslrlrlrr (⟨x - 46, by omega⟩ : Fin 1)
    rwa [show 46 + (x - 46) = x by omega] at hh

theorem changedRowCheckslrlrl (x : ℕ) (hl : 43 ≤ x) (hh : x < 47) :
    safeChangedRow x = true := by
  by_cases cut : x < 45
  ·
    exact changedRowCheckslrlrll x hl cut
  ·
    exact changedRowCheckslrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrlrrll : ∀ x : Fin 1, safeChangedRow (47 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrlrrlr : ∀ x : Fin 1, safeChangedRow (48 + x.val) = true := by
  decide +kernel

theorem changedRowCheckslrlrrl (x : ℕ) (hl : 47 ≤ x) (hh : x < 49) :
    safeChangedRow x = true := by
  by_cases cut : x < 48
  ·
    have hh := changedRowCheckslrlrrll (⟨x - 47, by omega⟩ : Fin 1)
    rwa [show 47 + (x - 47) = x by omega] at hh
  ·
    have hh := changedRowCheckslrlrrlr (⟨x - 48, by omega⟩ : Fin 1)
    rwa [show 48 + (x - 48) = x by omega] at hh

end JR13
