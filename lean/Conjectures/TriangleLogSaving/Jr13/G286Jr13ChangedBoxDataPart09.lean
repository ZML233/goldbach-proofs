import Conjectures.TriangleLogSaving.Jr13.G286Jr13ChangedBoxDataPart08

namespace JR13
open Finset

theorem changedRowChecksllrrrl (x : ℕ) (hl : 30 ≤ x) (hh : x < 32) :
    safeChangedRow x = true := by
  by_cases cut : x < 31
  ·
    have hh := changedRowChecksllrrrll (⟨x - 30, by omega⟩ : Fin 1)
    rwa [show 30 + (x - 30) = x by omega] at hh
  ·
    have hh := changedRowChecksllrrrlr (⟨x - 31, by omega⟩ : Fin 1)
    rwa [show 31 + (x - 31) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksllrrrrl : ∀ x : Fin 1, safeChangedRow (32 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksllrrrrrl : ∀ x : Fin 1, safeChangedRow (33 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksllrrrrrr : ∀ x : Fin 1, safeChangedRow (34 + x.val) = true := by
  decide +kernel

theorem changedRowChecksllrrrrr (x : ℕ) (hl : 33 ≤ x) (hh : x < 35) :
    safeChangedRow x = true := by
  by_cases cut : x < 34
  ·
    have hh := changedRowChecksllrrrrrl (⟨x - 33, by omega⟩ : Fin 1)
    rwa [show 33 + (x - 33) = x by omega] at hh
  ·
    have hh := changedRowChecksllrrrrrr (⟨x - 34, by omega⟩ : Fin 1)
    rwa [show 34 + (x - 34) = x by omega] at hh

theorem changedRowChecksllrrrr (x : ℕ) (hl : 32 ≤ x) (hh : x < 35) :
    safeChangedRow x = true := by
  by_cases cut : x < 33
  ·
    have hh := changedRowChecksllrrrrl (⟨x - 32, by omega⟩ : Fin 1)
    rwa [show 32 + (x - 32) = x by omega] at hh
  ·
    exact changedRowChecksllrrrrr x (by omega) hh

theorem changedRowChecksllrrr (x : ℕ) (hl : 30 ≤ x) (hh : x < 35) :
    safeChangedRow x = true := by
  by_cases cut : x < 32
  ·
    exact changedRowChecksllrrrl x hl cut
  ·
    exact changedRowChecksllrrrr x (by omega) hh

theorem changedRowChecksllrr (x : ℕ) (hl : 26 ≤ x) (hh : x < 35) :
    safeChangedRow x = true := by
  by_cases cut : x < 30
  ·
    exact changedRowChecksllrrl x hl cut
  ·
    exact changedRowChecksllrrr x (by omega) hh

theorem changedRowChecksllr (x : ℕ) (hl : 17 ≤ x) (hh : x < 35) :
    safeChangedRow x = true := by
  by_cases cut : x < 26
  ·
    exact changedRowChecksllrl x hl cut
  ·
    exact changedRowChecksllrr x (by omega) hh

theorem changedRowChecksll (x : ℕ) (hl : 0 ≤ x) (hh : x < 35) :
    safeChangedRow x = true := by
  by_cases cut : x < 17
  ·
    exact changedRowCheckslll x hl cut
  ·
    exact changedRowChecksllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrlllll : ∀ x : Fin 1, safeChangedRow (35 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrllllr : ∀ x : Fin 1, safeChangedRow (36 + x.val) = true := by
  decide +kernel

theorem changedRowCheckslrllll (x : ℕ) (hl : 35 ≤ x) (hh : x < 37) :
    safeChangedRow x = true := by
  by_cases cut : x < 36
  ·
    have hh := changedRowCheckslrlllll (⟨x - 35, by omega⟩ : Fin 1)
    rwa [show 35 + (x - 35) = x by omega] at hh
  ·
    have hh := changedRowCheckslrllllr (⟨x - 36, by omega⟩ : Fin 1)
    rwa [show 36 + (x - 36) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrlllrl : ∀ x : Fin 1, safeChangedRow (37 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrlllrr : ∀ x : Fin 1, safeChangedRow (38 + x.val) = true := by
  decide +kernel

theorem changedRowCheckslrlllr (x : ℕ) (hl : 37 ≤ x) (hh : x < 39) :
    safeChangedRow x = true := by
  by_cases cut : x < 38
  ·
    have hh := changedRowCheckslrlllrl (⟨x - 37, by omega⟩ : Fin 1)
    rwa [show 37 + (x - 37) = x by omega] at hh
  ·
    have hh := changedRowCheckslrlllrr (⟨x - 38, by omega⟩ : Fin 1)
    rwa [show 38 + (x - 38) = x by omega] at hh

theorem changedRowCheckslrlll (x : ℕ) (hl : 35 ≤ x) (hh : x < 39) :
    safeChangedRow x = true := by
  by_cases cut : x < 37
  ·
    exact changedRowCheckslrllll x hl cut
  ·
    exact changedRowCheckslrlllr x (by omega) hh

end JR13
