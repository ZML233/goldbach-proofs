import Conjectures.TriangleLogSaving.Jr13.G286Jr13ChangedBoxDataPart14

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrllrrll : ∀ x : Fin 1, safeChangedRow (82 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrllrrlr : ∀ x : Fin 1, safeChangedRow (83 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrllrrl (x : ℕ) (hl : 82 ≤ x) (hh : x < 84) :
    safeChangedRow x = true := by
  by_cases cut : x < 83
  ·
    have hh := changedRowChecksrllrrll (⟨x - 82, by omega⟩ : Fin 1)
    rwa [show 82 + (x - 82) = x by omega] at hh
  ·
    have hh := changedRowChecksrllrrlr (⟨x - 83, by omega⟩ : Fin 1)
    rwa [show 83 + (x - 83) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrllrrrl : ∀ x : Fin 1, safeChangedRow (84 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrllrrrrl : ∀ x : Fin 1, safeChangedRow (85 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrllrrrrr : ∀ x : Fin 1, safeChangedRow (86 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrllrrrr (x : ℕ) (hl : 85 ≤ x) (hh : x < 87) :
    safeChangedRow x = true := by
  by_cases cut : x < 86
  ·
    have hh := changedRowChecksrllrrrrl (⟨x - 85, by omega⟩ : Fin 1)
    rwa [show 85 + (x - 85) = x by omega] at hh
  ·
    have hh := changedRowChecksrllrrrrr (⟨x - 86, by omega⟩ : Fin 1)
    rwa [show 86 + (x - 86) = x by omega] at hh

theorem changedRowChecksrllrrr (x : ℕ) (hl : 84 ≤ x) (hh : x < 87) :
    safeChangedRow x = true := by
  by_cases cut : x < 85
  ·
    have hh := changedRowChecksrllrrrl (⟨x - 84, by omega⟩ : Fin 1)
    rwa [show 84 + (x - 84) = x by omega] at hh
  ·
    exact changedRowChecksrllrrrr x (by omega) hh

theorem changedRowChecksrllrr (x : ℕ) (hl : 82 ≤ x) (hh : x < 87) :
    safeChangedRow x = true := by
  by_cases cut : x < 84
  ·
    exact changedRowChecksrllrrl x hl cut
  ·
    exact changedRowChecksrllrrr x (by omega) hh

theorem changedRowChecksrllr (x : ℕ) (hl : 78 ≤ x) (hh : x < 87) :
    safeChangedRow x = true := by
  by_cases cut : x < 82
  ·
    exact changedRowChecksrllrl x hl cut
  ·
    exact changedRowChecksrllrr x (by omega) hh

theorem changedRowChecksrll (x : ℕ) (hl : 70 ≤ x) (hh : x < 87) :
    safeChangedRow x = true := by
  by_cases cut : x < 78
  ·
    exact changedRowChecksrlll x hl cut
  ·
    exact changedRowChecksrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrlrllll : ∀ x : Fin 1, safeChangedRow (87 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [hx,Nat.add_zero] using changedRow87

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrlrlllr : ∀ x : Fin 1, safeChangedRow (88 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrlrlll (x : ℕ) (hl : 87 ≤ x) (hh : x < 89) :
    safeChangedRow x = true := by
  by_cases cut : x < 88
  ·
    have hh := changedRowChecksrlrllll (⟨x - 87, by omega⟩ : Fin 1)
    rwa [show 87 + (x - 87) = x by omega] at hh
  ·
    have hh := changedRowChecksrlrlllr (⟨x - 88, by omega⟩ : Fin 1)
    rwa [show 88 + (x - 88) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrlrllrl : ∀ x : Fin 1, safeChangedRow (89 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrlrllrr : ∀ x : Fin 1, safeChangedRow (90 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrlrllr (x : ℕ) (hl : 89 ≤ x) (hh : x < 91) :
    safeChangedRow x = true := by
  by_cases cut : x < 90
  ·
    have hh := changedRowChecksrlrllrl (⟨x - 89, by omega⟩ : Fin 1)
    rwa [show 89 + (x - 89) = x by omega] at hh
  ·
    have hh := changedRowChecksrlrllrr (⟨x - 90, by omega⟩ : Fin 1)
    rwa [show 90 + (x - 90) = x by omega] at hh

end JR13
