import Conjectures.TriangleLogSaving.Jr13.G286Jr13ChangedBoxDataPart12

namespace JR13
open Finset

theorem changedRowCheckslrrrrl (x : ℕ) (hl : 65 ≤ x) (hh : x < 67) :
    safeChangedRow x = true := by
  by_cases cut : x < 66
  ·
    have hh := changedRowCheckslrrrrll (⟨x - 65, by omega⟩ : Fin 1)
    rwa [show 65 + (x - 65) = x by omega] at hh
  ·
    have hh := changedRowCheckslrrrrlr (⟨x - 66, by omega⟩ : Fin 1)
    rwa [show 66 + (x - 66) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrrrrrl : ∀ x : Fin 1, safeChangedRow (67 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrrrrrrl : ∀ x : Fin 1, safeChangedRow (68 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrrrrrrr : ∀ x : Fin 1, safeChangedRow (69 + x.val) = true := by
  decide +kernel

theorem changedRowCheckslrrrrrr (x : ℕ) (hl : 68 ≤ x) (hh : x < 70) :
    safeChangedRow x = true := by
  by_cases cut : x < 69
  ·
    have hh := changedRowCheckslrrrrrrl (⟨x - 68, by omega⟩ : Fin 1)
    rwa [show 68 + (x - 68) = x by omega] at hh
  ·
    have hh := changedRowCheckslrrrrrrr (⟨x - 69, by omega⟩ : Fin 1)
    rwa [show 69 + (x - 69) = x by omega] at hh

theorem changedRowCheckslrrrrr (x : ℕ) (hl : 67 ≤ x) (hh : x < 70) :
    safeChangedRow x = true := by
  by_cases cut : x < 68
  ·
    have hh := changedRowCheckslrrrrrl (⟨x - 67, by omega⟩ : Fin 1)
    rwa [show 67 + (x - 67) = x by omega] at hh
  ·
    exact changedRowCheckslrrrrrr x (by omega) hh

theorem changedRowCheckslrrrr (x : ℕ) (hl : 65 ≤ x) (hh : x < 70) :
    safeChangedRow x = true := by
  by_cases cut : x < 67
  ·
    exact changedRowCheckslrrrrl x hl cut
  ·
    exact changedRowCheckslrrrrr x (by omega) hh

theorem changedRowCheckslrrr (x : ℕ) (hl : 61 ≤ x) (hh : x < 70) :
    safeChangedRow x = true := by
  by_cases cut : x < 65
  ·
    exact changedRowCheckslrrrl x hl cut
  ·
    exact changedRowCheckslrrrr x (by omega) hh

theorem changedRowCheckslrr (x : ℕ) (hl : 52 ≤ x) (hh : x < 70) :
    safeChangedRow x = true := by
  by_cases cut : x < 61
  ·
    exact changedRowCheckslrrl x hl cut
  ·
    exact changedRowCheckslrrr x (by omega) hh

theorem changedRowCheckslr (x : ℕ) (hl : 35 ≤ x) (hh : x < 70) :
    safeChangedRow x = true := by
  by_cases cut : x < 52
  ·
    exact changedRowCheckslrl x hl cut
  ·
    exact changedRowCheckslrr x (by omega) hh

theorem changedRowChecksl (x : ℕ) (hl : 0 ≤ x) (hh : x < 70) :
    safeChangedRow x = true := by
  by_cases cut : x < 35
  ·
    exact changedRowChecksll x hl cut
  ·
    exact changedRowCheckslr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrllllll : ∀ x : Fin 1, safeChangedRow (70 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrlllllr : ∀ x : Fin 1, safeChangedRow (71 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrlllll (x : ℕ) (hl : 70 ≤ x) (hh : x < 72) :
    safeChangedRow x = true := by
  by_cases cut : x < 71
  ·
    have hh := changedRowChecksrllllll (⟨x - 70, by omega⟩ : Fin 1)
    rwa [show 70 + (x - 70) = x by omega] at hh
  ·
    have hh := changedRowChecksrlllllr (⟨x - 71, by omega⟩ : Fin 1)
    rwa [show 71 + (x - 71) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrllllrl : ∀ x : Fin 1, safeChangedRow (72 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [hx,Nat.add_zero] using changedRow72

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrllllrr : ∀ x : Fin 1, safeChangedRow (73 + x.val) = true := by
  decide +kernel

end JR13
