import Conjectures.TriangleLogSaving.Jr13.G286Jr13ChangedBoxDataPart17

namespace JR13
open Finset

theorem changedRowChecksrrlllr (x : ℕ) (hl : 107 ≤ x) (hh : x < 109) :
    safeChangedRow x = true := by
  by_cases cut : x < 108
  ·
    have hh := changedRowChecksrrlllrl (⟨x - 107, by omega⟩ : Fin 1)
    rwa [show 107 + (x - 107) = x by omega] at hh
  ·
    have hh := changedRowChecksrrlllrr (⟨x - 108, by omega⟩ : Fin 1)
    rwa [show 108 + (x - 108) = x by omega] at hh

theorem changedRowChecksrrlll (x : ℕ) (hl : 105 ≤ x) (hh : x < 109) :
    safeChangedRow x = true := by
  by_cases cut : x < 107
  ·
    exact changedRowChecksrrllll x hl cut
  ·
    exact changedRowChecksrrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrllrll : ∀ x : Fin 1, safeChangedRow (109 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrllrlr : ∀ x : Fin 1, safeChangedRow (110 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrrllrl (x : ℕ) (hl : 109 ≤ x) (hh : x < 111) :
    safeChangedRow x = true := by
  by_cases cut : x < 110
  ·
    have hh := changedRowChecksrrllrll (⟨x - 109, by omega⟩ : Fin 1)
    rwa [show 109 + (x - 109) = x by omega] at hh
  ·
    have hh := changedRowChecksrrllrlr (⟨x - 110, by omega⟩ : Fin 1)
    rwa [show 110 + (x - 110) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrllrrl : ∀ x : Fin 1, safeChangedRow (111 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrllrrr : ∀ x : Fin 1, safeChangedRow (112 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrrllrr (x : ℕ) (hl : 111 ≤ x) (hh : x < 113) :
    safeChangedRow x = true := by
  by_cases cut : x < 112
  ·
    have hh := changedRowChecksrrllrrl (⟨x - 111, by omega⟩ : Fin 1)
    rwa [show 111 + (x - 111) = x by omega] at hh
  ·
    have hh := changedRowChecksrrllrrr (⟨x - 112, by omega⟩ : Fin 1)
    rwa [show 112 + (x - 112) = x by omega] at hh

theorem changedRowChecksrrllr (x : ℕ) (hl : 109 ≤ x) (hh : x < 113) :
    safeChangedRow x = true := by
  by_cases cut : x < 111
  ·
    exact changedRowChecksrrllrl x hl cut
  ·
    exact changedRowChecksrrllrr x (by omega) hh

theorem changedRowChecksrrll (x : ℕ) (hl : 105 ≤ x) (hh : x < 113) :
    safeChangedRow x = true := by
  by_cases cut : x < 109
  ·
    exact changedRowChecksrrlll x hl cut
  ·
    exact changedRowChecksrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrlrlll : ∀ x : Fin 1, safeChangedRow (113 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrlrllr : ∀ x : Fin 1, safeChangedRow (114 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrrlrll (x : ℕ) (hl : 113 ≤ x) (hh : x < 115) :
    safeChangedRow x = true := by
  by_cases cut : x < 114
  ·
    have hh := changedRowChecksrrlrlll (⟨x - 113, by omega⟩ : Fin 1)
    rwa [show 113 + (x - 113) = x by omega] at hh
  ·
    have hh := changedRowChecksrrlrllr (⟨x - 114, by omega⟩ : Fin 1)
    rwa [show 114 + (x - 114) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrlrlrl : ∀ x : Fin 1, safeChangedRow (115 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrlrlrr : ∀ x : Fin 1, safeChangedRow (116 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [hx,Nat.add_zero] using changedRow116

theorem changedRowChecksrrlrlr (x : ℕ) (hl : 115 ≤ x) (hh : x < 117) :
    safeChangedRow x = true := by
  by_cases cut : x < 116
  ·
    have hh := changedRowChecksrrlrlrl (⟨x - 115, by omega⟩ : Fin 1)
    rwa [show 115 + (x - 115) = x by omega] at hh
  ·
    have hh := changedRowChecksrrlrlrr (⟨x - 116, by omega⟩ : Fin 1)
    rwa [show 116 + (x - 116) = x by omega] at hh

end JR13
