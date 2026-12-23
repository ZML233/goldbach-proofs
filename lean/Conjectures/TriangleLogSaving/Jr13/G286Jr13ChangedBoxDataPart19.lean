import Conjectures.TriangleLogSaving.Jr13.G286Jr13ChangedBoxDataPart18

namespace JR13
open Finset

theorem changedRowChecksrrlrl (x : ℕ) (hl : 113 ≤ x) (hh : x < 117) :
    safeChangedRow x = true := by
  by_cases cut : x < 115
  ·
    exact changedRowChecksrrlrll x hl cut
  ·
    exact changedRowChecksrrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrlrrll : ∀ x : Fin 1, safeChangedRow (117 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [hx,Nat.add_zero] using changedRow117

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrlrrlr : ∀ x : Fin 1, safeChangedRow (118 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrrlrrl (x : ℕ) (hl : 117 ≤ x) (hh : x < 119) :
    safeChangedRow x = true := by
  by_cases cut : x < 118
  ·
    have hh := changedRowChecksrrlrrll (⟨x - 117, by omega⟩ : Fin 1)
    rwa [show 117 + (x - 117) = x by omega] at hh
  ·
    have hh := changedRowChecksrrlrrlr (⟨x - 118, by omega⟩ : Fin 1)
    rwa [show 118 + (x - 118) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrlrrrl : ∀ x : Fin 1, safeChangedRow (119 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [hx,Nat.add_zero] using changedRow119

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrlrrrrl : ∀ x : Fin 1, safeChangedRow (120 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrlrrrrr : ∀ x : Fin 1, safeChangedRow (121 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrrlrrrr (x : ℕ) (hl : 120 ≤ x) (hh : x < 122) :
    safeChangedRow x = true := by
  by_cases cut : x < 121
  ·
    have hh := changedRowChecksrrlrrrrl (⟨x - 120, by omega⟩ : Fin 1)
    rwa [show 120 + (x - 120) = x by omega] at hh
  ·
    have hh := changedRowChecksrrlrrrrr (⟨x - 121, by omega⟩ : Fin 1)
    rwa [show 121 + (x - 121) = x by omega] at hh

theorem changedRowChecksrrlrrr (x : ℕ) (hl : 119 ≤ x) (hh : x < 122) :
    safeChangedRow x = true := by
  by_cases cut : x < 120
  ·
    have hh := changedRowChecksrrlrrrl (⟨x - 119, by omega⟩ : Fin 1)
    rwa [show 119 + (x - 119) = x by omega] at hh
  ·
    exact changedRowChecksrrlrrrr x (by omega) hh

theorem changedRowChecksrrlrr (x : ℕ) (hl : 117 ≤ x) (hh : x < 122) :
    safeChangedRow x = true := by
  by_cases cut : x < 119
  ·
    exact changedRowChecksrrlrrl x hl cut
  ·
    exact changedRowChecksrrlrrr x (by omega) hh

theorem changedRowChecksrrlr (x : ℕ) (hl : 113 ≤ x) (hh : x < 122) :
    safeChangedRow x = true := by
  by_cases cut : x < 117
  ·
    exact changedRowChecksrrlrl x hl cut
  ·
    exact changedRowChecksrrlrr x (by omega) hh

theorem changedRowChecksrrl (x : ℕ) (hl : 105 ≤ x) (hh : x < 122) :
    safeChangedRow x = true := by
  by_cases cut : x < 113
  ·
    exact changedRowChecksrrll x hl cut
  ·
    exact changedRowChecksrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrrllll : ∀ x : Fin 1, safeChangedRow (122 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrrlllr : ∀ x : Fin 1, safeChangedRow (123 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrrrlll (x : ℕ) (hl : 122 ≤ x) (hh : x < 124) :
    safeChangedRow x = true := by
  by_cases cut : x < 123
  ·
    have hh := changedRowChecksrrrllll (⟨x - 122, by omega⟩ : Fin 1)
    rwa [show 122 + (x - 122) = x by omega] at hh
  ·
    have hh := changedRowChecksrrrlllr (⟨x - 123, by omega⟩ : Fin 1)
    rwa [show 123 + (x - 123) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrrllrl : ∀ x : Fin 1, safeChangedRow (124 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrrllrr : ∀ x : Fin 1, safeChangedRow (125 + x.val) = true := by
  decide +kernel

end JR13
