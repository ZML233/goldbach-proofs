import Conjectures.TriangleLogSaving.Jr13.G286Jr13ChangedBoxDataPart16

namespace JR13
open Finset

theorem changedRowChecksrlrrl (x : ℕ) (hl : 96 ≤ x) (hh : x < 100) :
    safeChangedRow x = true := by
  by_cases cut : x < 98
  ·
    exact changedRowChecksrlrrll x hl cut
  ·
    exact changedRowChecksrlrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrlrrrll : ∀ x : Fin 1, safeChangedRow (100 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrlrrrlr : ∀ x : Fin 1, safeChangedRow (101 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrlrrrl (x : ℕ) (hl : 100 ≤ x) (hh : x < 102) :
    safeChangedRow x = true := by
  by_cases cut : x < 101
  ·
    have hh := changedRowChecksrlrrrll (⟨x - 100, by omega⟩ : Fin 1)
    rwa [show 100 + (x - 100) = x by omega] at hh
  ·
    have hh := changedRowChecksrlrrrlr (⟨x - 101, by omega⟩ : Fin 1)
    rwa [show 101 + (x - 101) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrlrrrrl : ∀ x : Fin 1, safeChangedRow (102 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrlrrrrrl : ∀ x : Fin 1, safeChangedRow (103 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [hx,Nat.add_zero] using changedRow103

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrlrrrrrr : ∀ x : Fin 1, safeChangedRow (104 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrlrrrrr (x : ℕ) (hl : 103 ≤ x) (hh : x < 105) :
    safeChangedRow x = true := by
  by_cases cut : x < 104
  ·
    have hh := changedRowChecksrlrrrrrl (⟨x - 103, by omega⟩ : Fin 1)
    rwa [show 103 + (x - 103) = x by omega] at hh
  ·
    have hh := changedRowChecksrlrrrrrr (⟨x - 104, by omega⟩ : Fin 1)
    rwa [show 104 + (x - 104) = x by omega] at hh

theorem changedRowChecksrlrrrr (x : ℕ) (hl : 102 ≤ x) (hh : x < 105) :
    safeChangedRow x = true := by
  by_cases cut : x < 103
  ·
    have hh := changedRowChecksrlrrrrl (⟨x - 102, by omega⟩ : Fin 1)
    rwa [show 102 + (x - 102) = x by omega] at hh
  ·
    exact changedRowChecksrlrrrrr x (by omega) hh

theorem changedRowChecksrlrrr (x : ℕ) (hl : 100 ≤ x) (hh : x < 105) :
    safeChangedRow x = true := by
  by_cases cut : x < 102
  ·
    exact changedRowChecksrlrrrl x hl cut
  ·
    exact changedRowChecksrlrrrr x (by omega) hh

theorem changedRowChecksrlrr (x : ℕ) (hl : 96 ≤ x) (hh : x < 105) :
    safeChangedRow x = true := by
  by_cases cut : x < 100
  ·
    exact changedRowChecksrlrrl x hl cut
  ·
    exact changedRowChecksrlrrr x (by omega) hh

theorem changedRowChecksrlr (x : ℕ) (hl : 87 ≤ x) (hh : x < 105) :
    safeChangedRow x = true := by
  by_cases cut : x < 96
  ·
    exact changedRowChecksrlrl x hl cut
  ·
    exact changedRowChecksrlrr x (by omega) hh

theorem changedRowChecksrl (x : ℕ) (hl : 70 ≤ x) (hh : x < 105) :
    safeChangedRow x = true := by
  by_cases cut : x < 87
  ·
    exact changedRowChecksrll x hl cut
  ·
    exact changedRowChecksrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrlllll : ∀ x : Fin 1, safeChangedRow (105 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrllllr : ∀ x : Fin 1, safeChangedRow (106 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrrllll (x : ℕ) (hl : 105 ≤ x) (hh : x < 107) :
    safeChangedRow x = true := by
  by_cases cut : x < 106
  ·
    have hh := changedRowChecksrrlllll (⟨x - 105, by omega⟩ : Fin 1)
    rwa [show 105 + (x - 105) = x by omega] at hh
  ·
    have hh := changedRowChecksrrllllr (⟨x - 106, by omega⟩ : Fin 1)
    rwa [show 106 + (x - 106) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrlllrl : ∀ x : Fin 1, safeChangedRow (107 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrlllrr : ∀ x : Fin 1, safeChangedRow (108 + x.val) = true := by
  decide +kernel

end JR13
