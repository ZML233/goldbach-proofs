import Conjectures.TriangleLogSaving.Jr13.G286Jr13ChangedBoxDataPart19

namespace JR13
open Finset

theorem changedRowChecksrrrllr (x : ℕ) (hl : 124 ≤ x) (hh : x < 126) :
    safeChangedRow x = true := by
  by_cases cut : x < 125
  ·
    have hh := changedRowChecksrrrllrl (⟨x - 124, by omega⟩ : Fin 1)
    rwa [show 124 + (x - 124) = x by omega] at hh
  ·
    have hh := changedRowChecksrrrllrr (⟨x - 125, by omega⟩ : Fin 1)
    rwa [show 125 + (x - 125) = x by omega] at hh

theorem changedRowChecksrrrll (x : ℕ) (hl : 122 ≤ x) (hh : x < 126) :
    safeChangedRow x = true := by
  by_cases cut : x < 124
  ·
    exact changedRowChecksrrrlll x hl cut
  ·
    exact changedRowChecksrrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrrlrll : ∀ x : Fin 1, safeChangedRow (126 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrrlrlr : ∀ x : Fin 1, safeChangedRow (127 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrrrlrl (x : ℕ) (hl : 126 ≤ x) (hh : x < 128) :
    safeChangedRow x = true := by
  by_cases cut : x < 127
  ·
    have hh := changedRowChecksrrrlrll (⟨x - 126, by omega⟩ : Fin 1)
    rwa [show 126 + (x - 126) = x by omega] at hh
  ·
    have hh := changedRowChecksrrrlrlr (⟨x - 127, by omega⟩ : Fin 1)
    rwa [show 127 + (x - 127) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrrlrrl : ∀ x : Fin 1, safeChangedRow (128 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrrlrrrl : ∀ x : Fin 1, safeChangedRow (129 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [hx,Nat.add_zero] using changedRow129

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrrlrrrr : ∀ x : Fin 1, safeChangedRow (130 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [hx,Nat.add_zero] using changedRow130

theorem changedRowChecksrrrlrrr (x : ℕ) (hl : 129 ≤ x) (hh : x < 131) :
    safeChangedRow x = true := by
  by_cases cut : x < 130
  ·
    have hh := changedRowChecksrrrlrrrl (⟨x - 129, by omega⟩ : Fin 1)
    rwa [show 129 + (x - 129) = x by omega] at hh
  ·
    have hh := changedRowChecksrrrlrrrr (⟨x - 130, by omega⟩ : Fin 1)
    rwa [show 130 + (x - 130) = x by omega] at hh

theorem changedRowChecksrrrlrr (x : ℕ) (hl : 128 ≤ x) (hh : x < 131) :
    safeChangedRow x = true := by
  by_cases cut : x < 129
  ·
    have hh := changedRowChecksrrrlrrl (⟨x - 128, by omega⟩ : Fin 1)
    rwa [show 128 + (x - 128) = x by omega] at hh
  ·
    exact changedRowChecksrrrlrrr x (by omega) hh

theorem changedRowChecksrrrlr (x : ℕ) (hl : 126 ≤ x) (hh : x < 131) :
    safeChangedRow x = true := by
  by_cases cut : x < 128
  ·
    exact changedRowChecksrrrlrl x hl cut
  ·
    exact changedRowChecksrrrlrr x (by omega) hh

theorem changedRowChecksrrrl (x : ℕ) (hl : 122 ≤ x) (hh : x < 131) :
    safeChangedRow x = true := by
  by_cases cut : x < 126
  ·
    exact changedRowChecksrrrll x hl cut
  ·
    exact changedRowChecksrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrrrlll : ∀ x : Fin 1, safeChangedRow (131 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrrrllr : ∀ x : Fin 1, safeChangedRow (132 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrrrrll (x : ℕ) (hl : 131 ≤ x) (hh : x < 133) :
    safeChangedRow x = true := by
  by_cases cut : x < 132
  ·
    have hh := changedRowChecksrrrrlll (⟨x - 131, by omega⟩ : Fin 1)
    rwa [show 131 + (x - 131) = x by omega] at hh
  ·
    have hh := changedRowChecksrrrrllr (⟨x - 132, by omega⟩ : Fin 1)
    rwa [show 132 + (x - 132) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrrrlrl : ∀ x : Fin 1, safeChangedRow (133 + x.val) = true := by
  decide +kernel

end JR13
