import Conjectures.TriangleLogSaving.Jr13.G286Jr13ChangedBoxDataPart20

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrrrlrr : ∀ x : Fin 1, safeChangedRow (134 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [hx,Nat.add_zero] using changedRow134

theorem changedRowChecksrrrrlr (x : ℕ) (hl : 133 ≤ x) (hh : x < 135) :
    safeChangedRow x = true := by
  by_cases cut : x < 134
  ·
    have hh := changedRowChecksrrrrlrl (⟨x - 133, by omega⟩ : Fin 1)
    rwa [show 133 + (x - 133) = x by omega] at hh
  ·
    have hh := changedRowChecksrrrrlrr (⟨x - 134, by omega⟩ : Fin 1)
    rwa [show 134 + (x - 134) = x by omega] at hh

theorem changedRowChecksrrrrl (x : ℕ) (hl : 131 ≤ x) (hh : x < 135) :
    safeChangedRow x = true := by
  by_cases cut : x < 133
  ·
    exact changedRowChecksrrrrll x hl cut
  ·
    exact changedRowChecksrrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrrrrll : ∀ x : Fin 1, safeChangedRow (135 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrrrrlr : ∀ x : Fin 1, safeChangedRow (136 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrrrrrl (x : ℕ) (hl : 135 ≤ x) (hh : x < 137) :
    safeChangedRow x = true := by
  by_cases cut : x < 136
  ·
    have hh := changedRowChecksrrrrrll (⟨x - 135, by omega⟩ : Fin 1)
    rwa [show 135 + (x - 135) = x by omega] at hh
  ·
    have hh := changedRowChecksrrrrrlr (⟨x - 136, by omega⟩ : Fin 1)
    rwa [show 136 + (x - 136) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrrrrrl : ∀ x : Fin 1, safeChangedRow (137 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrrrrrrl : ∀ x : Fin 1, safeChangedRow (138 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksrrrrrrrr : ∀ x : Fin 1, safeChangedRow (139 + x.val) = true := by
  decide +kernel

theorem changedRowChecksrrrrrrr (x : ℕ) (hl : 138 ≤ x) (hh : x < 140) :
    safeChangedRow x = true := by
  by_cases cut : x < 139
  ·
    have hh := changedRowChecksrrrrrrrl (⟨x - 138, by omega⟩ : Fin 1)
    rwa [show 138 + (x - 138) = x by omega] at hh
  ·
    have hh := changedRowChecksrrrrrrrr (⟨x - 139, by omega⟩ : Fin 1)
    rwa [show 139 + (x - 139) = x by omega] at hh

theorem changedRowChecksrrrrrr (x : ℕ) (hl : 137 ≤ x) (hh : x < 140) :
    safeChangedRow x = true := by
  by_cases cut : x < 138
  ·
    have hh := changedRowChecksrrrrrrl (⟨x - 137, by omega⟩ : Fin 1)
    rwa [show 137 + (x - 137) = x by omega] at hh
  ·
    exact changedRowChecksrrrrrrr x (by omega) hh

theorem changedRowChecksrrrrr (x : ℕ) (hl : 135 ≤ x) (hh : x < 140) :
    safeChangedRow x = true := by
  by_cases cut : x < 137
  ·
    exact changedRowChecksrrrrrl x hl cut
  ·
    exact changedRowChecksrrrrrr x (by omega) hh

theorem changedRowChecksrrrr (x : ℕ) (hl : 131 ≤ x) (hh : x < 140) :
    safeChangedRow x = true := by
  by_cases cut : x < 135
  ·
    exact changedRowChecksrrrrl x hl cut
  ·
    exact changedRowChecksrrrrr x (by omega) hh

theorem changedRowChecksrrr (x : ℕ) (hl : 122 ≤ x) (hh : x < 140) :
    safeChangedRow x = true := by
  by_cases cut : x < 131
  ·
    exact changedRowChecksrrrl x hl cut
  ·
    exact changedRowChecksrrrr x (by omega) hh

theorem changedRowChecksrr (x : ℕ) (hl : 105 ≤ x) (hh : x < 140) :
    safeChangedRow x = true := by
  by_cases cut : x < 122
  ·
    exact changedRowChecksrrl x hl cut
  ·
    exact changedRowChecksrrr x (by omega) hh

theorem changedRowChecksr (x : ℕ) (hl : 70 ≤ x) (hh : x < 140) :
    safeChangedRow x = true := by
  by_cases cut : x < 105
  ·
    exact changedRowChecksrl x hl cut
  ·
    exact changedRowChecksrr x (by omega) hh

theorem changedRowChecks (x : ℕ) (hl : 0 ≤ x) (hh : x < 140) :
    safeChangedRow x = true := by
  by_cases cut : x < 70
  ·
    exact changedRowChecksl x hl cut
  ·
    exact changedRowChecksr x (by omega) hh

end JR13
