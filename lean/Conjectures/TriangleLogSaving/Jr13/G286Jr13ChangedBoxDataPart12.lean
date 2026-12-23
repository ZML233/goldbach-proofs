import Conjectures.TriangleLogSaving.Jr13.G286Jr13ChangedBoxDataPart11

namespace JR13
open Finset

theorem changedRowCheckslrrlrl (x : ℕ) (hl : 56 ≤ x) (hh : x < 58) :
    safeChangedRow x = true := by
  by_cases cut : x < 57
  ·
    have hh := changedRowCheckslrrlrll (⟨x - 56, by omega⟩ : Fin 1)
    rwa [show 56 + (x - 56) = x by omega] at hh
  ·
    have hh := changedRowCheckslrrlrlr (⟨x - 57, by omega⟩ : Fin 1)
    rwa [show 57 + (x - 57) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrrlrrl : ∀ x : Fin 1, safeChangedRow (58 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrrlrrrl : ∀ x : Fin 1, safeChangedRow (59 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrrlrrrr : ∀ x : Fin 1, safeChangedRow (60 + x.val) = true := by
  decide +kernel

theorem changedRowCheckslrrlrrr (x : ℕ) (hl : 59 ≤ x) (hh : x < 61) :
    safeChangedRow x = true := by
  by_cases cut : x < 60
  ·
    have hh := changedRowCheckslrrlrrrl (⟨x - 59, by omega⟩ : Fin 1)
    rwa [show 59 + (x - 59) = x by omega] at hh
  ·
    have hh := changedRowCheckslrrlrrrr (⟨x - 60, by omega⟩ : Fin 1)
    rwa [show 60 + (x - 60) = x by omega] at hh

theorem changedRowCheckslrrlrr (x : ℕ) (hl : 58 ≤ x) (hh : x < 61) :
    safeChangedRow x = true := by
  by_cases cut : x < 59
  ·
    have hh := changedRowCheckslrrlrrl (⟨x - 58, by omega⟩ : Fin 1)
    rwa [show 58 + (x - 58) = x by omega] at hh
  ·
    exact changedRowCheckslrrlrrr x (by omega) hh

theorem changedRowCheckslrrlr (x : ℕ) (hl : 56 ≤ x) (hh : x < 61) :
    safeChangedRow x = true := by
  by_cases cut : x < 58
  ·
    exact changedRowCheckslrrlrl x hl cut
  ·
    exact changedRowCheckslrrlrr x (by omega) hh

theorem changedRowCheckslrrl (x : ℕ) (hl : 52 ≤ x) (hh : x < 61) :
    safeChangedRow x = true := by
  by_cases cut : x < 56
  ·
    exact changedRowCheckslrrll x hl cut
  ·
    exact changedRowCheckslrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrrrlll : ∀ x : Fin 1, safeChangedRow (61 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrrrllr : ∀ x : Fin 1, safeChangedRow (62 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [hx,Nat.add_zero] using changedRow62

theorem changedRowCheckslrrrll (x : ℕ) (hl : 61 ≤ x) (hh : x < 63) :
    safeChangedRow x = true := by
  by_cases cut : x < 62
  ·
    have hh := changedRowCheckslrrrlll (⟨x - 61, by omega⟩ : Fin 1)
    rwa [show 61 + (x - 61) = x by omega] at hh
  ·
    have hh := changedRowCheckslrrrllr (⟨x - 62, by omega⟩ : Fin 1)
    rwa [show 62 + (x - 62) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrrrlrl : ∀ x : Fin 1, safeChangedRow (63 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrrrlrr : ∀ x : Fin 1, safeChangedRow (64 + x.val) = true := by
  decide +kernel

theorem changedRowCheckslrrrlr (x : ℕ) (hl : 63 ≤ x) (hh : x < 65) :
    safeChangedRow x = true := by
  by_cases cut : x < 64
  ·
    have hh := changedRowCheckslrrrlrl (⟨x - 63, by omega⟩ : Fin 1)
    rwa [show 63 + (x - 63) = x by omega] at hh
  ·
    have hh := changedRowCheckslrrrlrr (⟨x - 64, by omega⟩ : Fin 1)
    rwa [show 64 + (x - 64) = x by omega] at hh

theorem changedRowCheckslrrrl (x : ℕ) (hl : 61 ≤ x) (hh : x < 65) :
    safeChangedRow x = true := by
  by_cases cut : x < 63
  ·
    exact changedRowCheckslrrrll x hl cut
  ·
    exact changedRowCheckslrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrrrrll : ∀ x : Fin 1, safeChangedRow (65 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrrrrlr : ∀ x : Fin 1, safeChangedRow (66 + x.val) = true := by
  decide +kernel

end JR13
