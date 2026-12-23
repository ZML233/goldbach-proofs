import Conjectures.TriangleLogSaving.Jr13.G286Jr13ChangedBoxDataPart06

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslllrrrl : ∀ x : Fin 1, safeChangedRow (14 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslllrrrrl : ∀ x : Fin 1, safeChangedRow (15 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslllrrrrr : ∀ x : Fin 1, safeChangedRow (16 + x.val) = true := by
  decide +kernel

theorem changedRowCheckslllrrrr (x : ℕ) (hl : 15 ≤ x) (hh : x < 17) :
    safeChangedRow x = true := by
  by_cases cut : x < 16
  ·
    have hh := changedRowCheckslllrrrrl (⟨x - 15, by omega⟩ : Fin 1)
    rwa [show 15 + (x - 15) = x by omega] at hh
  ·
    have hh := changedRowCheckslllrrrrr (⟨x - 16, by omega⟩ : Fin 1)
    rwa [show 16 + (x - 16) = x by omega] at hh

theorem changedRowCheckslllrrr (x : ℕ) (hl : 14 ≤ x) (hh : x < 17) :
    safeChangedRow x = true := by
  by_cases cut : x < 15
  ·
    have hh := changedRowCheckslllrrrl (⟨x - 14, by omega⟩ : Fin 1)
    rwa [show 14 + (x - 14) = x by omega] at hh
  ·
    exact changedRowCheckslllrrrr x (by omega) hh

theorem changedRowCheckslllrr (x : ℕ) (hl : 12 ≤ x) (hh : x < 17) :
    safeChangedRow x = true := by
  by_cases cut : x < 14
  ·
    exact changedRowCheckslllrrl x hl cut
  ·
    exact changedRowCheckslllrrr x (by omega) hh

theorem changedRowCheckslllr (x : ℕ) (hl : 8 ≤ x) (hh : x < 17) :
    safeChangedRow x = true := by
  by_cases cut : x < 12
  ·
    exact changedRowCheckslllrl x hl cut
  ·
    exact changedRowCheckslllrr x (by omega) hh

theorem changedRowCheckslll (x : ℕ) (hl : 0 ≤ x) (hh : x < 17) :
    safeChangedRow x = true := by
  by_cases cut : x < 8
  ·
    exact changedRowChecksllll x hl cut
  ·
    exact changedRowCheckslllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksllrllll : ∀ x : Fin 1, safeChangedRow (17 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [hx,Nat.add_zero] using changedRow17

set_option maxHeartbeats 30000000 in
theorem changedRowChecksllrlllr : ∀ x : Fin 1, safeChangedRow (18 + x.val) = true := by
  decide +kernel

theorem changedRowChecksllrlll (x : ℕ) (hl : 17 ≤ x) (hh : x < 19) :
    safeChangedRow x = true := by
  by_cases cut : x < 18
  ·
    have hh := changedRowChecksllrllll (⟨x - 17, by omega⟩ : Fin 1)
    rwa [show 17 + (x - 17) = x by omega] at hh
  ·
    have hh := changedRowChecksllrlllr (⟨x - 18, by omega⟩ : Fin 1)
    rwa [show 18 + (x - 18) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksllrllrl : ∀ x : Fin 1, safeChangedRow (19 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [hx,Nat.add_zero] using changedRow19

set_option maxHeartbeats 30000000 in
theorem changedRowChecksllrllrr : ∀ x : Fin 1, safeChangedRow (20 + x.val) = true := by
  decide +kernel

theorem changedRowChecksllrllr (x : ℕ) (hl : 19 ≤ x) (hh : x < 21) :
    safeChangedRow x = true := by
  by_cases cut : x < 20
  ·
    have hh := changedRowChecksllrllrl (⟨x - 19, by omega⟩ : Fin 1)
    rwa [show 19 + (x - 19) = x by omega] at hh
  ·
    have hh := changedRowChecksllrllrr (⟨x - 20, by omega⟩ : Fin 1)
    rwa [show 20 + (x - 20) = x by omega] at hh

theorem changedRowChecksllrll (x : ℕ) (hl : 17 ≤ x) (hh : x < 21) :
    safeChangedRow x = true := by
  by_cases cut : x < 19
  ·
    exact changedRowChecksllrlll x hl cut
  ·
    exact changedRowChecksllrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksllrlrll : ∀ x : Fin 1, safeChangedRow (21 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksllrlrlr : ∀ x : Fin 1, safeChangedRow (22 + x.val) = true := by
  decide +kernel

end JR13
