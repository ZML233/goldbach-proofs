import Conjectures.TriangleLogSaving.Jr13.G286Jr13ChangedBoxDataPart10

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrlrrrl : ∀ x : Fin 1, safeChangedRow (49 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrlrrrrl : ∀ x : Fin 1, safeChangedRow (50 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrlrrrrr : ∀ x : Fin 1, safeChangedRow (51 + x.val) = true := by
  decide +kernel

theorem changedRowCheckslrlrrrr (x : ℕ) (hl : 50 ≤ x) (hh : x < 52) :
    safeChangedRow x = true := by
  by_cases cut : x < 51
  ·
    have hh := changedRowCheckslrlrrrrl (⟨x - 50, by omega⟩ : Fin 1)
    rwa [show 50 + (x - 50) = x by omega] at hh
  ·
    have hh := changedRowCheckslrlrrrrr (⟨x - 51, by omega⟩ : Fin 1)
    rwa [show 51 + (x - 51) = x by omega] at hh

theorem changedRowCheckslrlrrr (x : ℕ) (hl : 49 ≤ x) (hh : x < 52) :
    safeChangedRow x = true := by
  by_cases cut : x < 50
  ·
    have hh := changedRowCheckslrlrrrl (⟨x - 49, by omega⟩ : Fin 1)
    rwa [show 49 + (x - 49) = x by omega] at hh
  ·
    exact changedRowCheckslrlrrrr x (by omega) hh

theorem changedRowCheckslrlrr (x : ℕ) (hl : 47 ≤ x) (hh : x < 52) :
    safeChangedRow x = true := by
  by_cases cut : x < 49
  ·
    exact changedRowCheckslrlrrl x hl cut
  ·
    exact changedRowCheckslrlrrr x (by omega) hh

theorem changedRowCheckslrlr (x : ℕ) (hl : 43 ≤ x) (hh : x < 52) :
    safeChangedRow x = true := by
  by_cases cut : x < 47
  ·
    exact changedRowCheckslrlrl x hl cut
  ·
    exact changedRowCheckslrlrr x (by omega) hh

theorem changedRowCheckslrl (x : ℕ) (hl : 35 ≤ x) (hh : x < 52) :
    safeChangedRow x = true := by
  by_cases cut : x < 43
  ·
    exact changedRowCheckslrll x hl cut
  ·
    exact changedRowCheckslrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrrllll : ∀ x : Fin 1, safeChangedRow (52 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrrlllr : ∀ x : Fin 1, safeChangedRow (53 + x.val) = true := by
  decide +kernel

theorem changedRowCheckslrrlll (x : ℕ) (hl : 52 ≤ x) (hh : x < 54) :
    safeChangedRow x = true := by
  by_cases cut : x < 53
  ·
    have hh := changedRowCheckslrrllll (⟨x - 52, by omega⟩ : Fin 1)
    rwa [show 52 + (x - 52) = x by omega] at hh
  ·
    have hh := changedRowCheckslrrlllr (⟨x - 53, by omega⟩ : Fin 1)
    rwa [show 53 + (x - 53) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrrllrl : ∀ x : Fin 1, safeChangedRow (54 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrrllrr : ∀ x : Fin 1, safeChangedRow (55 + x.val) = true := by
  decide +kernel

theorem changedRowCheckslrrllr (x : ℕ) (hl : 54 ≤ x) (hh : x < 56) :
    safeChangedRow x = true := by
  by_cases cut : x < 55
  ·
    have hh := changedRowCheckslrrllrl (⟨x - 54, by omega⟩ : Fin 1)
    rwa [show 54 + (x - 54) = x by omega] at hh
  ·
    have hh := changedRowCheckslrrllrr (⟨x - 55, by omega⟩ : Fin 1)
    rwa [show 55 + (x - 55) = x by omega] at hh

theorem changedRowCheckslrrll (x : ℕ) (hl : 52 ≤ x) (hh : x < 56) :
    safeChangedRow x = true := by
  by_cases cut : x < 54
  ·
    exact changedRowCheckslrrlll x hl cut
  ·
    exact changedRowCheckslrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrrlrll : ∀ x : Fin 1, safeChangedRow (56 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslrrlrlr : ∀ x : Fin 1, safeChangedRow (57 + x.val) = true := by
  decide +kernel

end JR13
