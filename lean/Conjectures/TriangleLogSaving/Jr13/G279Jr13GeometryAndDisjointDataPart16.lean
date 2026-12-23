import Conjectures.TriangleLogSaving.Jr13.G279Jr13GeometryAndDisjointDataPart15

namespace JR13
open Finset

theorem geometryChecksrrrr (x : ℕ) (hl : 1058 ≤ x) (hh : x < 1129) :
    checkGeometry x = true := by
  by_cases cut : x < 1093
  ·
    exact geometryChecksrrrrl x hl cut
  ·
    exact geometryChecksrrrrr x (by omega) hh

theorem geometryChecksrrr (x : ℕ) (hl : 987 ≤ x) (hh : x < 1129) :
    checkGeometry x = true := by
  by_cases cut : x < 1058
  ·
    exact geometryChecksrrrl x hl cut
  ·
    exact geometryChecksrrrr x (by omega) hh

theorem geometryChecksrr (x : ℕ) (hl : 846 ≤ x) (hh : x < 1129) :
    checkGeometry x = true := by
  by_cases cut : x < 987
  ·
    exact geometryChecksrrl x hl cut
  ·
    exact geometryChecksrrr x (by omega) hh

theorem geometryChecksr (x : ℕ) (hl : 564 ≤ x) (hh : x < 1129) :
    checkGeometry x = true := by
  by_cases cut : x < 846
  ·
    exact geometryChecksrl x hl cut
  ·
    exact geometryChecksrr x (by omega) hh

theorem geometryChecks (x : ℕ) (hl : 0 ≤ x) (hh : x < 1129) :
    checkGeometry x = true := by
  by_cases cut : x < 564
  ·
    exact geometryChecksl x hl cut
  ·
    exact geometryChecksr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem gapCheckslllll : ∀ x : Fin 4, safeGap (0 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapChecksllllr : ∀ x : Fin 4, safeGap (4 + x.val) = true := by
  decide +kernel

theorem gapChecksllll (x : ℕ) (hl : 0 ≤ x) (hh : x < 8) :
    safeGap x = true := by
  by_cases cut : x < 4
  ·
    have hh := gapCheckslllll (⟨x - 0, by omega⟩ : Fin 4)
    rwa [show 0 + (x - 0) = x by omega] at hh
  ·
    have hh := gapChecksllllr (⟨x - 4, by omega⟩ : Fin 4)
    rwa [show 4 + (x - 4) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem gapCheckslllrl : ∀ x : Fin 4, safeGap (8 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapCheckslllrrl : ∀ x : Fin 2, safeGap (12 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapCheckslllrrr : ∀ x : Fin 3, safeGap (14 + x.val) = true := by
  decide +kernel

theorem gapCheckslllrr (x : ℕ) (hl : 12 ≤ x) (hh : x < 17) :
    safeGap x = true := by
  by_cases cut : x < 14
  ·
    have hh := gapCheckslllrrl (⟨x - 12, by omega⟩ : Fin 2)
    rwa [show 12 + (x - 12) = x by omega] at hh
  ·
    have hh := gapCheckslllrrr (⟨x - 14, by omega⟩ : Fin 3)
    rwa [show 14 + (x - 14) = x by omega] at hh

theorem gapCheckslllr (x : ℕ) (hl : 8 ≤ x) (hh : x < 17) :
    safeGap x = true := by
  by_cases cut : x < 12
  ·
    have hh := gapCheckslllrl (⟨x - 8, by omega⟩ : Fin 4)
    rwa [show 8 + (x - 8) = x by omega] at hh
  ·
    exact gapCheckslllrr x (by omega) hh

theorem gapCheckslll (x : ℕ) (hl : 0 ≤ x) (hh : x < 17) :
    safeGap x = true := by
  by_cases cut : x < 8
  ·
    exact gapChecksllll x hl cut
  ·
    exact gapCheckslllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem gapChecksllrll : ∀ x : Fin 4, safeGap (17 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapChecksllrlrl : ∀ x : Fin 2, safeGap (21 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapChecksllrlrr : ∀ x : Fin 3, safeGap (23 + x.val) = true := by
  decide +kernel

theorem gapChecksllrlr (x : ℕ) (hl : 21 ≤ x) (hh : x < 26) :
    safeGap x = true := by
  by_cases cut : x < 23
  ·
    have hh := gapChecksllrlrl (⟨x - 21, by omega⟩ : Fin 2)
    rwa [show 21 + (x - 21) = x by omega] at hh
  ·
    have hh := gapChecksllrlrr (⟨x - 23, by omega⟩ : Fin 3)
    rwa [show 23 + (x - 23) = x by omega] at hh

theorem gapChecksllrl (x : ℕ) (hl : 17 ≤ x) (hh : x < 26) :
    safeGap x = true := by
  by_cases cut : x < 21
  ·
    have hh := gapChecksllrll (⟨x - 17, by omega⟩ : Fin 4)
    rwa [show 17 + (x - 17) = x by omega] at hh
  ·
    exact gapChecksllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem gapChecksllrrl : ∀ x : Fin 4, safeGap (26 + x.val) = true := by
  decide +kernel

end JR13
