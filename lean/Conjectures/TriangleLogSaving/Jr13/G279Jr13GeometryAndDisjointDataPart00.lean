import Conjectures.TriangleLogSaving.Jr13.G279Jr13FiniteInput

namespace JR13
open Finset

open Finset

set_option maxHeartbeats 30000000 in
theorem geometryCheckslllllll : ∀ x : Fin 8, checkGeometry (0 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksllllllrl : ∀ x : Fin 4, checkGeometry (8 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksllllllrr : ∀ x : Fin 5, checkGeometry (12 + x.val) = true := by
  decide +kernel

theorem geometryChecksllllllr (x : ℕ) (hl : 8 ≤ x) (hh : x < 17) :
    checkGeometry x = true := by
  by_cases cut : x < 12
  ·
    have hh := geometryChecksllllllrl (⟨x - 8, by omega⟩ : Fin 4)
    rwa [show 8 + (x - 8) = x by omega] at hh
  ·
    have hh := geometryChecksllllllrr (⟨x - 12, by omega⟩ : Fin 5)
    rwa [show 12 + (x - 12) = x by omega] at hh

theorem geometryChecksllllll (x : ℕ) (hl : 0 ≤ x) (hh : x < 17) :
    checkGeometry x = true := by
  by_cases cut : x < 8
  ·
    have hh := geometryCheckslllllll (⟨x - 0, by omega⟩ : Fin 8)
    rwa [show 0 + (x - 0) = x by omega] at hh
  ·
    exact geometryChecksllllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslllllrll : ∀ x : Fin 4, checkGeometry (17 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslllllrlr : ∀ x : Fin 5, checkGeometry (21 + x.val) = true := by
  decide +kernel

theorem geometryCheckslllllrl (x : ℕ) (hl : 17 ≤ x) (hh : x < 26) :
    checkGeometry x = true := by
  by_cases cut : x < 21
  ·
    have hh := geometryCheckslllllrll (⟨x - 17, by omega⟩ : Fin 4)
    rwa [show 17 + (x - 17) = x by omega] at hh
  ·
    have hh := geometryCheckslllllrlr (⟨x - 21, by omega⟩ : Fin 5)
    rwa [show 21 + (x - 21) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslllllrrl : ∀ x : Fin 4, checkGeometry (26 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslllllrrr : ∀ x : Fin 5, checkGeometry (30 + x.val) = true := by
  decide +kernel

theorem geometryCheckslllllrr (x : ℕ) (hl : 26 ≤ x) (hh : x < 35) :
    checkGeometry x = true := by
  by_cases cut : x < 30
  ·
    have hh := geometryCheckslllllrrl (⟨x - 26, by omega⟩ : Fin 4)
    rwa [show 26 + (x - 26) = x by omega] at hh
  ·
    have hh := geometryCheckslllllrrr (⟨x - 30, by omega⟩ : Fin 5)
    rwa [show 30 + (x - 30) = x by omega] at hh

theorem geometryCheckslllllr (x : ℕ) (hl : 17 ≤ x) (hh : x < 35) :
    checkGeometry x = true := by
  by_cases cut : x < 26
  ·
    exact geometryCheckslllllrl x hl cut
  ·
    exact geometryCheckslllllrr x (by omega) hh

theorem geometryCheckslllll (x : ℕ) (hl : 0 ≤ x) (hh : x < 35) :
    checkGeometry x = true := by
  by_cases cut : x < 17
  ·
    exact geometryChecksllllll x hl cut
  ·
    exact geometryCheckslllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksllllrll : ∀ x : Fin 8, checkGeometry (35 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksllllrlrl : ∀ x : Fin 4, checkGeometry (43 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksllllrlrr : ∀ x : Fin 5, checkGeometry (47 + x.val) = true := by
  decide +kernel

theorem geometryChecksllllrlr (x : ℕ) (hl : 43 ≤ x) (hh : x < 52) :
    checkGeometry x = true := by
  by_cases cut : x < 47
  ·
    have hh := geometryChecksllllrlrl (⟨x - 43, by omega⟩ : Fin 4)
    rwa [show 43 + (x - 43) = x by omega] at hh
  ·
    have hh := geometryChecksllllrlrr (⟨x - 47, by omega⟩ : Fin 5)
    rwa [show 47 + (x - 47) = x by omega] at hh

theorem geometryChecksllllrl (x : ℕ) (hl : 35 ≤ x) (hh : x < 52) :
    checkGeometry x = true := by
  by_cases cut : x < 43
  ·
    have hh := geometryChecksllllrll (⟨x - 35, by omega⟩ : Fin 8)
    rwa [show 35 + (x - 35) = x by omega] at hh
  ·
    exact geometryChecksllllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksllllrrll : ∀ x : Fin 4, checkGeometry (52 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksllllrrlr : ∀ x : Fin 5, checkGeometry (56 + x.val) = true := by
  decide +kernel

theorem geometryChecksllllrrl (x : ℕ) (hl : 52 ≤ x) (hh : x < 61) :
    checkGeometry x = true := by
  by_cases cut : x < 56
  ·
    have hh := geometryChecksllllrrll (⟨x - 52, by omega⟩ : Fin 4)
    rwa [show 52 + (x - 52) = x by omega] at hh
  ·
    have hh := geometryChecksllllrrlr (⟨x - 56, by omega⟩ : Fin 5)
    rwa [show 56 + (x - 56) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksllllrrrl : ∀ x : Fin 4, checkGeometry (61 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksllllrrrr : ∀ x : Fin 5, checkGeometry (65 + x.val) = true := by
  decide +kernel

theorem geometryChecksllllrrr (x : ℕ) (hl : 61 ≤ x) (hh : x < 70) :
    checkGeometry x = true := by
  by_cases cut : x < 65
  ·
    have hh := geometryChecksllllrrrl (⟨x - 61, by omega⟩ : Fin 4)
    rwa [show 61 + (x - 61) = x by omega] at hh
  ·
    have hh := geometryChecksllllrrrr (⟨x - 65, by omega⟩ : Fin 5)
    rwa [show 65 + (x - 65) = x by omega] at hh

theorem geometryChecksllllrr (x : ℕ) (hl : 52 ≤ x) (hh : x < 70) :
    checkGeometry x = true := by
  by_cases cut : x < 61
  ·
    exact geometryChecksllllrrl x hl cut
  ·
    exact geometryChecksllllrrr x (by omega) hh

theorem geometryChecksllllr (x : ℕ) (hl : 35 ≤ x) (hh : x < 70) :
    checkGeometry x = true := by
  by_cases cut : x < 52
  ·
    exact geometryChecksllllrl x hl cut
  ·
    exact geometryChecksllllrr x (by omega) hh

theorem geometryChecksllll (x : ℕ) (hl : 0 ≤ x) (hh : x < 70) :
    checkGeometry x = true := by
  by_cases cut : x < 35
  ·
    exact geometryCheckslllll x hl cut
  ·
    exact geometryChecksllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslllrlll : ∀ x : Fin 8, checkGeometry (70 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslllrllrl : ∀ x : Fin 4, checkGeometry (78 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslllrllrr : ∀ x : Fin 5, checkGeometry (82 + x.val) = true := by
  decide +kernel

theorem geometryCheckslllrllr (x : ℕ) (hl : 78 ≤ x) (hh : x < 87) :
    checkGeometry x = true := by
  by_cases cut : x < 82
  ·
    have hh := geometryCheckslllrllrl (⟨x - 78, by omega⟩ : Fin 4)
    rwa [show 78 + (x - 78) = x by omega] at hh
  ·
    have hh := geometryCheckslllrllrr (⟨x - 82, by omega⟩ : Fin 5)
    rwa [show 82 + (x - 82) = x by omega] at hh

theorem geometryCheckslllrll (x : ℕ) (hl : 70 ≤ x) (hh : x < 87) :
    checkGeometry x = true := by
  by_cases cut : x < 78
  ·
    have hh := geometryCheckslllrlll (⟨x - 70, by omega⟩ : Fin 8)
    rwa [show 70 + (x - 70) = x by omega] at hh
  ·
    exact geometryCheckslllrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslllrlrll : ∀ x : Fin 4, checkGeometry (87 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslllrlrlr : ∀ x : Fin 5, checkGeometry (91 + x.val) = true := by
  decide +kernel

theorem geometryCheckslllrlrl (x : ℕ) (hl : 87 ≤ x) (hh : x < 96) :
    checkGeometry x = true := by
  by_cases cut : x < 91
  ·
    have hh := geometryCheckslllrlrll (⟨x - 87, by omega⟩ : Fin 4)
    rwa [show 87 + (x - 87) = x by omega] at hh
  ·
    have hh := geometryCheckslllrlrlr (⟨x - 91, by omega⟩ : Fin 5)
    rwa [show 91 + (x - 91) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslllrlrrl : ∀ x : Fin 4, checkGeometry (96 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslllrlrrr : ∀ x : Fin 5, checkGeometry (100 + x.val) = true := by
  decide +kernel

theorem geometryCheckslllrlrr (x : ℕ) (hl : 96 ≤ x) (hh : x < 105) :
    checkGeometry x = true := by
  by_cases cut : x < 100
  ·
    have hh := geometryCheckslllrlrrl (⟨x - 96, by omega⟩ : Fin 4)
    rwa [show 96 + (x - 96) = x by omega] at hh
  ·
    have hh := geometryCheckslllrlrrr (⟨x - 100, by omega⟩ : Fin 5)
    rwa [show 100 + (x - 100) = x by omega] at hh

theorem geometryCheckslllrlr (x : ℕ) (hl : 87 ≤ x) (hh : x < 105) :
    checkGeometry x = true := by
  by_cases cut : x < 96
  ·
    exact geometryCheckslllrlrl x hl cut
  ·
    exact geometryCheckslllrlrr x (by omega) hh

theorem geometryCheckslllrl (x : ℕ) (hl : 70 ≤ x) (hh : x < 105) :
    checkGeometry x = true := by
  by_cases cut : x < 87
  ·
    exact geometryCheckslllrll x hl cut
  ·
    exact geometryCheckslllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslllrrlll : ∀ x : Fin 4, checkGeometry (105 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslllrrllr : ∀ x : Fin 5, checkGeometry (109 + x.val) = true := by
  decide +kernel

theorem geometryCheckslllrrll (x : ℕ) (hl : 105 ≤ x) (hh : x < 114) :
    checkGeometry x = true := by
  by_cases cut : x < 109
  ·
    have hh := geometryCheckslllrrlll (⟨x - 105, by omega⟩ : Fin 4)
    rwa [show 105 + (x - 105) = x by omega] at hh
  ·
    have hh := geometryCheckslllrrllr (⟨x - 109, by omega⟩ : Fin 5)
    rwa [show 109 + (x - 109) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslllrrlrl : ∀ x : Fin 4, checkGeometry (114 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslllrrlrr : ∀ x : Fin 5, checkGeometry (118 + x.val) = true := by
  decide +kernel

theorem geometryCheckslllrrlr (x : ℕ) (hl : 114 ≤ x) (hh : x < 123) :
    checkGeometry x = true := by
  by_cases cut : x < 118
  ·
    have hh := geometryCheckslllrrlrl (⟨x - 114, by omega⟩ : Fin 4)
    rwa [show 114 + (x - 114) = x by omega] at hh
  ·
    have hh := geometryCheckslllrrlrr (⟨x - 118, by omega⟩ : Fin 5)
    rwa [show 118 + (x - 118) = x by omega] at hh

theorem geometryCheckslllrrl (x : ℕ) (hl : 105 ≤ x) (hh : x < 123) :
    checkGeometry x = true := by
  by_cases cut : x < 114
  ·
    exact geometryCheckslllrrll x hl cut
  ·
    exact geometryCheckslllrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslllrrrll : ∀ x : Fin 4, checkGeometry (123 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslllrrrlr : ∀ x : Fin 5, checkGeometry (127 + x.val) = true := by
  decide +kernel

theorem geometryCheckslllrrrl (x : ℕ) (hl : 123 ≤ x) (hh : x < 132) :
    checkGeometry x = true := by
  by_cases cut : x < 127
  ·
    have hh := geometryCheckslllrrrll (⟨x - 123, by omega⟩ : Fin 4)
    rwa [show 123 + (x - 123) = x by omega] at hh
  ·
    have hh := geometryCheckslllrrrlr (⟨x - 127, by omega⟩ : Fin 5)
    rwa [show 127 + (x - 127) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslllrrrrl : ∀ x : Fin 4, checkGeometry (132 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslllrrrrr : ∀ x : Fin 5, checkGeometry (136 + x.val) = true := by
  decide +kernel

theorem geometryCheckslllrrrr (x : ℕ) (hl : 132 ≤ x) (hh : x < 141) :
    checkGeometry x = true := by
  by_cases cut : x < 136
  ·
    have hh := geometryCheckslllrrrrl (⟨x - 132, by omega⟩ : Fin 4)
    rwa [show 132 + (x - 132) = x by omega] at hh
  ·
    have hh := geometryCheckslllrrrrr (⟨x - 136, by omega⟩ : Fin 5)
    rwa [show 136 + (x - 136) = x by omega] at hh

theorem geometryCheckslllrrr (x : ℕ) (hl : 123 ≤ x) (hh : x < 141) :
    checkGeometry x = true := by
  by_cases cut : x < 132
  ·
    exact geometryCheckslllrrrl x hl cut
  ·
    exact geometryCheckslllrrrr x (by omega) hh

theorem geometryCheckslllrr (x : ℕ) (hl : 105 ≤ x) (hh : x < 141) :
    checkGeometry x = true := by
  by_cases cut : x < 123
  ·
    exact geometryCheckslllrrl x hl cut
  ·
    exact geometryCheckslllrrr x (by omega) hh

theorem geometryCheckslllr (x : ℕ) (hl : 70 ≤ x) (hh : x < 141) :
    checkGeometry x = true := by
  by_cases cut : x < 105
  ·
    exact geometryCheckslllrl x hl cut
  ·
    exact geometryCheckslllrr x (by omega) hh

theorem geometryCheckslll (x : ℕ) (hl : 0 ≤ x) (hh : x < 141) :
    checkGeometry x = true := by
  by_cases cut : x < 70
  ·
    exact geometryChecksllll x hl cut
  ·
    exact geometryCheckslllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrllll : ∀ x : Fin 8, checkGeometry (141 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrlllrl : ∀ x : Fin 4, checkGeometry (149 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrlllrr : ∀ x : Fin 5, checkGeometry (153 + x.val) = true := by
  decide +kernel

theorem geometryChecksllrlllr (x : ℕ) (hl : 149 ≤ x) (hh : x < 158) :
    checkGeometry x = true := by
  by_cases cut : x < 153
  ·
    have hh := geometryChecksllrlllrl (⟨x - 149, by omega⟩ : Fin 4)
    rwa [show 149 + (x - 149) = x by omega] at hh
  ·
    have hh := geometryChecksllrlllrr (⟨x - 153, by omega⟩ : Fin 5)
    rwa [show 153 + (x - 153) = x by omega] at hh

theorem geometryChecksllrlll (x : ℕ) (hl : 141 ≤ x) (hh : x < 158) :
    checkGeometry x = true := by
  by_cases cut : x < 149
  ·
    have hh := geometryChecksllrllll (⟨x - 141, by omega⟩ : Fin 8)
    rwa [show 141 + (x - 141) = x by omega] at hh
  ·
    exact geometryChecksllrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrllrll : ∀ x : Fin 4, checkGeometry (158 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrllrlr : ∀ x : Fin 5, checkGeometry (162 + x.val) = true := by
  decide +kernel

theorem geometryChecksllrllrl (x : ℕ) (hl : 158 ≤ x) (hh : x < 167) :
    checkGeometry x = true := by
  by_cases cut : x < 162
  ·
    have hh := geometryChecksllrllrll (⟨x - 158, by omega⟩ : Fin 4)
    rwa [show 158 + (x - 158) = x by omega] at hh
  ·
    have hh := geometryChecksllrllrlr (⟨x - 162, by omega⟩ : Fin 5)
    rwa [show 162 + (x - 162) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrllrrl : ∀ x : Fin 4, checkGeometry (167 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrllrrr : ∀ x : Fin 5, checkGeometry (171 + x.val) = true := by
  decide +kernel

theorem geometryChecksllrllrr (x : ℕ) (hl : 167 ≤ x) (hh : x < 176) :
    checkGeometry x = true := by
  by_cases cut : x < 171
  ·
    have hh := geometryChecksllrllrrl (⟨x - 167, by omega⟩ : Fin 4)
    rwa [show 167 + (x - 167) = x by omega] at hh
  ·
    have hh := geometryChecksllrllrrr (⟨x - 171, by omega⟩ : Fin 5)
    rwa [show 171 + (x - 171) = x by omega] at hh

theorem geometryChecksllrllr (x : ℕ) (hl : 158 ≤ x) (hh : x < 176) :
    checkGeometry x = true := by
  by_cases cut : x < 167
  ·
    exact geometryChecksllrllrl x hl cut
  ·
    exact geometryChecksllrllrr x (by omega) hh

theorem geometryChecksllrll (x : ℕ) (hl : 141 ≤ x) (hh : x < 176) :
    checkGeometry x = true := by
  by_cases cut : x < 158
  ·
    exact geometryChecksllrlll x hl cut
  ·
    exact geometryChecksllrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrlrll : ∀ x : Fin 8, checkGeometry (176 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrlrlrl : ∀ x : Fin 4, checkGeometry (184 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrlrlrr : ∀ x : Fin 5, checkGeometry (188 + x.val) = true := by
  decide +kernel

end JR13
