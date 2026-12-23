import Conjectures.TriangleLogSaving.Jr13.G283Jr13PacketChecks

namespace JR13
open Finset

open Finset

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslllllll : ∀ x : Fin 8, columnAdjOK (0 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllllllrl : ∀ x : Fin 4, columnAdjOK (8 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllllllrr : ∀ x : Fin 5, columnAdjOK (12 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksllllllr (x : ℕ) (hl : 8 ≤ x) (hh : x < 17) :
    columnAdjOK x = true := by
  by_cases cut : x < 12
  ·
    have hh := adjacencyChecksllllllrl (⟨x - 8, by omega⟩ : Fin 4)
    rwa [show 8 + (x - 8) = x by omega] at hh
  ·
    have hh := adjacencyChecksllllllrr (⟨x - 12, by omega⟩ : Fin 5)
    rwa [show 12 + (x - 12) = x by omega] at hh

theorem adjacencyChecksllllll (x : ℕ) (hl : 0 ≤ x) (hh : x < 17) :
    columnAdjOK x = true := by
  by_cases cut : x < 8
  ·
    have hh := adjacencyCheckslllllll (⟨x - 0, by omega⟩ : Fin 8)
    rwa [show 0 + (x - 0) = x by omega] at hh
  ·
    exact adjacencyChecksllllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslllllrll : ∀ x : Fin 4, columnAdjOK (17 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslllllrlr : ∀ x : Fin 5, columnAdjOK (21 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslllllrl (x : ℕ) (hl : 17 ≤ x) (hh : x < 26) :
    columnAdjOK x = true := by
  by_cases cut : x < 21
  ·
    have hh := adjacencyCheckslllllrll (⟨x - 17, by omega⟩ : Fin 4)
    rwa [show 17 + (x - 17) = x by omega] at hh
  ·
    have hh := adjacencyCheckslllllrlr (⟨x - 21, by omega⟩ : Fin 5)
    rwa [show 21 + (x - 21) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslllllrrl : ∀ x : Fin 4, columnAdjOK (26 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslllllrrr : ∀ x : Fin 5, columnAdjOK (30 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslllllrr (x : ℕ) (hl : 26 ≤ x) (hh : x < 35) :
    columnAdjOK x = true := by
  by_cases cut : x < 30
  ·
    have hh := adjacencyCheckslllllrrl (⟨x - 26, by omega⟩ : Fin 4)
    rwa [show 26 + (x - 26) = x by omega] at hh
  ·
    have hh := adjacencyCheckslllllrrr (⟨x - 30, by omega⟩ : Fin 5)
    rwa [show 30 + (x - 30) = x by omega] at hh

theorem adjacencyCheckslllllr (x : ℕ) (hl : 17 ≤ x) (hh : x < 35) :
    columnAdjOK x = true := by
  by_cases cut : x < 26
  ·
    exact adjacencyCheckslllllrl x hl cut
  ·
    exact adjacencyCheckslllllrr x (by omega) hh

theorem adjacencyCheckslllll (x : ℕ) (hl : 0 ≤ x) (hh : x < 35) :
    columnAdjOK x = true := by
  by_cases cut : x < 17
  ·
    exact adjacencyChecksllllll x hl cut
  ·
    exact adjacencyCheckslllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllllrll : ∀ x : Fin 8, columnAdjOK (35 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllllrlrl : ∀ x : Fin 4, columnAdjOK (43 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllllrlrr : ∀ x : Fin 5, columnAdjOK (47 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksllllrlr (x : ℕ) (hl : 43 ≤ x) (hh : x < 52) :
    columnAdjOK x = true := by
  by_cases cut : x < 47
  ·
    have hh := adjacencyChecksllllrlrl (⟨x - 43, by omega⟩ : Fin 4)
    rwa [show 43 + (x - 43) = x by omega] at hh
  ·
    have hh := adjacencyChecksllllrlrr (⟨x - 47, by omega⟩ : Fin 5)
    rwa [show 47 + (x - 47) = x by omega] at hh

theorem adjacencyChecksllllrl (x : ℕ) (hl : 35 ≤ x) (hh : x < 52) :
    columnAdjOK x = true := by
  by_cases cut : x < 43
  ·
    have hh := adjacencyChecksllllrll (⟨x - 35, by omega⟩ : Fin 8)
    rwa [show 35 + (x - 35) = x by omega] at hh
  ·
    exact adjacencyChecksllllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllllrrll : ∀ x : Fin 4, columnAdjOK (52 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllllrrlr : ∀ x : Fin 5, columnAdjOK (56 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksllllrrl (x : ℕ) (hl : 52 ≤ x) (hh : x < 61) :
    columnAdjOK x = true := by
  by_cases cut : x < 56
  ·
    have hh := adjacencyChecksllllrrll (⟨x - 52, by omega⟩ : Fin 4)
    rwa [show 52 + (x - 52) = x by omega] at hh
  ·
    have hh := adjacencyChecksllllrrlr (⟨x - 56, by omega⟩ : Fin 5)
    rwa [show 56 + (x - 56) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllllrrrl : ∀ x : Fin 4, columnAdjOK (61 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllllrrrr : ∀ x : Fin 5, columnAdjOK (65 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksllllrrr (x : ℕ) (hl : 61 ≤ x) (hh : x < 70) :
    columnAdjOK x = true := by
  by_cases cut : x < 65
  ·
    have hh := adjacencyChecksllllrrrl (⟨x - 61, by omega⟩ : Fin 4)
    rwa [show 61 + (x - 61) = x by omega] at hh
  ·
    have hh := adjacencyChecksllllrrrr (⟨x - 65, by omega⟩ : Fin 5)
    rwa [show 65 + (x - 65) = x by omega] at hh

theorem adjacencyChecksllllrr (x : ℕ) (hl : 52 ≤ x) (hh : x < 70) :
    columnAdjOK x = true := by
  by_cases cut : x < 61
  ·
    exact adjacencyChecksllllrrl x hl cut
  ·
    exact adjacencyChecksllllrrr x (by omega) hh

theorem adjacencyChecksllllr (x : ℕ) (hl : 35 ≤ x) (hh : x < 70) :
    columnAdjOK x = true := by
  by_cases cut : x < 52
  ·
    exact adjacencyChecksllllrl x hl cut
  ·
    exact adjacencyChecksllllrr x (by omega) hh

theorem adjacencyChecksllll (x : ℕ) (hl : 0 ≤ x) (hh : x < 70) :
    columnAdjOK x = true := by
  by_cases cut : x < 35
  ·
    exact adjacencyCheckslllll x hl cut
  ·
    exact adjacencyChecksllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslllrlll : ∀ x : Fin 8, columnAdjOK (70 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslllrllrl : ∀ x : Fin 4, columnAdjOK (78 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslllrllrr : ∀ x : Fin 5, columnAdjOK (82 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslllrllr (x : ℕ) (hl : 78 ≤ x) (hh : x < 87) :
    columnAdjOK x = true := by
  by_cases cut : x < 82
  ·
    have hh := adjacencyCheckslllrllrl (⟨x - 78, by omega⟩ : Fin 4)
    rwa [show 78 + (x - 78) = x by omega] at hh
  ·
    have hh := adjacencyCheckslllrllrr (⟨x - 82, by omega⟩ : Fin 5)
    rwa [show 82 + (x - 82) = x by omega] at hh

theorem adjacencyCheckslllrll (x : ℕ) (hl : 70 ≤ x) (hh : x < 87) :
    columnAdjOK x = true := by
  by_cases cut : x < 78
  ·
    have hh := adjacencyCheckslllrlll (⟨x - 70, by omega⟩ : Fin 8)
    rwa [show 70 + (x - 70) = x by omega] at hh
  ·
    exact adjacencyCheckslllrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslllrlrll : ∀ x : Fin 4, columnAdjOK (87 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslllrlrlr : ∀ x : Fin 5, columnAdjOK (91 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslllrlrl (x : ℕ) (hl : 87 ≤ x) (hh : x < 96) :
    columnAdjOK x = true := by
  by_cases cut : x < 91
  ·
    have hh := adjacencyCheckslllrlrll (⟨x - 87, by omega⟩ : Fin 4)
    rwa [show 87 + (x - 87) = x by omega] at hh
  ·
    have hh := adjacencyCheckslllrlrlr (⟨x - 91, by omega⟩ : Fin 5)
    rwa [show 91 + (x - 91) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslllrlrrl : ∀ x : Fin 4, columnAdjOK (96 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslllrlrrr : ∀ x : Fin 5, columnAdjOK (100 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslllrlrr (x : ℕ) (hl : 96 ≤ x) (hh : x < 105) :
    columnAdjOK x = true := by
  by_cases cut : x < 100
  ·
    have hh := adjacencyCheckslllrlrrl (⟨x - 96, by omega⟩ : Fin 4)
    rwa [show 96 + (x - 96) = x by omega] at hh
  ·
    have hh := adjacencyCheckslllrlrrr (⟨x - 100, by omega⟩ : Fin 5)
    rwa [show 100 + (x - 100) = x by omega] at hh

theorem adjacencyCheckslllrlr (x : ℕ) (hl : 87 ≤ x) (hh : x < 105) :
    columnAdjOK x = true := by
  by_cases cut : x < 96
  ·
    exact adjacencyCheckslllrlrl x hl cut
  ·
    exact adjacencyCheckslllrlrr x (by omega) hh

theorem adjacencyCheckslllrl (x : ℕ) (hl : 70 ≤ x) (hh : x < 105) :
    columnAdjOK x = true := by
  by_cases cut : x < 87
  ·
    exact adjacencyCheckslllrll x hl cut
  ·
    exact adjacencyCheckslllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslllrrlll : ∀ x : Fin 4, columnAdjOK (105 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslllrrllr : ∀ x : Fin 5, columnAdjOK (109 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslllrrll (x : ℕ) (hl : 105 ≤ x) (hh : x < 114) :
    columnAdjOK x = true := by
  by_cases cut : x < 109
  ·
    have hh := adjacencyCheckslllrrlll (⟨x - 105, by omega⟩ : Fin 4)
    rwa [show 105 + (x - 105) = x by omega] at hh
  ·
    have hh := adjacencyCheckslllrrllr (⟨x - 109, by omega⟩ : Fin 5)
    rwa [show 109 + (x - 109) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslllrrlrl : ∀ x : Fin 4, columnAdjOK (114 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslllrrlrr : ∀ x : Fin 5, columnAdjOK (118 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslllrrlr (x : ℕ) (hl : 114 ≤ x) (hh : x < 123) :
    columnAdjOK x = true := by
  by_cases cut : x < 118
  ·
    have hh := adjacencyCheckslllrrlrl (⟨x - 114, by omega⟩ : Fin 4)
    rwa [show 114 + (x - 114) = x by omega] at hh
  ·
    have hh := adjacencyCheckslllrrlrr (⟨x - 118, by omega⟩ : Fin 5)
    rwa [show 118 + (x - 118) = x by omega] at hh

theorem adjacencyCheckslllrrl (x : ℕ) (hl : 105 ≤ x) (hh : x < 123) :
    columnAdjOK x = true := by
  by_cases cut : x < 114
  ·
    exact adjacencyCheckslllrrll x hl cut
  ·
    exact adjacencyCheckslllrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslllrrrll : ∀ x : Fin 4, columnAdjOK (123 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslllrrrlr : ∀ x : Fin 5, columnAdjOK (127 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslllrrrl (x : ℕ) (hl : 123 ≤ x) (hh : x < 132) :
    columnAdjOK x = true := by
  by_cases cut : x < 127
  ·
    have hh := adjacencyCheckslllrrrll (⟨x - 123, by omega⟩ : Fin 4)
    rwa [show 123 + (x - 123) = x by omega] at hh
  ·
    have hh := adjacencyCheckslllrrrlr (⟨x - 127, by omega⟩ : Fin 5)
    rwa [show 127 + (x - 127) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslllrrrrl : ∀ x : Fin 4, columnAdjOK (132 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslllrrrrr : ∀ x : Fin 5, columnAdjOK (136 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslllrrrr (x : ℕ) (hl : 132 ≤ x) (hh : x < 141) :
    columnAdjOK x = true := by
  by_cases cut : x < 136
  ·
    have hh := adjacencyCheckslllrrrrl (⟨x - 132, by omega⟩ : Fin 4)
    rwa [show 132 + (x - 132) = x by omega] at hh
  ·
    have hh := adjacencyCheckslllrrrrr (⟨x - 136, by omega⟩ : Fin 5)
    rwa [show 136 + (x - 136) = x by omega] at hh

theorem adjacencyCheckslllrrr (x : ℕ) (hl : 123 ≤ x) (hh : x < 141) :
    columnAdjOK x = true := by
  by_cases cut : x < 132
  ·
    exact adjacencyCheckslllrrrl x hl cut
  ·
    exact adjacencyCheckslllrrrr x (by omega) hh

theorem adjacencyCheckslllrr (x : ℕ) (hl : 105 ≤ x) (hh : x < 141) :
    columnAdjOK x = true := by
  by_cases cut : x < 123
  ·
    exact adjacencyCheckslllrrl x hl cut
  ·
    exact adjacencyCheckslllrrr x (by omega) hh

theorem adjacencyCheckslllr (x : ℕ) (hl : 70 ≤ x) (hh : x < 141) :
    columnAdjOK x = true := by
  by_cases cut : x < 105
  ·
    exact adjacencyCheckslllrl x hl cut
  ·
    exact adjacencyCheckslllrr x (by omega) hh

theorem adjacencyCheckslll (x : ℕ) (hl : 0 ≤ x) (hh : x < 141) :
    columnAdjOK x = true := by
  by_cases cut : x < 70
  ·
    exact adjacencyChecksllll x hl cut
  ·
    exact adjacencyCheckslllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrllll : ∀ x : Fin 8, columnAdjOK (141 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrlllrl : ∀ x : Fin 4, columnAdjOK (149 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrlllrr : ∀ x : Fin 5, columnAdjOK (153 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksllrlllr (x : ℕ) (hl : 149 ≤ x) (hh : x < 158) :
    columnAdjOK x = true := by
  by_cases cut : x < 153
  ·
    have hh := adjacencyChecksllrlllrl (⟨x - 149, by omega⟩ : Fin 4)
    rwa [show 149 + (x - 149) = x by omega] at hh
  ·
    have hh := adjacencyChecksllrlllrr (⟨x - 153, by omega⟩ : Fin 5)
    rwa [show 153 + (x - 153) = x by omega] at hh

theorem adjacencyChecksllrlll (x : ℕ) (hl : 141 ≤ x) (hh : x < 158) :
    columnAdjOK x = true := by
  by_cases cut : x < 149
  ·
    have hh := adjacencyChecksllrllll (⟨x - 141, by omega⟩ : Fin 8)
    rwa [show 141 + (x - 141) = x by omega] at hh
  ·
    exact adjacencyChecksllrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrllrll : ∀ x : Fin 4, columnAdjOK (158 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrllrlr : ∀ x : Fin 5, columnAdjOK (162 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksllrllrl (x : ℕ) (hl : 158 ≤ x) (hh : x < 167) :
    columnAdjOK x = true := by
  by_cases cut : x < 162
  ·
    have hh := adjacencyChecksllrllrll (⟨x - 158, by omega⟩ : Fin 4)
    rwa [show 158 + (x - 158) = x by omega] at hh
  ·
    have hh := adjacencyChecksllrllrlr (⟨x - 162, by omega⟩ : Fin 5)
    rwa [show 162 + (x - 162) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrllrrl : ∀ x : Fin 4, columnAdjOK (167 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrllrrr : ∀ x : Fin 5, columnAdjOK (171 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksllrllrr (x : ℕ) (hl : 167 ≤ x) (hh : x < 176) :
    columnAdjOK x = true := by
  by_cases cut : x < 171
  ·
    have hh := adjacencyChecksllrllrrl (⟨x - 167, by omega⟩ : Fin 4)
    rwa [show 167 + (x - 167) = x by omega] at hh
  ·
    have hh := adjacencyChecksllrllrrr (⟨x - 171, by omega⟩ : Fin 5)
    rwa [show 171 + (x - 171) = x by omega] at hh

theorem adjacencyChecksllrllr (x : ℕ) (hl : 158 ≤ x) (hh : x < 176) :
    columnAdjOK x = true := by
  by_cases cut : x < 167
  ·
    exact adjacencyChecksllrllrl x hl cut
  ·
    exact adjacencyChecksllrllrr x (by omega) hh

theorem adjacencyChecksllrll (x : ℕ) (hl : 141 ≤ x) (hh : x < 176) :
    columnAdjOK x = true := by
  by_cases cut : x < 158
  ·
    exact adjacencyChecksllrlll x hl cut
  ·
    exact adjacencyChecksllrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrlrll : ∀ x : Fin 8, columnAdjOK (176 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrlrlrl : ∀ x : Fin 4, columnAdjOK (184 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrlrlrr : ∀ x : Fin 5, columnAdjOK (188 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksllrlrlr (x : ℕ) (hl : 184 ≤ x) (hh : x < 193) :
    columnAdjOK x = true := by
  by_cases cut : x < 188
  ·
    have hh := adjacencyChecksllrlrlrl (⟨x - 184, by omega⟩ : Fin 4)
    rwa [show 184 + (x - 184) = x by omega] at hh
  ·
    have hh := adjacencyChecksllrlrlrr (⟨x - 188, by omega⟩ : Fin 5)
    rwa [show 188 + (x - 188) = x by omega] at hh

theorem adjacencyChecksllrlrl (x : ℕ) (hl : 176 ≤ x) (hh : x < 193) :
    columnAdjOK x = true := by
  by_cases cut : x < 184
  ·
    have hh := adjacencyChecksllrlrll (⟨x - 176, by omega⟩ : Fin 8)
    rwa [show 176 + (x - 176) = x by omega] at hh
  ·
    exact adjacencyChecksllrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrlrrll : ∀ x : Fin 4, columnAdjOK (193 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrlrrlr : ∀ x : Fin 5, columnAdjOK (197 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksllrlrrl (x : ℕ) (hl : 193 ≤ x) (hh : x < 202) :
    columnAdjOK x = true := by
  by_cases cut : x < 197
  ·
    have hh := adjacencyChecksllrlrrll (⟨x - 193, by omega⟩ : Fin 4)
    rwa [show 193 + (x - 193) = x by omega] at hh
  ·
    have hh := adjacencyChecksllrlrrlr (⟨x - 197, by omega⟩ : Fin 5)
    rwa [show 197 + (x - 197) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrlrrrl : ∀ x : Fin 4, columnAdjOK (202 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrlrrrr : ∀ x : Fin 5, columnAdjOK (206 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksllrlrrr (x : ℕ) (hl : 202 ≤ x) (hh : x < 211) :
    columnAdjOK x = true := by
  by_cases cut : x < 206
  ·
    have hh := adjacencyChecksllrlrrrl (⟨x - 202, by omega⟩ : Fin 4)
    rwa [show 202 + (x - 202) = x by omega] at hh
  ·
    have hh := adjacencyChecksllrlrrrr (⟨x - 206, by omega⟩ : Fin 5)
    rwa [show 206 + (x - 206) = x by omega] at hh

theorem adjacencyChecksllrlrr (x : ℕ) (hl : 193 ≤ x) (hh : x < 211) :
    columnAdjOK x = true := by
  by_cases cut : x < 202
  ·
    exact adjacencyChecksllrlrrl x hl cut
  ·
    exact adjacencyChecksllrlrrr x (by omega) hh

theorem adjacencyChecksllrlr (x : ℕ) (hl : 176 ≤ x) (hh : x < 211) :
    columnAdjOK x = true := by
  by_cases cut : x < 193
  ·
    exact adjacencyChecksllrlrl x hl cut
  ·
    exact adjacencyChecksllrlrr x (by omega) hh

theorem adjacencyChecksllrl (x : ℕ) (hl : 141 ≤ x) (hh : x < 211) :
    columnAdjOK x = true := by
  by_cases cut : x < 176
  ·
    exact adjacencyChecksllrll x hl cut
  ·
    exact adjacencyChecksllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrrlll : ∀ x : Fin 8, columnAdjOK (211 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrrllrl : ∀ x : Fin 4, columnAdjOK (219 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrrllrr : ∀ x : Fin 5, columnAdjOK (223 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksllrrllr (x : ℕ) (hl : 219 ≤ x) (hh : x < 228) :
    columnAdjOK x = true := by
  by_cases cut : x < 223
  ·
    have hh := adjacencyChecksllrrllrl (⟨x - 219, by omega⟩ : Fin 4)
    rwa [show 219 + (x - 219) = x by omega] at hh
  ·
    have hh := adjacencyChecksllrrllrr (⟨x - 223, by omega⟩ : Fin 5)
    rwa [show 223 + (x - 223) = x by omega] at hh

theorem adjacencyChecksllrrll (x : ℕ) (hl : 211 ≤ x) (hh : x < 228) :
    columnAdjOK x = true := by
  by_cases cut : x < 219
  ·
    have hh := adjacencyChecksllrrlll (⟨x - 211, by omega⟩ : Fin 8)
    rwa [show 211 + (x - 211) = x by omega] at hh
  ·
    exact adjacencyChecksllrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrrlrll : ∀ x : Fin 4, columnAdjOK (228 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrrlrlr : ∀ x : Fin 5, columnAdjOK (232 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksllrrlrl (x : ℕ) (hl : 228 ≤ x) (hh : x < 237) :
    columnAdjOK x = true := by
  by_cases cut : x < 232
  ·
    have hh := adjacencyChecksllrrlrll (⟨x - 228, by omega⟩ : Fin 4)
    rwa [show 228 + (x - 228) = x by omega] at hh
  ·
    have hh := adjacencyChecksllrrlrlr (⟨x - 232, by omega⟩ : Fin 5)
    rwa [show 232 + (x - 232) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrrlrrl : ∀ x : Fin 4, columnAdjOK (237 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrrlrrr : ∀ x : Fin 5, columnAdjOK (241 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksllrrlrr (x : ℕ) (hl : 237 ≤ x) (hh : x < 246) :
    columnAdjOK x = true := by
  by_cases cut : x < 241
  ·
    have hh := adjacencyChecksllrrlrrl (⟨x - 237, by omega⟩ : Fin 4)
    rwa [show 237 + (x - 237) = x by omega] at hh
  ·
    have hh := adjacencyChecksllrrlrrr (⟨x - 241, by omega⟩ : Fin 5)
    rwa [show 241 + (x - 241) = x by omega] at hh

theorem adjacencyChecksllrrlr (x : ℕ) (hl : 228 ≤ x) (hh : x < 246) :
    columnAdjOK x = true := by
  by_cases cut : x < 237
  ·
    exact adjacencyChecksllrrlrl x hl cut
  ·
    exact adjacencyChecksllrrlrr x (by omega) hh

theorem adjacencyChecksllrrl (x : ℕ) (hl : 211 ≤ x) (hh : x < 246) :
    columnAdjOK x = true := by
  by_cases cut : x < 228
  ·
    exact adjacencyChecksllrrll x hl cut
  ·
    exact adjacencyChecksllrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrrrlll : ∀ x : Fin 4, columnAdjOK (246 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrrrllr : ∀ x : Fin 5, columnAdjOK (250 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksllrrrll (x : ℕ) (hl : 246 ≤ x) (hh : x < 255) :
    columnAdjOK x = true := by
  by_cases cut : x < 250
  ·
    have hh := adjacencyChecksllrrrlll (⟨x - 246, by omega⟩ : Fin 4)
    rwa [show 246 + (x - 246) = x by omega] at hh
  ·
    have hh := adjacencyChecksllrrrllr (⟨x - 250, by omega⟩ : Fin 5)
    rwa [show 250 + (x - 250) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrrrlrl : ∀ x : Fin 4, columnAdjOK (255 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrrrlrr : ∀ x : Fin 5, columnAdjOK (259 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksllrrrlr (x : ℕ) (hl : 255 ≤ x) (hh : x < 264) :
    columnAdjOK x = true := by
  by_cases cut : x < 259
  ·
    have hh := adjacencyChecksllrrrlrl (⟨x - 255, by omega⟩ : Fin 4)
    rwa [show 255 + (x - 255) = x by omega] at hh
  ·
    have hh := adjacencyChecksllrrrlrr (⟨x - 259, by omega⟩ : Fin 5)
    rwa [show 259 + (x - 259) = x by omega] at hh

theorem adjacencyChecksllrrrl (x : ℕ) (hl : 246 ≤ x) (hh : x < 264) :
    columnAdjOK x = true := by
  by_cases cut : x < 255
  ·
    exact adjacencyChecksllrrrll x hl cut
  ·
    exact adjacencyChecksllrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrrrrll : ∀ x : Fin 4, columnAdjOK (264 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrrrrlr : ∀ x : Fin 5, columnAdjOK (268 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksllrrrrl (x : ℕ) (hl : 264 ≤ x) (hh : x < 273) :
    columnAdjOK x = true := by
  by_cases cut : x < 268
  ·
    have hh := adjacencyChecksllrrrrll (⟨x - 264, by omega⟩ : Fin 4)
    rwa [show 264 + (x - 264) = x by omega] at hh
  ·
    have hh := adjacencyChecksllrrrrlr (⟨x - 268, by omega⟩ : Fin 5)
    rwa [show 268 + (x - 268) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrrrrrl : ∀ x : Fin 4, columnAdjOK (273 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksllrrrrrr : ∀ x : Fin 5, columnAdjOK (277 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksllrrrrr (x : ℕ) (hl : 273 ≤ x) (hh : x < 282) :
    columnAdjOK x = true := by
  by_cases cut : x < 277
  ·
    have hh := adjacencyChecksllrrrrrl (⟨x - 273, by omega⟩ : Fin 4)
    rwa [show 273 + (x - 273) = x by omega] at hh
  ·
    have hh := adjacencyChecksllrrrrrr (⟨x - 277, by omega⟩ : Fin 5)
    rwa [show 277 + (x - 277) = x by omega] at hh

theorem adjacencyChecksllrrrr (x : ℕ) (hl : 264 ≤ x) (hh : x < 282) :
    columnAdjOK x = true := by
  by_cases cut : x < 273
  ·
    exact adjacencyChecksllrrrrl x hl cut
  ·
    exact adjacencyChecksllrrrrr x (by omega) hh

theorem adjacencyChecksllrrr (x : ℕ) (hl : 246 ≤ x) (hh : x < 282) :
    columnAdjOK x = true := by
  by_cases cut : x < 264
  ·
    exact adjacencyChecksllrrrl x hl cut
  ·
    exact adjacencyChecksllrrrr x (by omega) hh

theorem adjacencyChecksllrr (x : ℕ) (hl : 211 ≤ x) (hh : x < 282) :
    columnAdjOK x = true := by
  by_cases cut : x < 246
  ·
    exact adjacencyChecksllrrl x hl cut
  ·
    exact adjacencyChecksllrrr x (by omega) hh

theorem adjacencyChecksllr (x : ℕ) (hl : 141 ≤ x) (hh : x < 282) :
    columnAdjOK x = true := by
  by_cases cut : x < 211
  ·
    exact adjacencyChecksllrl x hl cut
  ·
    exact adjacencyChecksllrr x (by omega) hh

theorem adjacencyChecksll (x : ℕ) (hl : 0 ≤ x) (hh : x < 282) :
    columnAdjOK x = true := by
  by_cases cut : x < 141
  ·
    exact adjacencyCheckslll x hl cut
  ·
    exact adjacencyChecksllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrlllll : ∀ x : Fin 8, columnAdjOK (282 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrllllrl : ∀ x : Fin 4, columnAdjOK (290 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrllllrr : ∀ x : Fin 5, columnAdjOK (294 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrllllr (x : ℕ) (hl : 290 ≤ x) (hh : x < 299) :
    columnAdjOK x = true := by
  by_cases cut : x < 294
  ·
    have hh := adjacencyCheckslrllllrl (⟨x - 290, by omega⟩ : Fin 4)
    rwa [show 290 + (x - 290) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrllllrr (⟨x - 294, by omega⟩ : Fin 5)
    rwa [show 294 + (x - 294) = x by omega] at hh

theorem adjacencyCheckslrllll (x : ℕ) (hl : 282 ≤ x) (hh : x < 299) :
    columnAdjOK x = true := by
  by_cases cut : x < 290
  ·
    have hh := adjacencyCheckslrlllll (⟨x - 282, by omega⟩ : Fin 8)
    rwa [show 282 + (x - 282) = x by omega] at hh
  ·
    exact adjacencyCheckslrllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrlllrll : ∀ x : Fin 4, columnAdjOK (299 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrlllrlr : ∀ x : Fin 5, columnAdjOK (303 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrlllrl (x : ℕ) (hl : 299 ≤ x) (hh : x < 308) :
    columnAdjOK x = true := by
  by_cases cut : x < 303
  ·
    have hh := adjacencyCheckslrlllrll (⟨x - 299, by omega⟩ : Fin 4)
    rwa [show 299 + (x - 299) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrlllrlr (⟨x - 303, by omega⟩ : Fin 5)
    rwa [show 303 + (x - 303) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrlllrrl : ∀ x : Fin 4, columnAdjOK (308 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrlllrrr : ∀ x : Fin 5, columnAdjOK (312 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrlllrr (x : ℕ) (hl : 308 ≤ x) (hh : x < 317) :
    columnAdjOK x = true := by
  by_cases cut : x < 312
  ·
    have hh := adjacencyCheckslrlllrrl (⟨x - 308, by omega⟩ : Fin 4)
    rwa [show 308 + (x - 308) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrlllrrr (⟨x - 312, by omega⟩ : Fin 5)
    rwa [show 312 + (x - 312) = x by omega] at hh

theorem adjacencyCheckslrlllr (x : ℕ) (hl : 299 ≤ x) (hh : x < 317) :
    columnAdjOK x = true := by
  by_cases cut : x < 308
  ·
    exact adjacencyCheckslrlllrl x hl cut
  ·
    exact adjacencyCheckslrlllrr x (by omega) hh

theorem adjacencyCheckslrlll (x : ℕ) (hl : 282 ≤ x) (hh : x < 317) :
    columnAdjOK x = true := by
  by_cases cut : x < 299
  ·
    exact adjacencyCheckslrllll x hl cut
  ·
    exact adjacencyCheckslrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrllrll : ∀ x : Fin 8, columnAdjOK (317 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrllrlrl : ∀ x : Fin 4, columnAdjOK (325 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrllrlrr : ∀ x : Fin 5, columnAdjOK (329 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrllrlr (x : ℕ) (hl : 325 ≤ x) (hh : x < 334) :
    columnAdjOK x = true := by
  by_cases cut : x < 329
  ·
    have hh := adjacencyCheckslrllrlrl (⟨x - 325, by omega⟩ : Fin 4)
    rwa [show 325 + (x - 325) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrllrlrr (⟨x - 329, by omega⟩ : Fin 5)
    rwa [show 329 + (x - 329) = x by omega] at hh

theorem adjacencyCheckslrllrl (x : ℕ) (hl : 317 ≤ x) (hh : x < 334) :
    columnAdjOK x = true := by
  by_cases cut : x < 325
  ·
    have hh := adjacencyCheckslrllrll (⟨x - 317, by omega⟩ : Fin 8)
    rwa [show 317 + (x - 317) = x by omega] at hh
  ·
    exact adjacencyCheckslrllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrllrrll : ∀ x : Fin 4, columnAdjOK (334 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrllrrlr : ∀ x : Fin 5, columnAdjOK (338 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrllrrl (x : ℕ) (hl : 334 ≤ x) (hh : x < 343) :
    columnAdjOK x = true := by
  by_cases cut : x < 338
  ·
    have hh := adjacencyCheckslrllrrll (⟨x - 334, by omega⟩ : Fin 4)
    rwa [show 334 + (x - 334) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrllrrlr (⟨x - 338, by omega⟩ : Fin 5)
    rwa [show 338 + (x - 338) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrllrrrl : ∀ x : Fin 4, columnAdjOK (343 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrllrrrr : ∀ x : Fin 5, columnAdjOK (347 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrllrrr (x : ℕ) (hl : 343 ≤ x) (hh : x < 352) :
    columnAdjOK x = true := by
  by_cases cut : x < 347
  ·
    have hh := adjacencyCheckslrllrrrl (⟨x - 343, by omega⟩ : Fin 4)
    rwa [show 343 + (x - 343) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrllrrrr (⟨x - 347, by omega⟩ : Fin 5)
    rwa [show 347 + (x - 347) = x by omega] at hh

theorem adjacencyCheckslrllrr (x : ℕ) (hl : 334 ≤ x) (hh : x < 352) :
    columnAdjOK x = true := by
  by_cases cut : x < 343
  ·
    exact adjacencyCheckslrllrrl x hl cut
  ·
    exact adjacencyCheckslrllrrr x (by omega) hh

theorem adjacencyCheckslrllr (x : ℕ) (hl : 317 ≤ x) (hh : x < 352) :
    columnAdjOK x = true := by
  by_cases cut : x < 334
  ·
    exact adjacencyCheckslrllrl x hl cut
  ·
    exact adjacencyCheckslrllrr x (by omega) hh

theorem adjacencyCheckslrll (x : ℕ) (hl : 282 ≤ x) (hh : x < 352) :
    columnAdjOK x = true := by
  by_cases cut : x < 317
  ·
    exact adjacencyCheckslrlll x hl cut
  ·
    exact adjacencyCheckslrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrlrlll : ∀ x : Fin 8, columnAdjOK (352 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrlrllrl : ∀ x : Fin 4, columnAdjOK (360 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrlrllrr : ∀ x : Fin 5, columnAdjOK (364 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrlrllr (x : ℕ) (hl : 360 ≤ x) (hh : x < 369) :
    columnAdjOK x = true := by
  by_cases cut : x < 364
  ·
    have hh := adjacencyCheckslrlrllrl (⟨x - 360, by omega⟩ : Fin 4)
    rwa [show 360 + (x - 360) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrlrllrr (⟨x - 364, by omega⟩ : Fin 5)
    rwa [show 364 + (x - 364) = x by omega] at hh

theorem adjacencyCheckslrlrll (x : ℕ) (hl : 352 ≤ x) (hh : x < 369) :
    columnAdjOK x = true := by
  by_cases cut : x < 360
  ·
    have hh := adjacencyCheckslrlrlll (⟨x - 352, by omega⟩ : Fin 8)
    rwa [show 352 + (x - 352) = x by omega] at hh
  ·
    exact adjacencyCheckslrlrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrlrlrll : ∀ x : Fin 4, columnAdjOK (369 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrlrlrlr : ∀ x : Fin 5, columnAdjOK (373 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrlrlrl (x : ℕ) (hl : 369 ≤ x) (hh : x < 378) :
    columnAdjOK x = true := by
  by_cases cut : x < 373
  ·
    have hh := adjacencyCheckslrlrlrll (⟨x - 369, by omega⟩ : Fin 4)
    rwa [show 369 + (x - 369) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrlrlrlr (⟨x - 373, by omega⟩ : Fin 5)
    rwa [show 373 + (x - 373) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrlrlrrl : ∀ x : Fin 4, columnAdjOK (378 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrlrlrrr : ∀ x : Fin 5, columnAdjOK (382 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrlrlrr (x : ℕ) (hl : 378 ≤ x) (hh : x < 387) :
    columnAdjOK x = true := by
  by_cases cut : x < 382
  ·
    have hh := adjacencyCheckslrlrlrrl (⟨x - 378, by omega⟩ : Fin 4)
    rwa [show 378 + (x - 378) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrlrlrrr (⟨x - 382, by omega⟩ : Fin 5)
    rwa [show 382 + (x - 382) = x by omega] at hh

theorem adjacencyCheckslrlrlr (x : ℕ) (hl : 369 ≤ x) (hh : x < 387) :
    columnAdjOK x = true := by
  by_cases cut : x < 378
  ·
    exact adjacencyCheckslrlrlrl x hl cut
  ·
    exact adjacencyCheckslrlrlrr x (by omega) hh

theorem adjacencyCheckslrlrl (x : ℕ) (hl : 352 ≤ x) (hh : x < 387) :
    columnAdjOK x = true := by
  by_cases cut : x < 369
  ·
    exact adjacencyCheckslrlrll x hl cut
  ·
    exact adjacencyCheckslrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrlrrlll : ∀ x : Fin 4, columnAdjOK (387 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrlrrllr : ∀ x : Fin 5, columnAdjOK (391 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrlrrll (x : ℕ) (hl : 387 ≤ x) (hh : x < 396) :
    columnAdjOK x = true := by
  by_cases cut : x < 391
  ·
    have hh := adjacencyCheckslrlrrlll (⟨x - 387, by omega⟩ : Fin 4)
    rwa [show 387 + (x - 387) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrlrrllr (⟨x - 391, by omega⟩ : Fin 5)
    rwa [show 391 + (x - 391) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrlrrlrl : ∀ x : Fin 4, columnAdjOK (396 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrlrrlrr : ∀ x : Fin 5, columnAdjOK (400 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrlrrlr (x : ℕ) (hl : 396 ≤ x) (hh : x < 405) :
    columnAdjOK x = true := by
  by_cases cut : x < 400
  ·
    have hh := adjacencyCheckslrlrrlrl (⟨x - 396, by omega⟩ : Fin 4)
    rwa [show 396 + (x - 396) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrlrrlrr (⟨x - 400, by omega⟩ : Fin 5)
    rwa [show 400 + (x - 400) = x by omega] at hh

theorem adjacencyCheckslrlrrl (x : ℕ) (hl : 387 ≤ x) (hh : x < 405) :
    columnAdjOK x = true := by
  by_cases cut : x < 396
  ·
    exact adjacencyCheckslrlrrll x hl cut
  ·
    exact adjacencyCheckslrlrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrlrrrll : ∀ x : Fin 4, columnAdjOK (405 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrlrrrlr : ∀ x : Fin 5, columnAdjOK (409 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrlrrrl (x : ℕ) (hl : 405 ≤ x) (hh : x < 414) :
    columnAdjOK x = true := by
  by_cases cut : x < 409
  ·
    have hh := adjacencyCheckslrlrrrll (⟨x - 405, by omega⟩ : Fin 4)
    rwa [show 405 + (x - 405) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrlrrrlr (⟨x - 409, by omega⟩ : Fin 5)
    rwa [show 409 + (x - 409) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrlrrrrl : ∀ x : Fin 4, columnAdjOK (414 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrlrrrrr : ∀ x : Fin 5, columnAdjOK (418 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrlrrrr (x : ℕ) (hl : 414 ≤ x) (hh : x < 423) :
    columnAdjOK x = true := by
  by_cases cut : x < 418
  ·
    have hh := adjacencyCheckslrlrrrrl (⟨x - 414, by omega⟩ : Fin 4)
    rwa [show 414 + (x - 414) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrlrrrrr (⟨x - 418, by omega⟩ : Fin 5)
    rwa [show 418 + (x - 418) = x by omega] at hh

theorem adjacencyCheckslrlrrr (x : ℕ) (hl : 405 ≤ x) (hh : x < 423) :
    columnAdjOK x = true := by
  by_cases cut : x < 414
  ·
    exact adjacencyCheckslrlrrrl x hl cut
  ·
    exact adjacencyCheckslrlrrrr x (by omega) hh

theorem adjacencyCheckslrlrr (x : ℕ) (hl : 387 ≤ x) (hh : x < 423) :
    columnAdjOK x = true := by
  by_cases cut : x < 405
  ·
    exact adjacencyCheckslrlrrl x hl cut
  ·
    exact adjacencyCheckslrlrrr x (by omega) hh

theorem adjacencyCheckslrlr (x : ℕ) (hl : 352 ≤ x) (hh : x < 423) :
    columnAdjOK x = true := by
  by_cases cut : x < 387
  ·
    exact adjacencyCheckslrlrl x hl cut
  ·
    exact adjacencyCheckslrlrr x (by omega) hh

theorem adjacencyCheckslrl (x : ℕ) (hl : 282 ≤ x) (hh : x < 423) :
    columnAdjOK x = true := by
  by_cases cut : x < 352
  ·
    exact adjacencyCheckslrll x hl cut
  ·
    exact adjacencyCheckslrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrllll : ∀ x : Fin 8, columnAdjOK (423 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrlllrl : ∀ x : Fin 4, columnAdjOK (431 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrlllrr : ∀ x : Fin 5, columnAdjOK (435 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrrlllr (x : ℕ) (hl : 431 ≤ x) (hh : x < 440) :
    columnAdjOK x = true := by
  by_cases cut : x < 435
  ·
    have hh := adjacencyCheckslrrlllrl (⟨x - 431, by omega⟩ : Fin 4)
    rwa [show 431 + (x - 431) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrrlllrr (⟨x - 435, by omega⟩ : Fin 5)
    rwa [show 435 + (x - 435) = x by omega] at hh

theorem adjacencyCheckslrrlll (x : ℕ) (hl : 423 ≤ x) (hh : x < 440) :
    columnAdjOK x = true := by
  by_cases cut : x < 431
  ·
    have hh := adjacencyCheckslrrllll (⟨x - 423, by omega⟩ : Fin 8)
    rwa [show 423 + (x - 423) = x by omega] at hh
  ·
    exact adjacencyCheckslrrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrllrll : ∀ x : Fin 4, columnAdjOK (440 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrllrlr : ∀ x : Fin 5, columnAdjOK (444 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrrllrl (x : ℕ) (hl : 440 ≤ x) (hh : x < 449) :
    columnAdjOK x = true := by
  by_cases cut : x < 444
  ·
    have hh := adjacencyCheckslrrllrll (⟨x - 440, by omega⟩ : Fin 4)
    rwa [show 440 + (x - 440) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrrllrlr (⟨x - 444, by omega⟩ : Fin 5)
    rwa [show 444 + (x - 444) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrllrrl : ∀ x : Fin 4, columnAdjOK (449 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrllrrr : ∀ x : Fin 5, columnAdjOK (453 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrrllrr (x : ℕ) (hl : 449 ≤ x) (hh : x < 458) :
    columnAdjOK x = true := by
  by_cases cut : x < 453
  ·
    have hh := adjacencyCheckslrrllrrl (⟨x - 449, by omega⟩ : Fin 4)
    rwa [show 449 + (x - 449) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrrllrrr (⟨x - 453, by omega⟩ : Fin 5)
    rwa [show 453 + (x - 453) = x by omega] at hh

theorem adjacencyCheckslrrllr (x : ℕ) (hl : 440 ≤ x) (hh : x < 458) :
    columnAdjOK x = true := by
  by_cases cut : x < 449
  ·
    exact adjacencyCheckslrrllrl x hl cut
  ·
    exact adjacencyCheckslrrllrr x (by omega) hh

theorem adjacencyCheckslrrll (x : ℕ) (hl : 423 ≤ x) (hh : x < 458) :
    columnAdjOK x = true := by
  by_cases cut : x < 440
  ·
    exact adjacencyCheckslrrlll x hl cut
  ·
    exact adjacencyCheckslrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrlrll : ∀ x : Fin 8, columnAdjOK (458 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrlrlrl : ∀ x : Fin 4, columnAdjOK (466 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrlrlrr : ∀ x : Fin 5, columnAdjOK (470 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrrlrlr (x : ℕ) (hl : 466 ≤ x) (hh : x < 475) :
    columnAdjOK x = true := by
  by_cases cut : x < 470
  ·
    have hh := adjacencyCheckslrrlrlrl (⟨x - 466, by omega⟩ : Fin 4)
    rwa [show 466 + (x - 466) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrrlrlrr (⟨x - 470, by omega⟩ : Fin 5)
    rwa [show 470 + (x - 470) = x by omega] at hh

theorem adjacencyCheckslrrlrl (x : ℕ) (hl : 458 ≤ x) (hh : x < 475) :
    columnAdjOK x = true := by
  by_cases cut : x < 466
  ·
    have hh := adjacencyCheckslrrlrll (⟨x - 458, by omega⟩ : Fin 8)
    rwa [show 458 + (x - 458) = x by omega] at hh
  ·
    exact adjacencyCheckslrrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrlrrll : ∀ x : Fin 4, columnAdjOK (475 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrlrrlr : ∀ x : Fin 5, columnAdjOK (479 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrrlrrl (x : ℕ) (hl : 475 ≤ x) (hh : x < 484) :
    columnAdjOK x = true := by
  by_cases cut : x < 479
  ·
    have hh := adjacencyCheckslrrlrrll (⟨x - 475, by omega⟩ : Fin 4)
    rwa [show 475 + (x - 475) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrrlrrlr (⟨x - 479, by omega⟩ : Fin 5)
    rwa [show 479 + (x - 479) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrlrrrl : ∀ x : Fin 4, columnAdjOK (484 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrlrrrr : ∀ x : Fin 5, columnAdjOK (488 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrrlrrr (x : ℕ) (hl : 484 ≤ x) (hh : x < 493) :
    columnAdjOK x = true := by
  by_cases cut : x < 488
  ·
    have hh := adjacencyCheckslrrlrrrl (⟨x - 484, by omega⟩ : Fin 4)
    rwa [show 484 + (x - 484) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrrlrrrr (⟨x - 488, by omega⟩ : Fin 5)
    rwa [show 488 + (x - 488) = x by omega] at hh

theorem adjacencyCheckslrrlrr (x : ℕ) (hl : 475 ≤ x) (hh : x < 493) :
    columnAdjOK x = true := by
  by_cases cut : x < 484
  ·
    exact adjacencyCheckslrrlrrl x hl cut
  ·
    exact adjacencyCheckslrrlrrr x (by omega) hh

theorem adjacencyCheckslrrlr (x : ℕ) (hl : 458 ≤ x) (hh : x < 493) :
    columnAdjOK x = true := by
  by_cases cut : x < 475
  ·
    exact adjacencyCheckslrrlrl x hl cut
  ·
    exact adjacencyCheckslrrlrr x (by omega) hh

theorem adjacencyCheckslrrl (x : ℕ) (hl : 423 ≤ x) (hh : x < 493) :
    columnAdjOK x = true := by
  by_cases cut : x < 458
  ·
    exact adjacencyCheckslrrll x hl cut
  ·
    exact adjacencyCheckslrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrrlll : ∀ x : Fin 8, columnAdjOK (493 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrrllrl : ∀ x : Fin 4, columnAdjOK (501 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrrllrr : ∀ x : Fin 5, columnAdjOK (505 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrrrllr (x : ℕ) (hl : 501 ≤ x) (hh : x < 510) :
    columnAdjOK x = true := by
  by_cases cut : x < 505
  ·
    have hh := adjacencyCheckslrrrllrl (⟨x - 501, by omega⟩ : Fin 4)
    rwa [show 501 + (x - 501) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrrrllrr (⟨x - 505, by omega⟩ : Fin 5)
    rwa [show 505 + (x - 505) = x by omega] at hh

theorem adjacencyCheckslrrrll (x : ℕ) (hl : 493 ≤ x) (hh : x < 510) :
    columnAdjOK x = true := by
  by_cases cut : x < 501
  ·
    have hh := adjacencyCheckslrrrlll (⟨x - 493, by omega⟩ : Fin 8)
    rwa [show 493 + (x - 493) = x by omega] at hh
  ·
    exact adjacencyCheckslrrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrrlrll : ∀ x : Fin 4, columnAdjOK (510 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrrlrlr : ∀ x : Fin 5, columnAdjOK (514 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrrrlrl (x : ℕ) (hl : 510 ≤ x) (hh : x < 519) :
    columnAdjOK x = true := by
  by_cases cut : x < 514
  ·
    have hh := adjacencyCheckslrrrlrll (⟨x - 510, by omega⟩ : Fin 4)
    rwa [show 510 + (x - 510) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrrrlrlr (⟨x - 514, by omega⟩ : Fin 5)
    rwa [show 514 + (x - 514) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrrlrrl : ∀ x : Fin 4, columnAdjOK (519 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrrlrrr : ∀ x : Fin 5, columnAdjOK (523 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrrrlrr (x : ℕ) (hl : 519 ≤ x) (hh : x < 528) :
    columnAdjOK x = true := by
  by_cases cut : x < 523
  ·
    have hh := adjacencyCheckslrrrlrrl (⟨x - 519, by omega⟩ : Fin 4)
    rwa [show 519 + (x - 519) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrrrlrrr (⟨x - 523, by omega⟩ : Fin 5)
    rwa [show 523 + (x - 523) = x by omega] at hh

theorem adjacencyCheckslrrrlr (x : ℕ) (hl : 510 ≤ x) (hh : x < 528) :
    columnAdjOK x = true := by
  by_cases cut : x < 519
  ·
    exact adjacencyCheckslrrrlrl x hl cut
  ·
    exact adjacencyCheckslrrrlrr x (by omega) hh

theorem adjacencyCheckslrrrl (x : ℕ) (hl : 493 ≤ x) (hh : x < 528) :
    columnAdjOK x = true := by
  by_cases cut : x < 510
  ·
    exact adjacencyCheckslrrrll x hl cut
  ·
    exact adjacencyCheckslrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrrrlll : ∀ x : Fin 4, columnAdjOK (528 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrrrllr : ∀ x : Fin 5, columnAdjOK (532 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrrrrll (x : ℕ) (hl : 528 ≤ x) (hh : x < 537) :
    columnAdjOK x = true := by
  by_cases cut : x < 532
  ·
    have hh := adjacencyCheckslrrrrlll (⟨x - 528, by omega⟩ : Fin 4)
    rwa [show 528 + (x - 528) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrrrrllr (⟨x - 532, by omega⟩ : Fin 5)
    rwa [show 532 + (x - 532) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrrrlrl : ∀ x : Fin 4, columnAdjOK (537 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrrrlrr : ∀ x : Fin 5, columnAdjOK (541 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrrrrlr (x : ℕ) (hl : 537 ≤ x) (hh : x < 546) :
    columnAdjOK x = true := by
  by_cases cut : x < 541
  ·
    have hh := adjacencyCheckslrrrrlrl (⟨x - 537, by omega⟩ : Fin 4)
    rwa [show 537 + (x - 537) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrrrrlrr (⟨x - 541, by omega⟩ : Fin 5)
    rwa [show 541 + (x - 541) = x by omega] at hh

theorem adjacencyCheckslrrrrl (x : ℕ) (hl : 528 ≤ x) (hh : x < 546) :
    columnAdjOK x = true := by
  by_cases cut : x < 537
  ·
    exact adjacencyCheckslrrrrll x hl cut
  ·
    exact adjacencyCheckslrrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrrrrll : ∀ x : Fin 4, columnAdjOK (546 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrrrrlr : ∀ x : Fin 5, columnAdjOK (550 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrrrrrl (x : ℕ) (hl : 546 ≤ x) (hh : x < 555) :
    columnAdjOK x = true := by
  by_cases cut : x < 550
  ·
    have hh := adjacencyCheckslrrrrrll (⟨x - 546, by omega⟩ : Fin 4)
    rwa [show 546 + (x - 546) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrrrrrlr (⟨x - 550, by omega⟩ : Fin 5)
    rwa [show 550 + (x - 550) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrrrrrl : ∀ x : Fin 4, columnAdjOK (555 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyCheckslrrrrrrr : ∀ x : Fin 5, columnAdjOK (559 + x.val) = true := by
  decide +kernel

theorem adjacencyCheckslrrrrrr (x : ℕ) (hl : 555 ≤ x) (hh : x < 564) :
    columnAdjOK x = true := by
  by_cases cut : x < 559
  ·
    have hh := adjacencyCheckslrrrrrrl (⟨x - 555, by omega⟩ : Fin 4)
    rwa [show 555 + (x - 555) = x by omega] at hh
  ·
    have hh := adjacencyCheckslrrrrrrr (⟨x - 559, by omega⟩ : Fin 5)
    rwa [show 559 + (x - 559) = x by omega] at hh

theorem adjacencyCheckslrrrrr (x : ℕ) (hl : 546 ≤ x) (hh : x < 564) :
    columnAdjOK x = true := by
  by_cases cut : x < 555
  ·
    exact adjacencyCheckslrrrrrl x hl cut
  ·
    exact adjacencyCheckslrrrrrr x (by omega) hh

theorem adjacencyCheckslrrrr (x : ℕ) (hl : 528 ≤ x) (hh : x < 564) :
    columnAdjOK x = true := by
  by_cases cut : x < 546
  ·
    exact adjacencyCheckslrrrrl x hl cut
  ·
    exact adjacencyCheckslrrrrr x (by omega) hh

theorem adjacencyCheckslrrr (x : ℕ) (hl : 493 ≤ x) (hh : x < 564) :
    columnAdjOK x = true := by
  by_cases cut : x < 528
  ·
    exact adjacencyCheckslrrrl x hl cut
  ·
    exact adjacencyCheckslrrrr x (by omega) hh

theorem adjacencyCheckslrr (x : ℕ) (hl : 423 ≤ x) (hh : x < 564) :
    columnAdjOK x = true := by
  by_cases cut : x < 493
  ·
    exact adjacencyCheckslrrl x hl cut
  ·
    exact adjacencyCheckslrrr x (by omega) hh

theorem adjacencyCheckslr (x : ℕ) (hl : 282 ≤ x) (hh : x < 564) :
    columnAdjOK x = true := by
  by_cases cut : x < 423
  ·
    exact adjacencyCheckslrl x hl cut
  ·
    exact adjacencyCheckslrr x (by omega) hh

theorem adjacencyChecksl (x : ℕ) (hl : 0 ≤ x) (hh : x < 564) :
    columnAdjOK x = true := by
  by_cases cut : x < 282
  ·
    exact adjacencyChecksll x hl cut
  ·
    exact adjacencyCheckslr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrllllll : ∀ x : Fin 8, columnAdjOK (564 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlllllrl : ∀ x : Fin 4, columnAdjOK (572 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlllllrr : ∀ x : Fin 5, columnAdjOK (576 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrlllllr (x : ℕ) (hl : 572 ≤ x) (hh : x < 581) :
    columnAdjOK x = true := by
  by_cases cut : x < 576
  ·
    have hh := adjacencyChecksrlllllrl (⟨x - 572, by omega⟩ : Fin 4)
    rwa [show 572 + (x - 572) = x by omega] at hh
  ·
    have hh := adjacencyChecksrlllllrr (⟨x - 576, by omega⟩ : Fin 5)
    rwa [show 576 + (x - 576) = x by omega] at hh

theorem adjacencyChecksrlllll (x : ℕ) (hl : 564 ≤ x) (hh : x < 581) :
    columnAdjOK x = true := by
  by_cases cut : x < 572
  ·
    have hh := adjacencyChecksrllllll (⟨x - 564, by omega⟩ : Fin 8)
    rwa [show 564 + (x - 564) = x by omega] at hh
  ·
    exact adjacencyChecksrlllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrllllrll : ∀ x : Fin 4, columnAdjOK (581 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrllllrlr : ∀ x : Fin 5, columnAdjOK (585 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrllllrl (x : ℕ) (hl : 581 ≤ x) (hh : x < 590) :
    columnAdjOK x = true := by
  by_cases cut : x < 585
  ·
    have hh := adjacencyChecksrllllrll (⟨x - 581, by omega⟩ : Fin 4)
    rwa [show 581 + (x - 581) = x by omega] at hh
  ·
    have hh := adjacencyChecksrllllrlr (⟨x - 585, by omega⟩ : Fin 5)
    rwa [show 585 + (x - 585) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrllllrrl : ∀ x : Fin 4, columnAdjOK (590 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrllllrrr : ∀ x : Fin 5, columnAdjOK (594 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrllllrr (x : ℕ) (hl : 590 ≤ x) (hh : x < 599) :
    columnAdjOK x = true := by
  by_cases cut : x < 594
  ·
    have hh := adjacencyChecksrllllrrl (⟨x - 590, by omega⟩ : Fin 4)
    rwa [show 590 + (x - 590) = x by omega] at hh
  ·
    have hh := adjacencyChecksrllllrrr (⟨x - 594, by omega⟩ : Fin 5)
    rwa [show 594 + (x - 594) = x by omega] at hh

theorem adjacencyChecksrllllr (x : ℕ) (hl : 581 ≤ x) (hh : x < 599) :
    columnAdjOK x = true := by
  by_cases cut : x < 590
  ·
    exact adjacencyChecksrllllrl x hl cut
  ·
    exact adjacencyChecksrllllrr x (by omega) hh

theorem adjacencyChecksrllll (x : ℕ) (hl : 564 ≤ x) (hh : x < 599) :
    columnAdjOK x = true := by
  by_cases cut : x < 581
  ·
    exact adjacencyChecksrlllll x hl cut
  ·
    exact adjacencyChecksrllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlllrll : ∀ x : Fin 8, columnAdjOK (599 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlllrlrl : ∀ x : Fin 4, columnAdjOK (607 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlllrlrr : ∀ x : Fin 5, columnAdjOK (611 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrlllrlr (x : ℕ) (hl : 607 ≤ x) (hh : x < 616) :
    columnAdjOK x = true := by
  by_cases cut : x < 611
  ·
    have hh := adjacencyChecksrlllrlrl (⟨x - 607, by omega⟩ : Fin 4)
    rwa [show 607 + (x - 607) = x by omega] at hh
  ·
    have hh := adjacencyChecksrlllrlrr (⟨x - 611, by omega⟩ : Fin 5)
    rwa [show 611 + (x - 611) = x by omega] at hh

theorem adjacencyChecksrlllrl (x : ℕ) (hl : 599 ≤ x) (hh : x < 616) :
    columnAdjOK x = true := by
  by_cases cut : x < 607
  ·
    have hh := adjacencyChecksrlllrll (⟨x - 599, by omega⟩ : Fin 8)
    rwa [show 599 + (x - 599) = x by omega] at hh
  ·
    exact adjacencyChecksrlllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlllrrll : ∀ x : Fin 4, columnAdjOK (616 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlllrrlr : ∀ x : Fin 5, columnAdjOK (620 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrlllrrl (x : ℕ) (hl : 616 ≤ x) (hh : x < 625) :
    columnAdjOK x = true := by
  by_cases cut : x < 620
  ·
    have hh := adjacencyChecksrlllrrll (⟨x - 616, by omega⟩ : Fin 4)
    rwa [show 616 + (x - 616) = x by omega] at hh
  ·
    have hh := adjacencyChecksrlllrrlr (⟨x - 620, by omega⟩ : Fin 5)
    rwa [show 620 + (x - 620) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlllrrrl : ∀ x : Fin 4, columnAdjOK (625 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlllrrrr : ∀ x : Fin 5, columnAdjOK (629 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrlllrrr (x : ℕ) (hl : 625 ≤ x) (hh : x < 634) :
    columnAdjOK x = true := by
  by_cases cut : x < 629
  ·
    have hh := adjacencyChecksrlllrrrl (⟨x - 625, by omega⟩ : Fin 4)
    rwa [show 625 + (x - 625) = x by omega] at hh
  ·
    have hh := adjacencyChecksrlllrrrr (⟨x - 629, by omega⟩ : Fin 5)
    rwa [show 629 + (x - 629) = x by omega] at hh

theorem adjacencyChecksrlllrr (x : ℕ) (hl : 616 ≤ x) (hh : x < 634) :
    columnAdjOK x = true := by
  by_cases cut : x < 625
  ·
    exact adjacencyChecksrlllrrl x hl cut
  ·
    exact adjacencyChecksrlllrrr x (by omega) hh

theorem adjacencyChecksrlllr (x : ℕ) (hl : 599 ≤ x) (hh : x < 634) :
    columnAdjOK x = true := by
  by_cases cut : x < 616
  ·
    exact adjacencyChecksrlllrl x hl cut
  ·
    exact adjacencyChecksrlllrr x (by omega) hh

theorem adjacencyChecksrlll (x : ℕ) (hl : 564 ≤ x) (hh : x < 634) :
    columnAdjOK x = true := by
  by_cases cut : x < 599
  ·
    exact adjacencyChecksrllll x hl cut
  ·
    exact adjacencyChecksrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrllrlll : ∀ x : Fin 8, columnAdjOK (634 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrllrllrl : ∀ x : Fin 4, columnAdjOK (642 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrllrllrr : ∀ x : Fin 5, columnAdjOK (646 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrllrllr (x : ℕ) (hl : 642 ≤ x) (hh : x < 651) :
    columnAdjOK x = true := by
  by_cases cut : x < 646
  ·
    have hh := adjacencyChecksrllrllrl (⟨x - 642, by omega⟩ : Fin 4)
    rwa [show 642 + (x - 642) = x by omega] at hh
  ·
    have hh := adjacencyChecksrllrllrr (⟨x - 646, by omega⟩ : Fin 5)
    rwa [show 646 + (x - 646) = x by omega] at hh

theorem adjacencyChecksrllrll (x : ℕ) (hl : 634 ≤ x) (hh : x < 651) :
    columnAdjOK x = true := by
  by_cases cut : x < 642
  ·
    have hh := adjacencyChecksrllrlll (⟨x - 634, by omega⟩ : Fin 8)
    rwa [show 634 + (x - 634) = x by omega] at hh
  ·
    exact adjacencyChecksrllrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrllrlrll : ∀ x : Fin 4, columnAdjOK (651 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrllrlrlr : ∀ x : Fin 5, columnAdjOK (655 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrllrlrl (x : ℕ) (hl : 651 ≤ x) (hh : x < 660) :
    columnAdjOK x = true := by
  by_cases cut : x < 655
  ·
    have hh := adjacencyChecksrllrlrll (⟨x - 651, by omega⟩ : Fin 4)
    rwa [show 651 + (x - 651) = x by omega] at hh
  ·
    have hh := adjacencyChecksrllrlrlr (⟨x - 655, by omega⟩ : Fin 5)
    rwa [show 655 + (x - 655) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrllrlrrl : ∀ x : Fin 4, columnAdjOK (660 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrllrlrrr : ∀ x : Fin 5, columnAdjOK (664 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrllrlrr (x : ℕ) (hl : 660 ≤ x) (hh : x < 669) :
    columnAdjOK x = true := by
  by_cases cut : x < 664
  ·
    have hh := adjacencyChecksrllrlrrl (⟨x - 660, by omega⟩ : Fin 4)
    rwa [show 660 + (x - 660) = x by omega] at hh
  ·
    have hh := adjacencyChecksrllrlrrr (⟨x - 664, by omega⟩ : Fin 5)
    rwa [show 664 + (x - 664) = x by omega] at hh

theorem adjacencyChecksrllrlr (x : ℕ) (hl : 651 ≤ x) (hh : x < 669) :
    columnAdjOK x = true := by
  by_cases cut : x < 660
  ·
    exact adjacencyChecksrllrlrl x hl cut
  ·
    exact adjacencyChecksrllrlrr x (by omega) hh

theorem adjacencyChecksrllrl (x : ℕ) (hl : 634 ≤ x) (hh : x < 669) :
    columnAdjOK x = true := by
  by_cases cut : x < 651
  ·
    exact adjacencyChecksrllrll x hl cut
  ·
    exact adjacencyChecksrllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrllrrlll : ∀ x : Fin 4, columnAdjOK (669 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrllrrllr : ∀ x : Fin 5, columnAdjOK (673 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrllrrll (x : ℕ) (hl : 669 ≤ x) (hh : x < 678) :
    columnAdjOK x = true := by
  by_cases cut : x < 673
  ·
    have hh := adjacencyChecksrllrrlll (⟨x - 669, by omega⟩ : Fin 4)
    rwa [show 669 + (x - 669) = x by omega] at hh
  ·
    have hh := adjacencyChecksrllrrllr (⟨x - 673, by omega⟩ : Fin 5)
    rwa [show 673 + (x - 673) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrllrrlrl : ∀ x : Fin 4, columnAdjOK (678 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrllrrlrr : ∀ x : Fin 5, columnAdjOK (682 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrllrrlr (x : ℕ) (hl : 678 ≤ x) (hh : x < 687) :
    columnAdjOK x = true := by
  by_cases cut : x < 682
  ·
    have hh := adjacencyChecksrllrrlrl (⟨x - 678, by omega⟩ : Fin 4)
    rwa [show 678 + (x - 678) = x by omega] at hh
  ·
    have hh := adjacencyChecksrllrrlrr (⟨x - 682, by omega⟩ : Fin 5)
    rwa [show 682 + (x - 682) = x by omega] at hh

theorem adjacencyChecksrllrrl (x : ℕ) (hl : 669 ≤ x) (hh : x < 687) :
    columnAdjOK x = true := by
  by_cases cut : x < 678
  ·
    exact adjacencyChecksrllrrll x hl cut
  ·
    exact adjacencyChecksrllrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrllrrrll : ∀ x : Fin 4, columnAdjOK (687 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrllrrrlr : ∀ x : Fin 5, columnAdjOK (691 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrllrrrl (x : ℕ) (hl : 687 ≤ x) (hh : x < 696) :
    columnAdjOK x = true := by
  by_cases cut : x < 691
  ·
    have hh := adjacencyChecksrllrrrll (⟨x - 687, by omega⟩ : Fin 4)
    rwa [show 687 + (x - 687) = x by omega] at hh
  ·
    have hh := adjacencyChecksrllrrrlr (⟨x - 691, by omega⟩ : Fin 5)
    rwa [show 691 + (x - 691) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrllrrrrl : ∀ x : Fin 4, columnAdjOK (696 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrllrrrrr : ∀ x : Fin 5, columnAdjOK (700 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrllrrrr (x : ℕ) (hl : 696 ≤ x) (hh : x < 705) :
    columnAdjOK x = true := by
  by_cases cut : x < 700
  ·
    have hh := adjacencyChecksrllrrrrl (⟨x - 696, by omega⟩ : Fin 4)
    rwa [show 696 + (x - 696) = x by omega] at hh
  ·
    have hh := adjacencyChecksrllrrrrr (⟨x - 700, by omega⟩ : Fin 5)
    rwa [show 700 + (x - 700) = x by omega] at hh

theorem adjacencyChecksrllrrr (x : ℕ) (hl : 687 ≤ x) (hh : x < 705) :
    columnAdjOK x = true := by
  by_cases cut : x < 696
  ·
    exact adjacencyChecksrllrrrl x hl cut
  ·
    exact adjacencyChecksrllrrrr x (by omega) hh

theorem adjacencyChecksrllrr (x : ℕ) (hl : 669 ≤ x) (hh : x < 705) :
    columnAdjOK x = true := by
  by_cases cut : x < 687
  ·
    exact adjacencyChecksrllrrl x hl cut
  ·
    exact adjacencyChecksrllrrr x (by omega) hh

theorem adjacencyChecksrllr (x : ℕ) (hl : 634 ≤ x) (hh : x < 705) :
    columnAdjOK x = true := by
  by_cases cut : x < 669
  ·
    exact adjacencyChecksrllrl x hl cut
  ·
    exact adjacencyChecksrllrr x (by omega) hh

theorem adjacencyChecksrll (x : ℕ) (hl : 564 ≤ x) (hh : x < 705) :
    columnAdjOK x = true := by
  by_cases cut : x < 634
  ·
    exact adjacencyChecksrlll x hl cut
  ·
    exact adjacencyChecksrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrllll : ∀ x : Fin 8, columnAdjOK (705 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrlllrl : ∀ x : Fin 4, columnAdjOK (713 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrlllrr : ∀ x : Fin 5, columnAdjOK (717 + x.val) = true := by
  decide +kernel

end JR13
