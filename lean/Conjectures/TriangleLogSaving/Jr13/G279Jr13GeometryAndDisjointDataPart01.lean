import Conjectures.TriangleLogSaving.Jr13.G279Jr13GeometryAndDisjointDataPart00

namespace JR13
open Finset

theorem geometryChecksllrlrlr (x : ℕ) (hl : 184 ≤ x) (hh : x < 193) :
    checkGeometry x = true := by
  by_cases cut : x < 188
  ·
    have hh := geometryChecksllrlrlrl (⟨x - 184, by omega⟩ : Fin 4)
    rwa [show 184 + (x - 184) = x by omega] at hh
  ·
    have hh := geometryChecksllrlrlrr (⟨x - 188, by omega⟩ : Fin 5)
    rwa [show 188 + (x - 188) = x by omega] at hh

theorem geometryChecksllrlrl (x : ℕ) (hl : 176 ≤ x) (hh : x < 193) :
    checkGeometry x = true := by
  by_cases cut : x < 184
  ·
    have hh := geometryChecksllrlrll (⟨x - 176, by omega⟩ : Fin 8)
    rwa [show 176 + (x - 176) = x by omega] at hh
  ·
    exact geometryChecksllrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrlrrll : ∀ x : Fin 4, checkGeometry (193 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrlrrlr : ∀ x : Fin 5, checkGeometry (197 + x.val) = true := by
  decide +kernel

theorem geometryChecksllrlrrl (x : ℕ) (hl : 193 ≤ x) (hh : x < 202) :
    checkGeometry x = true := by
  by_cases cut : x < 197
  ·
    have hh := geometryChecksllrlrrll (⟨x - 193, by omega⟩ : Fin 4)
    rwa [show 193 + (x - 193) = x by omega] at hh
  ·
    have hh := geometryChecksllrlrrlr (⟨x - 197, by omega⟩ : Fin 5)
    rwa [show 197 + (x - 197) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrlrrrl : ∀ x : Fin 4, checkGeometry (202 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrlrrrr : ∀ x : Fin 5, checkGeometry (206 + x.val) = true := by
  decide +kernel

theorem geometryChecksllrlrrr (x : ℕ) (hl : 202 ≤ x) (hh : x < 211) :
    checkGeometry x = true := by
  by_cases cut : x < 206
  ·
    have hh := geometryChecksllrlrrrl (⟨x - 202, by omega⟩ : Fin 4)
    rwa [show 202 + (x - 202) = x by omega] at hh
  ·
    have hh := geometryChecksllrlrrrr (⟨x - 206, by omega⟩ : Fin 5)
    rwa [show 206 + (x - 206) = x by omega] at hh

theorem geometryChecksllrlrr (x : ℕ) (hl : 193 ≤ x) (hh : x < 211) :
    checkGeometry x = true := by
  by_cases cut : x < 202
  ·
    exact geometryChecksllrlrrl x hl cut
  ·
    exact geometryChecksllrlrrr x (by omega) hh

theorem geometryChecksllrlr (x : ℕ) (hl : 176 ≤ x) (hh : x < 211) :
    checkGeometry x = true := by
  by_cases cut : x < 193
  ·
    exact geometryChecksllrlrl x hl cut
  ·
    exact geometryChecksllrlrr x (by omega) hh

theorem geometryChecksllrl (x : ℕ) (hl : 141 ≤ x) (hh : x < 211) :
    checkGeometry x = true := by
  by_cases cut : x < 176
  ·
    exact geometryChecksllrll x hl cut
  ·
    exact geometryChecksllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrrlll : ∀ x : Fin 8, checkGeometry (211 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrrllrl : ∀ x : Fin 4, checkGeometry (219 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrrllrr : ∀ x : Fin 5, checkGeometry (223 + x.val) = true := by
  decide +kernel

theorem geometryChecksllrrllr (x : ℕ) (hl : 219 ≤ x) (hh : x < 228) :
    checkGeometry x = true := by
  by_cases cut : x < 223
  ·
    have hh := geometryChecksllrrllrl (⟨x - 219, by omega⟩ : Fin 4)
    rwa [show 219 + (x - 219) = x by omega] at hh
  ·
    have hh := geometryChecksllrrllrr (⟨x - 223, by omega⟩ : Fin 5)
    rwa [show 223 + (x - 223) = x by omega] at hh

theorem geometryChecksllrrll (x : ℕ) (hl : 211 ≤ x) (hh : x < 228) :
    checkGeometry x = true := by
  by_cases cut : x < 219
  ·
    have hh := geometryChecksllrrlll (⟨x - 211, by omega⟩ : Fin 8)
    rwa [show 211 + (x - 211) = x by omega] at hh
  ·
    exact geometryChecksllrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrrlrll : ∀ x : Fin 4, checkGeometry (228 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrrlrlr : ∀ x : Fin 5, checkGeometry (232 + x.val) = true := by
  decide +kernel

theorem geometryChecksllrrlrl (x : ℕ) (hl : 228 ≤ x) (hh : x < 237) :
    checkGeometry x = true := by
  by_cases cut : x < 232
  ·
    have hh := geometryChecksllrrlrll (⟨x - 228, by omega⟩ : Fin 4)
    rwa [show 228 + (x - 228) = x by omega] at hh
  ·
    have hh := geometryChecksllrrlrlr (⟨x - 232, by omega⟩ : Fin 5)
    rwa [show 232 + (x - 232) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrrlrrl : ∀ x : Fin 4, checkGeometry (237 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrrlrrr : ∀ x : Fin 5, checkGeometry (241 + x.val) = true := by
  decide +kernel

theorem geometryChecksllrrlrr (x : ℕ) (hl : 237 ≤ x) (hh : x < 246) :
    checkGeometry x = true := by
  by_cases cut : x < 241
  ·
    have hh := geometryChecksllrrlrrl (⟨x - 237, by omega⟩ : Fin 4)
    rwa [show 237 + (x - 237) = x by omega] at hh
  ·
    have hh := geometryChecksllrrlrrr (⟨x - 241, by omega⟩ : Fin 5)
    rwa [show 241 + (x - 241) = x by omega] at hh

theorem geometryChecksllrrlr (x : ℕ) (hl : 228 ≤ x) (hh : x < 246) :
    checkGeometry x = true := by
  by_cases cut : x < 237
  ·
    exact geometryChecksllrrlrl x hl cut
  ·
    exact geometryChecksllrrlrr x (by omega) hh

theorem geometryChecksllrrl (x : ℕ) (hl : 211 ≤ x) (hh : x < 246) :
    checkGeometry x = true := by
  by_cases cut : x < 228
  ·
    exact geometryChecksllrrll x hl cut
  ·
    exact geometryChecksllrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrrrlll : ∀ x : Fin 4, checkGeometry (246 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrrrllr : ∀ x : Fin 5, checkGeometry (250 + x.val) = true := by
  decide +kernel

theorem geometryChecksllrrrll (x : ℕ) (hl : 246 ≤ x) (hh : x < 255) :
    checkGeometry x = true := by
  by_cases cut : x < 250
  ·
    have hh := geometryChecksllrrrlll (⟨x - 246, by omega⟩ : Fin 4)
    rwa [show 246 + (x - 246) = x by omega] at hh
  ·
    have hh := geometryChecksllrrrllr (⟨x - 250, by omega⟩ : Fin 5)
    rwa [show 250 + (x - 250) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrrrlrl : ∀ x : Fin 4, checkGeometry (255 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrrrlrr : ∀ x : Fin 5, checkGeometry (259 + x.val) = true := by
  decide +kernel

theorem geometryChecksllrrrlr (x : ℕ) (hl : 255 ≤ x) (hh : x < 264) :
    checkGeometry x = true := by
  by_cases cut : x < 259
  ·
    have hh := geometryChecksllrrrlrl (⟨x - 255, by omega⟩ : Fin 4)
    rwa [show 255 + (x - 255) = x by omega] at hh
  ·
    have hh := geometryChecksllrrrlrr (⟨x - 259, by omega⟩ : Fin 5)
    rwa [show 259 + (x - 259) = x by omega] at hh

theorem geometryChecksllrrrl (x : ℕ) (hl : 246 ≤ x) (hh : x < 264) :
    checkGeometry x = true := by
  by_cases cut : x < 255
  ·
    exact geometryChecksllrrrll x hl cut
  ·
    exact geometryChecksllrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrrrrll : ∀ x : Fin 4, checkGeometry (264 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrrrrlr : ∀ x : Fin 5, checkGeometry (268 + x.val) = true := by
  decide +kernel

theorem geometryChecksllrrrrl (x : ℕ) (hl : 264 ≤ x) (hh : x < 273) :
    checkGeometry x = true := by
  by_cases cut : x < 268
  ·
    have hh := geometryChecksllrrrrll (⟨x - 264, by omega⟩ : Fin 4)
    rwa [show 264 + (x - 264) = x by omega] at hh
  ·
    have hh := geometryChecksllrrrrlr (⟨x - 268, by omega⟩ : Fin 5)
    rwa [show 268 + (x - 268) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrrrrrl : ∀ x : Fin 4, checkGeometry (273 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksllrrrrrr : ∀ x : Fin 5, checkGeometry (277 + x.val) = true := by
  decide +kernel

theorem geometryChecksllrrrrr (x : ℕ) (hl : 273 ≤ x) (hh : x < 282) :
    checkGeometry x = true := by
  by_cases cut : x < 277
  ·
    have hh := geometryChecksllrrrrrl (⟨x - 273, by omega⟩ : Fin 4)
    rwa [show 273 + (x - 273) = x by omega] at hh
  ·
    have hh := geometryChecksllrrrrrr (⟨x - 277, by omega⟩ : Fin 5)
    rwa [show 277 + (x - 277) = x by omega] at hh

theorem geometryChecksllrrrr (x : ℕ) (hl : 264 ≤ x) (hh : x < 282) :
    checkGeometry x = true := by
  by_cases cut : x < 273
  ·
    exact geometryChecksllrrrrl x hl cut
  ·
    exact geometryChecksllrrrrr x (by omega) hh

theorem geometryChecksllrrr (x : ℕ) (hl : 246 ≤ x) (hh : x < 282) :
    checkGeometry x = true := by
  by_cases cut : x < 264
  ·
    exact geometryChecksllrrrl x hl cut
  ·
    exact geometryChecksllrrrr x (by omega) hh

theorem geometryChecksllrr (x : ℕ) (hl : 211 ≤ x) (hh : x < 282) :
    checkGeometry x = true := by
  by_cases cut : x < 246
  ·
    exact geometryChecksllrrl x hl cut
  ·
    exact geometryChecksllrrr x (by omega) hh

theorem geometryChecksllr (x : ℕ) (hl : 141 ≤ x) (hh : x < 282) :
    checkGeometry x = true := by
  by_cases cut : x < 211
  ·
    exact geometryChecksllrl x hl cut
  ·
    exact geometryChecksllrr x (by omega) hh

theorem geometryChecksll (x : ℕ) (hl : 0 ≤ x) (hh : x < 282) :
    checkGeometry x = true := by
  by_cases cut : x < 141
  ·
    exact geometryCheckslll x hl cut
  ·
    exact geometryChecksllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrlllll : ∀ x : Fin 8, checkGeometry (282 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrllllrl : ∀ x : Fin 4, checkGeometry (290 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrllllrr : ∀ x : Fin 5, checkGeometry (294 + x.val) = true := by
  decide +kernel

theorem geometryCheckslrllllr (x : ℕ) (hl : 290 ≤ x) (hh : x < 299) :
    checkGeometry x = true := by
  by_cases cut : x < 294
  ·
    have hh := geometryCheckslrllllrl (⟨x - 290, by omega⟩ : Fin 4)
    rwa [show 290 + (x - 290) = x by omega] at hh
  ·
    have hh := geometryCheckslrllllrr (⟨x - 294, by omega⟩ : Fin 5)
    rwa [show 294 + (x - 294) = x by omega] at hh

theorem geometryCheckslrllll (x : ℕ) (hl : 282 ≤ x) (hh : x < 299) :
    checkGeometry x = true := by
  by_cases cut : x < 290
  ·
    have hh := geometryCheckslrlllll (⟨x - 282, by omega⟩ : Fin 8)
    rwa [show 282 + (x - 282) = x by omega] at hh
  ·
    exact geometryCheckslrllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrlllrll : ∀ x : Fin 4, checkGeometry (299 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrlllrlr : ∀ x : Fin 5, checkGeometry (303 + x.val) = true := by
  decide +kernel

theorem geometryCheckslrlllrl (x : ℕ) (hl : 299 ≤ x) (hh : x < 308) :
    checkGeometry x = true := by
  by_cases cut : x < 303
  ·
    have hh := geometryCheckslrlllrll (⟨x - 299, by omega⟩ : Fin 4)
    rwa [show 299 + (x - 299) = x by omega] at hh
  ·
    have hh := geometryCheckslrlllrlr (⟨x - 303, by omega⟩ : Fin 5)
    rwa [show 303 + (x - 303) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrlllrrl : ∀ x : Fin 4, checkGeometry (308 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrlllrrr : ∀ x : Fin 5, checkGeometry (312 + x.val) = true := by
  decide +kernel

theorem geometryCheckslrlllrr (x : ℕ) (hl : 308 ≤ x) (hh : x < 317) :
    checkGeometry x = true := by
  by_cases cut : x < 312
  ·
    have hh := geometryCheckslrlllrrl (⟨x - 308, by omega⟩ : Fin 4)
    rwa [show 308 + (x - 308) = x by omega] at hh
  ·
    have hh := geometryCheckslrlllrrr (⟨x - 312, by omega⟩ : Fin 5)
    rwa [show 312 + (x - 312) = x by omega] at hh

theorem geometryCheckslrlllr (x : ℕ) (hl : 299 ≤ x) (hh : x < 317) :
    checkGeometry x = true := by
  by_cases cut : x < 308
  ·
    exact geometryCheckslrlllrl x hl cut
  ·
    exact geometryCheckslrlllrr x (by omega) hh

theorem geometryCheckslrlll (x : ℕ) (hl : 282 ≤ x) (hh : x < 317) :
    checkGeometry x = true := by
  by_cases cut : x < 299
  ·
    exact geometryCheckslrllll x hl cut
  ·
    exact geometryCheckslrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrllrll : ∀ x : Fin 8, checkGeometry (317 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrllrlrl : ∀ x : Fin 4, checkGeometry (325 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrllrlrr : ∀ x : Fin 5, checkGeometry (329 + x.val) = true := by
  decide +kernel

theorem geometryCheckslrllrlr (x : ℕ) (hl : 325 ≤ x) (hh : x < 334) :
    checkGeometry x = true := by
  by_cases cut : x < 329
  ·
    have hh := geometryCheckslrllrlrl (⟨x - 325, by omega⟩ : Fin 4)
    rwa [show 325 + (x - 325) = x by omega] at hh
  ·
    have hh := geometryCheckslrllrlrr (⟨x - 329, by omega⟩ : Fin 5)
    rwa [show 329 + (x - 329) = x by omega] at hh

theorem geometryCheckslrllrl (x : ℕ) (hl : 317 ≤ x) (hh : x < 334) :
    checkGeometry x = true := by
  by_cases cut : x < 325
  ·
    have hh := geometryCheckslrllrll (⟨x - 317, by omega⟩ : Fin 8)
    rwa [show 317 + (x - 317) = x by omega] at hh
  ·
    exact geometryCheckslrllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrllrrll : ∀ x : Fin 4, checkGeometry (334 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrllrrlr : ∀ x : Fin 5, checkGeometry (338 + x.val) = true := by
  decide +kernel

theorem geometryCheckslrllrrl (x : ℕ) (hl : 334 ≤ x) (hh : x < 343) :
    checkGeometry x = true := by
  by_cases cut : x < 338
  ·
    have hh := geometryCheckslrllrrll (⟨x - 334, by omega⟩ : Fin 4)
    rwa [show 334 + (x - 334) = x by omega] at hh
  ·
    have hh := geometryCheckslrllrrlr (⟨x - 338, by omega⟩ : Fin 5)
    rwa [show 338 + (x - 338) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrllrrrl : ∀ x : Fin 4, checkGeometry (343 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrllrrrr : ∀ x : Fin 5, checkGeometry (347 + x.val) = true := by
  decide +kernel

theorem geometryCheckslrllrrr (x : ℕ) (hl : 343 ≤ x) (hh : x < 352) :
    checkGeometry x = true := by
  by_cases cut : x < 347
  ·
    have hh := geometryCheckslrllrrrl (⟨x - 343, by omega⟩ : Fin 4)
    rwa [show 343 + (x - 343) = x by omega] at hh
  ·
    have hh := geometryCheckslrllrrrr (⟨x - 347, by omega⟩ : Fin 5)
    rwa [show 347 + (x - 347) = x by omega] at hh

theorem geometryCheckslrllrr (x : ℕ) (hl : 334 ≤ x) (hh : x < 352) :
    checkGeometry x = true := by
  by_cases cut : x < 343
  ·
    exact geometryCheckslrllrrl x hl cut
  ·
    exact geometryCheckslrllrrr x (by omega) hh

theorem geometryCheckslrllr (x : ℕ) (hl : 317 ≤ x) (hh : x < 352) :
    checkGeometry x = true := by
  by_cases cut : x < 334
  ·
    exact geometryCheckslrllrl x hl cut
  ·
    exact geometryCheckslrllrr x (by omega) hh

theorem geometryCheckslrll (x : ℕ) (hl : 282 ≤ x) (hh : x < 352) :
    checkGeometry x = true := by
  by_cases cut : x < 317
  ·
    exact geometryCheckslrlll x hl cut
  ·
    exact geometryCheckslrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrlrlll : ∀ x : Fin 8, checkGeometry (352 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrlrllrl : ∀ x : Fin 4, checkGeometry (360 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrlrllrr : ∀ x : Fin 5, checkGeometry (364 + x.val) = true := by
  decide +kernel

end JR13
