import Conjectures.TriangleLogSaving.Jr13.G283Jr13PackedDataPart01

namespace JR13
open Finset

theorem packedRootChecksllrrrrlrl (x : ℕ) (hl : 269 ≤ x) (hh : x < 271) :
    fullRoot x = true := by
  by_cases cut : x < 270
  ·
    have hh := packedRootChecksllrrrrlrll (⟨x - 269, by omega⟩ : Fin 1)
    rwa [show 269 + (x - 269) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrrrlrlr (⟨x - 270, by omega⟩ : Fin 1)
    rwa [show 270 + (x - 270) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrrlrrl : ∀ x : Fin 1, fullRoot (271 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrrlrrrl : ∀ x : Fin 1, fullRoot (272 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrrlrrrr : ∀ x : Fin 1, fullRoot (273 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrrrlrrr (x : ℕ) (hl : 272 ≤ x) (hh : x < 274) :
    fullRoot x = true := by
  by_cases cut : x < 273
  ·
    have hh := packedRootChecksllrrrrlrrrl (⟨x - 272, by omega⟩ : Fin 1)
    rwa [show 272 + (x - 272) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrrrlrrrr (⟨x - 273, by omega⟩ : Fin 1)
    rwa [show 273 + (x - 273) = x by omega] at hh

theorem packedRootChecksllrrrrlrr (x : ℕ) (hl : 271 ≤ x) (hh : x < 274) :
    fullRoot x = true := by
  by_cases cut : x < 272
  ·
    have hh := packedRootChecksllrrrrlrrl (⟨x - 271, by omega⟩ : Fin 1)
    rwa [show 271 + (x - 271) = x by omega] at hh
  ·
    exact packedRootChecksllrrrrlrrr x (by omega) hh

theorem packedRootChecksllrrrrlr (x : ℕ) (hl : 269 ≤ x) (hh : x < 274) :
    fullRoot x = true := by
  by_cases cut : x < 271
  ·
    exact packedRootChecksllrrrrlrl x hl cut
  ·
    exact packedRootChecksllrrrrlrr x (by omega) hh

theorem packedRootChecksllrrrrl (x : ℕ) (hl : 265 ≤ x) (hh : x < 274) :
    fullRoot x = true := by
  by_cases cut : x < 269
  ·
    exact packedRootChecksllrrrrll x hl cut
  ·
    exact packedRootChecksllrrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrrrlll : ∀ x : Fin 1, fullRoot (274 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrrrllr : ∀ x : Fin 1, fullRoot (275 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrrrrll (x : ℕ) (hl : 274 ≤ x) (hh : x < 276) :
    fullRoot x = true := by
  by_cases cut : x < 275
  ·
    have hh := packedRootChecksllrrrrrlll (⟨x - 274, by omega⟩ : Fin 1)
    rwa [show 274 + (x - 274) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrrrrllr (⟨x - 275, by omega⟩ : Fin 1)
    rwa [show 275 + (x - 275) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrrrlrl : ∀ x : Fin 1, fullRoot (276 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrrrlrr : ∀ x : Fin 1, fullRoot (277 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrrrrlr (x : ℕ) (hl : 276 ≤ x) (hh : x < 278) :
    fullRoot x = true := by
  by_cases cut : x < 277
  ·
    have hh := packedRootChecksllrrrrrlrl (⟨x - 276, by omega⟩ : Fin 1)
    rwa [show 276 + (x - 276) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrrrrlrr (⟨x - 277, by omega⟩ : Fin 1)
    rwa [show 277 + (x - 277) = x by omega] at hh

theorem packedRootChecksllrrrrrl (x : ℕ) (hl : 274 ≤ x) (hh : x < 278) :
    fullRoot x = true := by
  by_cases cut : x < 276
  ·
    exact packedRootChecksllrrrrrll x hl cut
  ·
    exact packedRootChecksllrrrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrrrrll : ∀ x : Fin 1, fullRoot (278 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrrrrlr : ∀ x : Fin 1, fullRoot (279 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrrrrrl (x : ℕ) (hl : 278 ≤ x) (hh : x < 280) :
    fullRoot x = true := by
  by_cases cut : x < 279
  ·
    have hh := packedRootChecksllrrrrrrll (⟨x - 278, by omega⟩ : Fin 1)
    rwa [show 278 + (x - 278) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrrrrrlr (⟨x - 279, by omega⟩ : Fin 1)
    rwa [show 279 + (x - 279) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrrrrrl : ∀ x : Fin 1, fullRoot (280 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrrrrrrl : ∀ x : Fin 1, fullRoot (281 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksllrrrrrrrrr : ∀ x : Fin 1, fullRoot (282 + x.val) = true := by
  decide +kernel

theorem packedRootChecksllrrrrrrrr (x : ℕ) (hl : 281 ≤ x) (hh : x < 283) :
    fullRoot x = true := by
  by_cases cut : x < 282
  ·
    have hh := packedRootChecksllrrrrrrrrl (⟨x - 281, by omega⟩ : Fin 1)
    rwa [show 281 + (x - 281) = x by omega] at hh
  ·
    have hh := packedRootChecksllrrrrrrrrr (⟨x - 282, by omega⟩ : Fin 1)
    rwa [show 282 + (x - 282) = x by omega] at hh

theorem packedRootChecksllrrrrrrr (x : ℕ) (hl : 280 ≤ x) (hh : x < 283) :
    fullRoot x = true := by
  by_cases cut : x < 281
  ·
    have hh := packedRootChecksllrrrrrrrl (⟨x - 280, by omega⟩ : Fin 1)
    rwa [show 280 + (x - 280) = x by omega] at hh
  ·
    exact packedRootChecksllrrrrrrrr x (by omega) hh

theorem packedRootChecksllrrrrrr (x : ℕ) (hl : 278 ≤ x) (hh : x < 283) :
    fullRoot x = true := by
  by_cases cut : x < 280
  ·
    exact packedRootChecksllrrrrrrl x hl cut
  ·
    exact packedRootChecksllrrrrrrr x (by omega) hh

theorem packedRootChecksllrrrrr (x : ℕ) (hl : 274 ≤ x) (hh : x < 283) :
    fullRoot x = true := by
  by_cases cut : x < 278
  ·
    exact packedRootChecksllrrrrrl x hl cut
  ·
    exact packedRootChecksllrrrrrr x (by omega) hh

theorem packedRootChecksllrrrr (x : ℕ) (hl : 265 ≤ x) (hh : x < 283) :
    fullRoot x = true := by
  by_cases cut : x < 274
  ·
    exact packedRootChecksllrrrrl x hl cut
  ·
    exact packedRootChecksllrrrrr x (by omega) hh

theorem packedRootChecksllrrr (x : ℕ) (hl : 247 ≤ x) (hh : x < 283) :
    fullRoot x = true := by
  by_cases cut : x < 265
  ·
    exact packedRootChecksllrrrl x hl cut
  ·
    exact packedRootChecksllrrrr x (by omega) hh

theorem packedRootChecksllrr (x : ℕ) (hl : 212 ≤ x) (hh : x < 283) :
    fullRoot x = true := by
  by_cases cut : x < 247
  ·
    exact packedRootChecksllrrl x hl cut
  ·
    exact packedRootChecksllrrr x (by omega) hh

theorem packedRootChecksllr (x : ℕ) (hl : 141 ≤ x) (hh : x < 283) :
    fullRoot x = true := by
  by_cases cut : x < 212
  ·
    exact packedRootChecksllrl x hl cut
  ·
    exact packedRootChecksllrr x (by omega) hh

theorem packedRootChecksll (x : ℕ) (hl : 0 ≤ x) (hh : x < 283) :
    fullRoot x = true := by
  by_cases cut : x < 141
  ·
    exact packedRootCheckslll x hl cut
  ·
    exact packedRootChecksllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllllllll : ∀ x : Fin 1, fullRoot (283 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlllllllr : ∀ x : Fin 1, fullRoot (284 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlllllll (x : ℕ) (hl : 283 ≤ x) (hh : x < 285) :
    fullRoot x = true := by
  by_cases cut : x < 284
  ·
    have hh := packedRootCheckslrllllllll (⟨x - 283, by omega⟩ : Fin 1)
    rwa [show 283 + (x - 283) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlllllllr (⟨x - 284, by omega⟩ : Fin 1)
    rwa [show 284 + (x - 284) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllllllrl : ∀ x : Fin 1, fullRoot (285 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllllllrr : ∀ x : Fin 1, fullRoot (286 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrllllllr (x : ℕ) (hl : 285 ≤ x) (hh : x < 287) :
    fullRoot x = true := by
  by_cases cut : x < 286
  ·
    have hh := packedRootCheckslrllllllrl (⟨x - 285, by omega⟩ : Fin 1)
    rwa [show 285 + (x - 285) = x by omega] at hh
  ·
    have hh := packedRootCheckslrllllllrr (⟨x - 286, by omega⟩ : Fin 1)
    rwa [show 286 + (x - 286) = x by omega] at hh

theorem packedRootCheckslrllllll (x : ℕ) (hl : 283 ≤ x) (hh : x < 287) :
    fullRoot x = true := by
  by_cases cut : x < 285
  ·
    exact packedRootCheckslrlllllll x hl cut
  ·
    exact packedRootCheckslrllllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlllllrll : ∀ x : Fin 1, fullRoot (287 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlllllrlr : ∀ x : Fin 1, fullRoot (288 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlllllrl (x : ℕ) (hl : 287 ≤ x) (hh : x < 289) :
    fullRoot x = true := by
  by_cases cut : x < 288
  ·
    have hh := packedRootCheckslrlllllrll (⟨x - 287, by omega⟩ : Fin 1)
    rwa [show 287 + (x - 287) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlllllrlr (⟨x - 288, by omega⟩ : Fin 1)
    rwa [show 288 + (x - 288) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlllllrrl : ∀ x : Fin 1, fullRoot (289 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlllllrrr : ∀ x : Fin 1, fullRoot (290 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlllllrr (x : ℕ) (hl : 289 ≤ x) (hh : x < 291) :
    fullRoot x = true := by
  by_cases cut : x < 290
  ·
    have hh := packedRootCheckslrlllllrrl (⟨x - 289, by omega⟩ : Fin 1)
    rwa [show 289 + (x - 289) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlllllrrr (⟨x - 290, by omega⟩ : Fin 1)
    rwa [show 290 + (x - 290) = x by omega] at hh

theorem packedRootCheckslrlllllr (x : ℕ) (hl : 287 ≤ x) (hh : x < 291) :
    fullRoot x = true := by
  by_cases cut : x < 289
  ·
    exact packedRootCheckslrlllllrl x hl cut
  ·
    exact packedRootCheckslrlllllrr x (by omega) hh

theorem packedRootCheckslrlllll (x : ℕ) (hl : 283 ≤ x) (hh : x < 291) :
    fullRoot x = true := by
  by_cases cut : x < 287
  ·
    exact packedRootCheckslrllllll x hl cut
  ·
    exact packedRootCheckslrlllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllllrlll : ∀ x : Fin 1, fullRoot (291 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllllrllr : ∀ x : Fin 1, fullRoot (292 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrllllrll (x : ℕ) (hl : 291 ≤ x) (hh : x < 293) :
    fullRoot x = true := by
  by_cases cut : x < 292
  ·
    have hh := packedRootCheckslrllllrlll (⟨x - 291, by omega⟩ : Fin 1)
    rwa [show 291 + (x - 291) = x by omega] at hh
  ·
    have hh := packedRootCheckslrllllrllr (⟨x - 292, by omega⟩ : Fin 1)
    rwa [show 292 + (x - 292) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllllrlrl : ∀ x : Fin 1, fullRoot (293 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllllrlrr : ∀ x : Fin 1, fullRoot (294 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrllllrlr (x : ℕ) (hl : 293 ≤ x) (hh : x < 295) :
    fullRoot x = true := by
  by_cases cut : x < 294
  ·
    have hh := packedRootCheckslrllllrlrl (⟨x - 293, by omega⟩ : Fin 1)
    rwa [show 293 + (x - 293) = x by omega] at hh
  ·
    have hh := packedRootCheckslrllllrlrr (⟨x - 294, by omega⟩ : Fin 1)
    rwa [show 294 + (x - 294) = x by omega] at hh

theorem packedRootCheckslrllllrl (x : ℕ) (hl : 291 ≤ x) (hh : x < 295) :
    fullRoot x = true := by
  by_cases cut : x < 293
  ·
    exact packedRootCheckslrllllrll x hl cut
  ·
    exact packedRootCheckslrllllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllllrrll : ∀ x : Fin 1, fullRoot (295 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllllrrlr : ∀ x : Fin 1, fullRoot (296 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrllllrrl (x : ℕ) (hl : 295 ≤ x) (hh : x < 297) :
    fullRoot x = true := by
  by_cases cut : x < 296
  ·
    have hh := packedRootCheckslrllllrrll (⟨x - 295, by omega⟩ : Fin 1)
    rwa [show 295 + (x - 295) = x by omega] at hh
  ·
    have hh := packedRootCheckslrllllrrlr (⟨x - 296, by omega⟩ : Fin 1)
    rwa [show 296 + (x - 296) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllllrrrl : ∀ x : Fin 1, fullRoot (297 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllllrrrrl : ∀ x : Fin 1, fullRoot (298 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllllrrrrr : ∀ x : Fin 1, fullRoot (299 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrllllrrrr (x : ℕ) (hl : 298 ≤ x) (hh : x < 300) :
    fullRoot x = true := by
  by_cases cut : x < 299
  ·
    have hh := packedRootCheckslrllllrrrrl (⟨x - 298, by omega⟩ : Fin 1)
    rwa [show 298 + (x - 298) = x by omega] at hh
  ·
    have hh := packedRootCheckslrllllrrrrr (⟨x - 299, by omega⟩ : Fin 1)
    rwa [show 299 + (x - 299) = x by omega] at hh

theorem packedRootCheckslrllllrrr (x : ℕ) (hl : 297 ≤ x) (hh : x < 300) :
    fullRoot x = true := by
  by_cases cut : x < 298
  ·
    have hh := packedRootCheckslrllllrrrl (⟨x - 297, by omega⟩ : Fin 1)
    rwa [show 297 + (x - 297) = x by omega] at hh
  ·
    exact packedRootCheckslrllllrrrr x (by omega) hh

theorem packedRootCheckslrllllrr (x : ℕ) (hl : 295 ≤ x) (hh : x < 300) :
    fullRoot x = true := by
  by_cases cut : x < 297
  ·
    exact packedRootCheckslrllllrrl x hl cut
  ·
    exact packedRootCheckslrllllrrr x (by omega) hh

theorem packedRootCheckslrllllr (x : ℕ) (hl : 291 ≤ x) (hh : x < 300) :
    fullRoot x = true := by
  by_cases cut : x < 295
  ·
    exact packedRootCheckslrllllrl x hl cut
  ·
    exact packedRootCheckslrllllrr x (by omega) hh

theorem packedRootCheckslrllll (x : ℕ) (hl : 283 ≤ x) (hh : x < 300) :
    fullRoot x = true := by
  by_cases cut : x < 291
  ·
    exact packedRootCheckslrlllll x hl cut
  ·
    exact packedRootCheckslrllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlllrllll : ∀ x : Fin 1, fullRoot (300 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlllrlllr : ∀ x : Fin 1, fullRoot (301 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlllrlll (x : ℕ) (hl : 300 ≤ x) (hh : x < 302) :
    fullRoot x = true := by
  by_cases cut : x < 301
  ·
    have hh := packedRootCheckslrlllrllll (⟨x - 300, by omega⟩ : Fin 1)
    rwa [show 300 + (x - 300) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlllrlllr (⟨x - 301, by omega⟩ : Fin 1)
    rwa [show 301 + (x - 301) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlllrllrl : ∀ x : Fin 1, fullRoot (302 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlllrllrr : ∀ x : Fin 1, fullRoot (303 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlllrllr (x : ℕ) (hl : 302 ≤ x) (hh : x < 304) :
    fullRoot x = true := by
  by_cases cut : x < 303
  ·
    have hh := packedRootCheckslrlllrllrl (⟨x - 302, by omega⟩ : Fin 1)
    rwa [show 302 + (x - 302) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlllrllrr (⟨x - 303, by omega⟩ : Fin 1)
    rwa [show 303 + (x - 303) = x by omega] at hh

theorem packedRootCheckslrlllrll (x : ℕ) (hl : 300 ≤ x) (hh : x < 304) :
    fullRoot x = true := by
  by_cases cut : x < 302
  ·
    exact packedRootCheckslrlllrlll x hl cut
  ·
    exact packedRootCheckslrlllrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlllrlrll : ∀ x : Fin 1, fullRoot (304 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlllrlrlr : ∀ x : Fin 1, fullRoot (305 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlllrlrl (x : ℕ) (hl : 304 ≤ x) (hh : x < 306) :
    fullRoot x = true := by
  by_cases cut : x < 305
  ·
    have hh := packedRootCheckslrlllrlrll (⟨x - 304, by omega⟩ : Fin 1)
    rwa [show 304 + (x - 304) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlllrlrlr (⟨x - 305, by omega⟩ : Fin 1)
    rwa [show 305 + (x - 305) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlllrlrrl : ∀ x : Fin 1, fullRoot (306 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlllrlrrrl : ∀ x : Fin 1, fullRoot (307 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlllrlrrrr : ∀ x : Fin 1, fullRoot (308 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlllrlrrr (x : ℕ) (hl : 307 ≤ x) (hh : x < 309) :
    fullRoot x = true := by
  by_cases cut : x < 308
  ·
    have hh := packedRootCheckslrlllrlrrrl (⟨x - 307, by omega⟩ : Fin 1)
    rwa [show 307 + (x - 307) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlllrlrrrr (⟨x - 308, by omega⟩ : Fin 1)
    rwa [show 308 + (x - 308) = x by omega] at hh

theorem packedRootCheckslrlllrlrr (x : ℕ) (hl : 306 ≤ x) (hh : x < 309) :
    fullRoot x = true := by
  by_cases cut : x < 307
  ·
    have hh := packedRootCheckslrlllrlrrl (⟨x - 306, by omega⟩ : Fin 1)
    rwa [show 306 + (x - 306) = x by omega] at hh
  ·
    exact packedRootCheckslrlllrlrrr x (by omega) hh

theorem packedRootCheckslrlllrlr (x : ℕ) (hl : 304 ≤ x) (hh : x < 309) :
    fullRoot x = true := by
  by_cases cut : x < 306
  ·
    exact packedRootCheckslrlllrlrl x hl cut
  ·
    exact packedRootCheckslrlllrlrr x (by omega) hh

theorem packedRootCheckslrlllrl (x : ℕ) (hl : 300 ≤ x) (hh : x < 309) :
    fullRoot x = true := by
  by_cases cut : x < 304
  ·
    exact packedRootCheckslrlllrll x hl cut
  ·
    exact packedRootCheckslrlllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlllrrlll : ∀ x : Fin 1, fullRoot (309 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlllrrllr : ∀ x : Fin 1, fullRoot (310 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlllrrll (x : ℕ) (hl : 309 ≤ x) (hh : x < 311) :
    fullRoot x = true := by
  by_cases cut : x < 310
  ·
    have hh := packedRootCheckslrlllrrlll (⟨x - 309, by omega⟩ : Fin 1)
    rwa [show 309 + (x - 309) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlllrrllr (⟨x - 310, by omega⟩ : Fin 1)
    rwa [show 310 + (x - 310) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlllrrlrl : ∀ x : Fin 1, fullRoot (311 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlllrrlrr : ∀ x : Fin 1, fullRoot (312 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlllrrlr (x : ℕ) (hl : 311 ≤ x) (hh : x < 313) :
    fullRoot x = true := by
  by_cases cut : x < 312
  ·
    have hh := packedRootCheckslrlllrrlrl (⟨x - 311, by omega⟩ : Fin 1)
    rwa [show 311 + (x - 311) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlllrrlrr (⟨x - 312, by omega⟩ : Fin 1)
    rwa [show 312 + (x - 312) = x by omega] at hh

theorem packedRootCheckslrlllrrl (x : ℕ) (hl : 309 ≤ x) (hh : x < 313) :
    fullRoot x = true := by
  by_cases cut : x < 311
  ·
    exact packedRootCheckslrlllrrll x hl cut
  ·
    exact packedRootCheckslrlllrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlllrrrll : ∀ x : Fin 1, fullRoot (313 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlllrrrlr : ∀ x : Fin 1, fullRoot (314 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlllrrrl (x : ℕ) (hl : 313 ≤ x) (hh : x < 315) :
    fullRoot x = true := by
  by_cases cut : x < 314
  ·
    have hh := packedRootCheckslrlllrrrll (⟨x - 313, by omega⟩ : Fin 1)
    rwa [show 313 + (x - 313) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlllrrrlr (⟨x - 314, by omega⟩ : Fin 1)
    rwa [show 314 + (x - 314) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlllrrrrl : ∀ x : Fin 1, fullRoot (315 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlllrrrrrl : ∀ x : Fin 1, fullRoot (316 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlllrrrrrr : ∀ x : Fin 1, fullRoot (317 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlllrrrrr (x : ℕ) (hl : 316 ≤ x) (hh : x < 318) :
    fullRoot x = true := by
  by_cases cut : x < 317
  ·
    have hh := packedRootCheckslrlllrrrrrl (⟨x - 316, by omega⟩ : Fin 1)
    rwa [show 316 + (x - 316) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlllrrrrrr (⟨x - 317, by omega⟩ : Fin 1)
    rwa [show 317 + (x - 317) = x by omega] at hh

theorem packedRootCheckslrlllrrrr (x : ℕ) (hl : 315 ≤ x) (hh : x < 318) :
    fullRoot x = true := by
  by_cases cut : x < 316
  ·
    have hh := packedRootCheckslrlllrrrrl (⟨x - 315, by omega⟩ : Fin 1)
    rwa [show 315 + (x - 315) = x by omega] at hh
  ·
    exact packedRootCheckslrlllrrrrr x (by omega) hh

theorem packedRootCheckslrlllrrr (x : ℕ) (hl : 313 ≤ x) (hh : x < 318) :
    fullRoot x = true := by
  by_cases cut : x < 315
  ·
    exact packedRootCheckslrlllrrrl x hl cut
  ·
    exact packedRootCheckslrlllrrrr x (by omega) hh

theorem packedRootCheckslrlllrr (x : ℕ) (hl : 309 ≤ x) (hh : x < 318) :
    fullRoot x = true := by
  by_cases cut : x < 313
  ·
    exact packedRootCheckslrlllrrl x hl cut
  ·
    exact packedRootCheckslrlllrrr x (by omega) hh

theorem packedRootCheckslrlllr (x : ℕ) (hl : 300 ≤ x) (hh : x < 318) :
    fullRoot x = true := by
  by_cases cut : x < 309
  ·
    exact packedRootCheckslrlllrl x hl cut
  ·
    exact packedRootCheckslrlllrr x (by omega) hh

theorem packedRootCheckslrlll (x : ℕ) (hl : 283 ≤ x) (hh : x < 318) :
    fullRoot x = true := by
  by_cases cut : x < 300
  ·
    exact packedRootCheckslrllll x hl cut
  ·
    exact packedRootCheckslrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrlllll : ∀ x : Fin 1, fullRoot (318 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrllllr : ∀ x : Fin 1, fullRoot (319 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrllrllll (x : ℕ) (hl : 318 ≤ x) (hh : x < 320) :
    fullRoot x = true := by
  by_cases cut : x < 319
  ·
    have hh := packedRootCheckslrllrlllll (⟨x - 318, by omega⟩ : Fin 1)
    rwa [show 318 + (x - 318) = x by omega] at hh
  ·
    have hh := packedRootCheckslrllrllllr (⟨x - 319, by omega⟩ : Fin 1)
    rwa [show 319 + (x - 319) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrlllrl : ∀ x : Fin 1, fullRoot (320 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrlllrr : ∀ x : Fin 1, fullRoot (321 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrllrlllr (x : ℕ) (hl : 320 ≤ x) (hh : x < 322) :
    fullRoot x = true := by
  by_cases cut : x < 321
  ·
    have hh := packedRootCheckslrllrlllrl (⟨x - 320, by omega⟩ : Fin 1)
    rwa [show 320 + (x - 320) = x by omega] at hh
  ·
    have hh := packedRootCheckslrllrlllrr (⟨x - 321, by omega⟩ : Fin 1)
    rwa [show 321 + (x - 321) = x by omega] at hh

theorem packedRootCheckslrllrlll (x : ℕ) (hl : 318 ≤ x) (hh : x < 322) :
    fullRoot x = true := by
  by_cases cut : x < 320
  ·
    exact packedRootCheckslrllrllll x hl cut
  ·
    exact packedRootCheckslrllrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrllrll : ∀ x : Fin 1, fullRoot (322 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrllrlr : ∀ x : Fin 1, fullRoot (323 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrllrllrl (x : ℕ) (hl : 322 ≤ x) (hh : x < 324) :
    fullRoot x = true := by
  by_cases cut : x < 323
  ·
    have hh := packedRootCheckslrllrllrll (⟨x - 322, by omega⟩ : Fin 1)
    rwa [show 322 + (x - 322) = x by omega] at hh
  ·
    have hh := packedRootCheckslrllrllrlr (⟨x - 323, by omega⟩ : Fin 1)
    rwa [show 323 + (x - 323) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrllrrl : ∀ x : Fin 1, fullRoot (324 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrllrrr : ∀ x : Fin 1, fullRoot (325 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrllrllrr (x : ℕ) (hl : 324 ≤ x) (hh : x < 326) :
    fullRoot x = true := by
  by_cases cut : x < 325
  ·
    have hh := packedRootCheckslrllrllrrl (⟨x - 324, by omega⟩ : Fin 1)
    rwa [show 324 + (x - 324) = x by omega] at hh
  ·
    have hh := packedRootCheckslrllrllrrr (⟨x - 325, by omega⟩ : Fin 1)
    rwa [show 325 + (x - 325) = x by omega] at hh

theorem packedRootCheckslrllrllr (x : ℕ) (hl : 322 ≤ x) (hh : x < 326) :
    fullRoot x = true := by
  by_cases cut : x < 324
  ·
    exact packedRootCheckslrllrllrl x hl cut
  ·
    exact packedRootCheckslrllrllrr x (by omega) hh

theorem packedRootCheckslrllrll (x : ℕ) (hl : 318 ≤ x) (hh : x < 326) :
    fullRoot x = true := by
  by_cases cut : x < 322
  ·
    exact packedRootCheckslrllrlll x hl cut
  ·
    exact packedRootCheckslrllrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrlrlll : ∀ x : Fin 1, fullRoot (326 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrlrllr : ∀ x : Fin 1, fullRoot (327 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrllrlrll (x : ℕ) (hl : 326 ≤ x) (hh : x < 328) :
    fullRoot x = true := by
  by_cases cut : x < 327
  ·
    have hh := packedRootCheckslrllrlrlll (⟨x - 326, by omega⟩ : Fin 1)
    rwa [show 326 + (x - 326) = x by omega] at hh
  ·
    have hh := packedRootCheckslrllrlrllr (⟨x - 327, by omega⟩ : Fin 1)
    rwa [show 327 + (x - 327) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrlrlrl : ∀ x : Fin 1, fullRoot (328 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrlrlrr : ∀ x : Fin 1, fullRoot (329 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrllrlrlr (x : ℕ) (hl : 328 ≤ x) (hh : x < 330) :
    fullRoot x = true := by
  by_cases cut : x < 329
  ·
    have hh := packedRootCheckslrllrlrlrl (⟨x - 328, by omega⟩ : Fin 1)
    rwa [show 328 + (x - 328) = x by omega] at hh
  ·
    have hh := packedRootCheckslrllrlrlrr (⟨x - 329, by omega⟩ : Fin 1)
    rwa [show 329 + (x - 329) = x by omega] at hh

theorem packedRootCheckslrllrlrl (x : ℕ) (hl : 326 ≤ x) (hh : x < 330) :
    fullRoot x = true := by
  by_cases cut : x < 328
  ·
    exact packedRootCheckslrllrlrll x hl cut
  ·
    exact packedRootCheckslrllrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrlrrll : ∀ x : Fin 1, fullRoot (330 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrlrrlr : ∀ x : Fin 1, fullRoot (331 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrllrlrrl (x : ℕ) (hl : 330 ≤ x) (hh : x < 332) :
    fullRoot x = true := by
  by_cases cut : x < 331
  ·
    have hh := packedRootCheckslrllrlrrll (⟨x - 330, by omega⟩ : Fin 1)
    rwa [show 330 + (x - 330) = x by omega] at hh
  ·
    have hh := packedRootCheckslrllrlrrlr (⟨x - 331, by omega⟩ : Fin 1)
    rwa [show 331 + (x - 331) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrlrrrl : ∀ x : Fin 1, fullRoot (332 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrlrrrrl : ∀ x : Fin 1, fullRoot (333 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrlrrrrr : ∀ x : Fin 1, fullRoot (334 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrllrlrrrr (x : ℕ) (hl : 333 ≤ x) (hh : x < 335) :
    fullRoot x = true := by
  by_cases cut : x < 334
  ·
    have hh := packedRootCheckslrllrlrrrrl (⟨x - 333, by omega⟩ : Fin 1)
    rwa [show 333 + (x - 333) = x by omega] at hh
  ·
    have hh := packedRootCheckslrllrlrrrrr (⟨x - 334, by omega⟩ : Fin 1)
    rwa [show 334 + (x - 334) = x by omega] at hh

theorem packedRootCheckslrllrlrrr (x : ℕ) (hl : 332 ≤ x) (hh : x < 335) :
    fullRoot x = true := by
  by_cases cut : x < 333
  ·
    have hh := packedRootCheckslrllrlrrrl (⟨x - 332, by omega⟩ : Fin 1)
    rwa [show 332 + (x - 332) = x by omega] at hh
  ·
    exact packedRootCheckslrllrlrrrr x (by omega) hh

theorem packedRootCheckslrllrlrr (x : ℕ) (hl : 330 ≤ x) (hh : x < 335) :
    fullRoot x = true := by
  by_cases cut : x < 332
  ·
    exact packedRootCheckslrllrlrrl x hl cut
  ·
    exact packedRootCheckslrllrlrrr x (by omega) hh

theorem packedRootCheckslrllrlr (x : ℕ) (hl : 326 ≤ x) (hh : x < 335) :
    fullRoot x = true := by
  by_cases cut : x < 330
  ·
    exact packedRootCheckslrllrlrl x hl cut
  ·
    exact packedRootCheckslrllrlrr x (by omega) hh

theorem packedRootCheckslrllrl (x : ℕ) (hl : 318 ≤ x) (hh : x < 335) :
    fullRoot x = true := by
  by_cases cut : x < 326
  ·
    exact packedRootCheckslrllrll x hl cut
  ·
    exact packedRootCheckslrllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrrllll : ∀ x : Fin 1, fullRoot (335 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrrlllr : ∀ x : Fin 1, fullRoot (336 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrllrrlll (x : ℕ) (hl : 335 ≤ x) (hh : x < 337) :
    fullRoot x = true := by
  by_cases cut : x < 336
  ·
    have hh := packedRootCheckslrllrrllll (⟨x - 335, by omega⟩ : Fin 1)
    rwa [show 335 + (x - 335) = x by omega] at hh
  ·
    have hh := packedRootCheckslrllrrlllr (⟨x - 336, by omega⟩ : Fin 1)
    rwa [show 336 + (x - 336) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrrllrl : ∀ x : Fin 1, fullRoot (337 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrrllrr : ∀ x : Fin 1, fullRoot (338 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrllrrllr (x : ℕ) (hl : 337 ≤ x) (hh : x < 339) :
    fullRoot x = true := by
  by_cases cut : x < 338
  ·
    have hh := packedRootCheckslrllrrllrl (⟨x - 337, by omega⟩ : Fin 1)
    rwa [show 337 + (x - 337) = x by omega] at hh
  ·
    have hh := packedRootCheckslrllrrllrr (⟨x - 338, by omega⟩ : Fin 1)
    rwa [show 338 + (x - 338) = x by omega] at hh

theorem packedRootCheckslrllrrll (x : ℕ) (hl : 335 ≤ x) (hh : x < 339) :
    fullRoot x = true := by
  by_cases cut : x < 337
  ·
    exact packedRootCheckslrllrrlll x hl cut
  ·
    exact packedRootCheckslrllrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrrlrll : ∀ x : Fin 1, fullRoot (339 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrrlrlr : ∀ x : Fin 1, fullRoot (340 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrllrrlrl (x : ℕ) (hl : 339 ≤ x) (hh : x < 341) :
    fullRoot x = true := by
  by_cases cut : x < 340
  ·
    have hh := packedRootCheckslrllrrlrll (⟨x - 339, by omega⟩ : Fin 1)
    rwa [show 339 + (x - 339) = x by omega] at hh
  ·
    have hh := packedRootCheckslrllrrlrlr (⟨x - 340, by omega⟩ : Fin 1)
    rwa [show 340 + (x - 340) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrrlrrl : ∀ x : Fin 1, fullRoot (341 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrrlrrrl : ∀ x : Fin 1, fullRoot (342 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrrlrrrr : ∀ x : Fin 1, fullRoot (343 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrllrrlrrr (x : ℕ) (hl : 342 ≤ x) (hh : x < 344) :
    fullRoot x = true := by
  by_cases cut : x < 343
  ·
    have hh := packedRootCheckslrllrrlrrrl (⟨x - 342, by omega⟩ : Fin 1)
    rwa [show 342 + (x - 342) = x by omega] at hh
  ·
    have hh := packedRootCheckslrllrrlrrrr (⟨x - 343, by omega⟩ : Fin 1)
    rwa [show 343 + (x - 343) = x by omega] at hh

theorem packedRootCheckslrllrrlrr (x : ℕ) (hl : 341 ≤ x) (hh : x < 344) :
    fullRoot x = true := by
  by_cases cut : x < 342
  ·
    have hh := packedRootCheckslrllrrlrrl (⟨x - 341, by omega⟩ : Fin 1)
    rwa [show 341 + (x - 341) = x by omega] at hh
  ·
    exact packedRootCheckslrllrrlrrr x (by omega) hh

theorem packedRootCheckslrllrrlr (x : ℕ) (hl : 339 ≤ x) (hh : x < 344) :
    fullRoot x = true := by
  by_cases cut : x < 341
  ·
    exact packedRootCheckslrllrrlrl x hl cut
  ·
    exact packedRootCheckslrllrrlrr x (by omega) hh

theorem packedRootCheckslrllrrl (x : ℕ) (hl : 335 ≤ x) (hh : x < 344) :
    fullRoot x = true := by
  by_cases cut : x < 339
  ·
    exact packedRootCheckslrllrrll x hl cut
  ·
    exact packedRootCheckslrllrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrrrlll : ∀ x : Fin 1, fullRoot (344 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrrrllr : ∀ x : Fin 1, fullRoot (345 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrllrrrll (x : ℕ) (hl : 344 ≤ x) (hh : x < 346) :
    fullRoot x = true := by
  by_cases cut : x < 345
  ·
    have hh := packedRootCheckslrllrrrlll (⟨x - 344, by omega⟩ : Fin 1)
    rwa [show 344 + (x - 344) = x by omega] at hh
  ·
    have hh := packedRootCheckslrllrrrllr (⟨x - 345, by omega⟩ : Fin 1)
    rwa [show 345 + (x - 345) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrrrlrl : ∀ x : Fin 1, fullRoot (346 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrrrlrr : ∀ x : Fin 1, fullRoot (347 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrllrrrlr (x : ℕ) (hl : 346 ≤ x) (hh : x < 348) :
    fullRoot x = true := by
  by_cases cut : x < 347
  ·
    have hh := packedRootCheckslrllrrrlrl (⟨x - 346, by omega⟩ : Fin 1)
    rwa [show 346 + (x - 346) = x by omega] at hh
  ·
    have hh := packedRootCheckslrllrrrlrr (⟨x - 347, by omega⟩ : Fin 1)
    rwa [show 347 + (x - 347) = x by omega] at hh

theorem packedRootCheckslrllrrrl (x : ℕ) (hl : 344 ≤ x) (hh : x < 348) :
    fullRoot x = true := by
  by_cases cut : x < 346
  ·
    exact packedRootCheckslrllrrrll x hl cut
  ·
    exact packedRootCheckslrllrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrrrrll : ∀ x : Fin 1, fullRoot (348 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrrrrlr : ∀ x : Fin 1, fullRoot (349 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrllrrrrl (x : ℕ) (hl : 348 ≤ x) (hh : x < 350) :
    fullRoot x = true := by
  by_cases cut : x < 349
  ·
    have hh := packedRootCheckslrllrrrrll (⟨x - 348, by omega⟩ : Fin 1)
    rwa [show 348 + (x - 348) = x by omega] at hh
  ·
    have hh := packedRootCheckslrllrrrrlr (⟨x - 349, by omega⟩ : Fin 1)
    rwa [show 349 + (x - 349) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrrrrrl : ∀ x : Fin 1, fullRoot (350 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrrrrrrl : ∀ x : Fin 1, fullRoot (351 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrllrrrrrrr : ∀ x : Fin 1, fullRoot (352 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrllrrrrrr (x : ℕ) (hl : 351 ≤ x) (hh : x < 353) :
    fullRoot x = true := by
  by_cases cut : x < 352
  ·
    have hh := packedRootCheckslrllrrrrrrl (⟨x - 351, by omega⟩ : Fin 1)
    rwa [show 351 + (x - 351) = x by omega] at hh
  ·
    have hh := packedRootCheckslrllrrrrrrr (⟨x - 352, by omega⟩ : Fin 1)
    rwa [show 352 + (x - 352) = x by omega] at hh

theorem packedRootCheckslrllrrrrr (x : ℕ) (hl : 350 ≤ x) (hh : x < 353) :
    fullRoot x = true := by
  by_cases cut : x < 351
  ·
    have hh := packedRootCheckslrllrrrrrl (⟨x - 350, by omega⟩ : Fin 1)
    rwa [show 350 + (x - 350) = x by omega] at hh
  ·
    exact packedRootCheckslrllrrrrrr x (by omega) hh

theorem packedRootCheckslrllrrrr (x : ℕ) (hl : 348 ≤ x) (hh : x < 353) :
    fullRoot x = true := by
  by_cases cut : x < 350
  ·
    exact packedRootCheckslrllrrrrl x hl cut
  ·
    exact packedRootCheckslrllrrrrr x (by omega) hh

theorem packedRootCheckslrllrrr (x : ℕ) (hl : 344 ≤ x) (hh : x < 353) :
    fullRoot x = true := by
  by_cases cut : x < 348
  ·
    exact packedRootCheckslrllrrrl x hl cut
  ·
    exact packedRootCheckslrllrrrr x (by omega) hh

theorem packedRootCheckslrllrr (x : ℕ) (hl : 335 ≤ x) (hh : x < 353) :
    fullRoot x = true := by
  by_cases cut : x < 344
  ·
    exact packedRootCheckslrllrrl x hl cut
  ·
    exact packedRootCheckslrllrrr x (by omega) hh

theorem packedRootCheckslrllr (x : ℕ) (hl : 318 ≤ x) (hh : x < 353) :
    fullRoot x = true := by
  by_cases cut : x < 335
  ·
    exact packedRootCheckslrllrl x hl cut
  ·
    exact packedRootCheckslrllrr x (by omega) hh

theorem packedRootCheckslrll (x : ℕ) (hl : 283 ≤ x) (hh : x < 353) :
    fullRoot x = true := by
  by_cases cut : x < 318
  ·
    exact packedRootCheckslrlll x hl cut
  ·
    exact packedRootCheckslrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrllllll : ∀ x : Fin 1, fullRoot (353 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrlllllr : ∀ x : Fin 1, fullRoot (354 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrlllll (x : ℕ) (hl : 353 ≤ x) (hh : x < 355) :
    fullRoot x = true := by
  by_cases cut : x < 354
  ·
    have hh := packedRootCheckslrlrllllll (⟨x - 353, by omega⟩ : Fin 1)
    rwa [show 353 + (x - 353) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrlllllr (⟨x - 354, by omega⟩ : Fin 1)
    rwa [show 354 + (x - 354) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrllllrl : ∀ x : Fin 1, fullRoot (355 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrllllrr : ∀ x : Fin 1, fullRoot (356 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrllllr (x : ℕ) (hl : 355 ≤ x) (hh : x < 357) :
    fullRoot x = true := by
  by_cases cut : x < 356
  ·
    have hh := packedRootCheckslrlrllllrl (⟨x - 355, by omega⟩ : Fin 1)
    rwa [show 355 + (x - 355) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrllllrr (⟨x - 356, by omega⟩ : Fin 1)
    rwa [show 356 + (x - 356) = x by omega] at hh

theorem packedRootCheckslrlrllll (x : ℕ) (hl : 353 ≤ x) (hh : x < 357) :
    fullRoot x = true := by
  by_cases cut : x < 355
  ·
    exact packedRootCheckslrlrlllll x hl cut
  ·
    exact packedRootCheckslrlrllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrlllrll : ∀ x : Fin 1, fullRoot (357 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrlllrlr : ∀ x : Fin 1, fullRoot (358 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrlllrl (x : ℕ) (hl : 357 ≤ x) (hh : x < 359) :
    fullRoot x = true := by
  by_cases cut : x < 358
  ·
    have hh := packedRootCheckslrlrlllrll (⟨x - 357, by omega⟩ : Fin 1)
    rwa [show 357 + (x - 357) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrlllrlr (⟨x - 358, by omega⟩ : Fin 1)
    rwa [show 358 + (x - 358) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrlllrrl : ∀ x : Fin 1, fullRoot (359 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrlllrrr : ∀ x : Fin 1, fullRoot (360 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrlllrr (x : ℕ) (hl : 359 ≤ x) (hh : x < 361) :
    fullRoot x = true := by
  by_cases cut : x < 360
  ·
    have hh := packedRootCheckslrlrlllrrl (⟨x - 359, by omega⟩ : Fin 1)
    rwa [show 359 + (x - 359) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrlllrrr (⟨x - 360, by omega⟩ : Fin 1)
    rwa [show 360 + (x - 360) = x by omega] at hh

theorem packedRootCheckslrlrlllr (x : ℕ) (hl : 357 ≤ x) (hh : x < 361) :
    fullRoot x = true := by
  by_cases cut : x < 359
  ·
    exact packedRootCheckslrlrlllrl x hl cut
  ·
    exact packedRootCheckslrlrlllrr x (by omega) hh

theorem packedRootCheckslrlrlll (x : ℕ) (hl : 353 ≤ x) (hh : x < 361) :
    fullRoot x = true := by
  by_cases cut : x < 357
  ·
    exact packedRootCheckslrlrllll x hl cut
  ·
    exact packedRootCheckslrlrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrllrlll : ∀ x : Fin 1, fullRoot (361 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrllrllr : ∀ x : Fin 1, fullRoot (362 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrllrll (x : ℕ) (hl : 361 ≤ x) (hh : x < 363) :
    fullRoot x = true := by
  by_cases cut : x < 362
  ·
    have hh := packedRootCheckslrlrllrlll (⟨x - 361, by omega⟩ : Fin 1)
    rwa [show 361 + (x - 361) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrllrllr (⟨x - 362, by omega⟩ : Fin 1)
    rwa [show 362 + (x - 362) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrllrlrl : ∀ x : Fin 1, fullRoot (363 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrllrlrr : ∀ x : Fin 1, fullRoot (364 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrllrlr (x : ℕ) (hl : 363 ≤ x) (hh : x < 365) :
    fullRoot x = true := by
  by_cases cut : x < 364
  ·
    have hh := packedRootCheckslrlrllrlrl (⟨x - 363, by omega⟩ : Fin 1)
    rwa [show 363 + (x - 363) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrllrlrr (⟨x - 364, by omega⟩ : Fin 1)
    rwa [show 364 + (x - 364) = x by omega] at hh

theorem packedRootCheckslrlrllrl (x : ℕ) (hl : 361 ≤ x) (hh : x < 365) :
    fullRoot x = true := by
  by_cases cut : x < 363
  ·
    exact packedRootCheckslrlrllrll x hl cut
  ·
    exact packedRootCheckslrlrllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrllrrll : ∀ x : Fin 1, fullRoot (365 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrllrrlr : ∀ x : Fin 1, fullRoot (366 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrllrrl (x : ℕ) (hl : 365 ≤ x) (hh : x < 367) :
    fullRoot x = true := by
  by_cases cut : x < 366
  ·
    have hh := packedRootCheckslrlrllrrll (⟨x - 365, by omega⟩ : Fin 1)
    rwa [show 365 + (x - 365) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrllrrlr (⟨x - 366, by omega⟩ : Fin 1)
    rwa [show 366 + (x - 366) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrllrrrl : ∀ x : Fin 1, fullRoot (367 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrllrrrrl : ∀ x : Fin 1, fullRoot (368 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrllrrrrr : ∀ x : Fin 1, fullRoot (369 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrllrrrr (x : ℕ) (hl : 368 ≤ x) (hh : x < 370) :
    fullRoot x = true := by
  by_cases cut : x < 369
  ·
    have hh := packedRootCheckslrlrllrrrrl (⟨x - 368, by omega⟩ : Fin 1)
    rwa [show 368 + (x - 368) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrllrrrrr (⟨x - 369, by omega⟩ : Fin 1)
    rwa [show 369 + (x - 369) = x by omega] at hh

theorem packedRootCheckslrlrllrrr (x : ℕ) (hl : 367 ≤ x) (hh : x < 370) :
    fullRoot x = true := by
  by_cases cut : x < 368
  ·
    have hh := packedRootCheckslrlrllrrrl (⟨x - 367, by omega⟩ : Fin 1)
    rwa [show 367 + (x - 367) = x by omega] at hh
  ·
    exact packedRootCheckslrlrllrrrr x (by omega) hh

theorem packedRootCheckslrlrllrr (x : ℕ) (hl : 365 ≤ x) (hh : x < 370) :
    fullRoot x = true := by
  by_cases cut : x < 367
  ·
    exact packedRootCheckslrlrllrrl x hl cut
  ·
    exact packedRootCheckslrlrllrrr x (by omega) hh

theorem packedRootCheckslrlrllr (x : ℕ) (hl : 361 ≤ x) (hh : x < 370) :
    fullRoot x = true := by
  by_cases cut : x < 365
  ·
    exact packedRootCheckslrlrllrl x hl cut
  ·
    exact packedRootCheckslrlrllrr x (by omega) hh

theorem packedRootCheckslrlrll (x : ℕ) (hl : 353 ≤ x) (hh : x < 370) :
    fullRoot x = true := by
  by_cases cut : x < 361
  ·
    exact packedRootCheckslrlrlll x hl cut
  ·
    exact packedRootCheckslrlrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrlrllll : ∀ x : Fin 1, fullRoot (370 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrlrlllr : ∀ x : Fin 1, fullRoot (371 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrlrlll (x : ℕ) (hl : 370 ≤ x) (hh : x < 372) :
    fullRoot x = true := by
  by_cases cut : x < 371
  ·
    have hh := packedRootCheckslrlrlrllll (⟨x - 370, by omega⟩ : Fin 1)
    rwa [show 370 + (x - 370) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrlrlllr (⟨x - 371, by omega⟩ : Fin 1)
    rwa [show 371 + (x - 371) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrlrllrl : ∀ x : Fin 1, fullRoot (372 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrlrllrr : ∀ x : Fin 1, fullRoot (373 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrlrllr (x : ℕ) (hl : 372 ≤ x) (hh : x < 374) :
    fullRoot x = true := by
  by_cases cut : x < 373
  ·
    have hh := packedRootCheckslrlrlrllrl (⟨x - 372, by omega⟩ : Fin 1)
    rwa [show 372 + (x - 372) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrlrllrr (⟨x - 373, by omega⟩ : Fin 1)
    rwa [show 373 + (x - 373) = x by omega] at hh

theorem packedRootCheckslrlrlrll (x : ℕ) (hl : 370 ≤ x) (hh : x < 374) :
    fullRoot x = true := by
  by_cases cut : x < 372
  ·
    exact packedRootCheckslrlrlrlll x hl cut
  ·
    exact packedRootCheckslrlrlrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrlrlrll : ∀ x : Fin 1, fullRoot (374 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrlrlrlr : ∀ x : Fin 1, fullRoot (375 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrlrlrl (x : ℕ) (hl : 374 ≤ x) (hh : x < 376) :
    fullRoot x = true := by
  by_cases cut : x < 375
  ·
    have hh := packedRootCheckslrlrlrlrll (⟨x - 374, by omega⟩ : Fin 1)
    rwa [show 374 + (x - 374) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrlrlrlr (⟨x - 375, by omega⟩ : Fin 1)
    rwa [show 375 + (x - 375) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrlrlrrl : ∀ x : Fin 1, fullRoot (376 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrlrlrrrl : ∀ x : Fin 1, fullRoot (377 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrlrlrrrr : ∀ x : Fin 1, fullRoot (378 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrlrlrrr (x : ℕ) (hl : 377 ≤ x) (hh : x < 379) :
    fullRoot x = true := by
  by_cases cut : x < 378
  ·
    have hh := packedRootCheckslrlrlrlrrrl (⟨x - 377, by omega⟩ : Fin 1)
    rwa [show 377 + (x - 377) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrlrlrrrr (⟨x - 378, by omega⟩ : Fin 1)
    rwa [show 378 + (x - 378) = x by omega] at hh

theorem packedRootCheckslrlrlrlrr (x : ℕ) (hl : 376 ≤ x) (hh : x < 379) :
    fullRoot x = true := by
  by_cases cut : x < 377
  ·
    have hh := packedRootCheckslrlrlrlrrl (⟨x - 376, by omega⟩ : Fin 1)
    rwa [show 376 + (x - 376) = x by omega] at hh
  ·
    exact packedRootCheckslrlrlrlrrr x (by omega) hh

theorem packedRootCheckslrlrlrlr (x : ℕ) (hl : 374 ≤ x) (hh : x < 379) :
    fullRoot x = true := by
  by_cases cut : x < 376
  ·
    exact packedRootCheckslrlrlrlrl x hl cut
  ·
    exact packedRootCheckslrlrlrlrr x (by omega) hh

theorem packedRootCheckslrlrlrl (x : ℕ) (hl : 370 ≤ x) (hh : x < 379) :
    fullRoot x = true := by
  by_cases cut : x < 374
  ·
    exact packedRootCheckslrlrlrll x hl cut
  ·
    exact packedRootCheckslrlrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrlrrlll : ∀ x : Fin 1, fullRoot (379 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrlrrllr : ∀ x : Fin 1, fullRoot (380 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrlrrll (x : ℕ) (hl : 379 ≤ x) (hh : x < 381) :
    fullRoot x = true := by
  by_cases cut : x < 380
  ·
    have hh := packedRootCheckslrlrlrrlll (⟨x - 379, by omega⟩ : Fin 1)
    rwa [show 379 + (x - 379) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrlrrllr (⟨x - 380, by omega⟩ : Fin 1)
    rwa [show 380 + (x - 380) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrlrrlrl : ∀ x : Fin 1, fullRoot (381 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrlrrlrr : ∀ x : Fin 1, fullRoot (382 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrlrrlr (x : ℕ) (hl : 381 ≤ x) (hh : x < 383) :
    fullRoot x = true := by
  by_cases cut : x < 382
  ·
    have hh := packedRootCheckslrlrlrrlrl (⟨x - 381, by omega⟩ : Fin 1)
    rwa [show 381 + (x - 381) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrlrrlrr (⟨x - 382, by omega⟩ : Fin 1)
    rwa [show 382 + (x - 382) = x by omega] at hh

theorem packedRootCheckslrlrlrrl (x : ℕ) (hl : 379 ≤ x) (hh : x < 383) :
    fullRoot x = true := by
  by_cases cut : x < 381
  ·
    exact packedRootCheckslrlrlrrll x hl cut
  ·
    exact packedRootCheckslrlrlrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrlrrrll : ∀ x : Fin 1, fullRoot (383 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrlrrrlr : ∀ x : Fin 1, fullRoot (384 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrlrrrl (x : ℕ) (hl : 383 ≤ x) (hh : x < 385) :
    fullRoot x = true := by
  by_cases cut : x < 384
  ·
    have hh := packedRootCheckslrlrlrrrll (⟨x - 383, by omega⟩ : Fin 1)
    rwa [show 383 + (x - 383) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrlrrrlr (⟨x - 384, by omega⟩ : Fin 1)
    rwa [show 384 + (x - 384) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrlrrrrl : ∀ x : Fin 1, fullRoot (385 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrlrrrrrl : ∀ x : Fin 1, fullRoot (386 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrlrrrrrr : ∀ x : Fin 1, fullRoot (387 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrlrrrrr (x : ℕ) (hl : 386 ≤ x) (hh : x < 388) :
    fullRoot x = true := by
  by_cases cut : x < 387
  ·
    have hh := packedRootCheckslrlrlrrrrrl (⟨x - 386, by omega⟩ : Fin 1)
    rwa [show 386 + (x - 386) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrlrrrrrr (⟨x - 387, by omega⟩ : Fin 1)
    rwa [show 387 + (x - 387) = x by omega] at hh

theorem packedRootCheckslrlrlrrrr (x : ℕ) (hl : 385 ≤ x) (hh : x < 388) :
    fullRoot x = true := by
  by_cases cut : x < 386
  ·
    have hh := packedRootCheckslrlrlrrrrl (⟨x - 385, by omega⟩ : Fin 1)
    rwa [show 385 + (x - 385) = x by omega] at hh
  ·
    exact packedRootCheckslrlrlrrrrr x (by omega) hh

theorem packedRootCheckslrlrlrrr (x : ℕ) (hl : 383 ≤ x) (hh : x < 388) :
    fullRoot x = true := by
  by_cases cut : x < 385
  ·
    exact packedRootCheckslrlrlrrrl x hl cut
  ·
    exact packedRootCheckslrlrlrrrr x (by omega) hh

theorem packedRootCheckslrlrlrr (x : ℕ) (hl : 379 ≤ x) (hh : x < 388) :
    fullRoot x = true := by
  by_cases cut : x < 383
  ·
    exact packedRootCheckslrlrlrrl x hl cut
  ·
    exact packedRootCheckslrlrlrrr x (by omega) hh

theorem packedRootCheckslrlrlr (x : ℕ) (hl : 370 ≤ x) (hh : x < 388) :
    fullRoot x = true := by
  by_cases cut : x < 379
  ·
    exact packedRootCheckslrlrlrl x hl cut
  ·
    exact packedRootCheckslrlrlrr x (by omega) hh

theorem packedRootCheckslrlrl (x : ℕ) (hl : 353 ≤ x) (hh : x < 388) :
    fullRoot x = true := by
  by_cases cut : x < 370
  ·
    exact packedRootCheckslrlrll x hl cut
  ·
    exact packedRootCheckslrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrlllll : ∀ x : Fin 1, fullRoot (388 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrllllr : ∀ x : Fin 1, fullRoot (389 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrrllll (x : ℕ) (hl : 388 ≤ x) (hh : x < 390) :
    fullRoot x = true := by
  by_cases cut : x < 389
  ·
    have hh := packedRootCheckslrlrrlllll (⟨x - 388, by omega⟩ : Fin 1)
    rwa [show 388 + (x - 388) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrrllllr (⟨x - 389, by omega⟩ : Fin 1)
    rwa [show 389 + (x - 389) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrlllrl : ∀ x : Fin 1, fullRoot (390 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrlllrr : ∀ x : Fin 1, fullRoot (391 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrrlllr (x : ℕ) (hl : 390 ≤ x) (hh : x < 392) :
    fullRoot x = true := by
  by_cases cut : x < 391
  ·
    have hh := packedRootCheckslrlrrlllrl (⟨x - 390, by omega⟩ : Fin 1)
    rwa [show 390 + (x - 390) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrrlllrr (⟨x - 391, by omega⟩ : Fin 1)
    rwa [show 391 + (x - 391) = x by omega] at hh

theorem packedRootCheckslrlrrlll (x : ℕ) (hl : 388 ≤ x) (hh : x < 392) :
    fullRoot x = true := by
  by_cases cut : x < 390
  ·
    exact packedRootCheckslrlrrllll x hl cut
  ·
    exact packedRootCheckslrlrrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrllrll : ∀ x : Fin 1, fullRoot (392 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrllrlr : ∀ x : Fin 1, fullRoot (393 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrrllrl (x : ℕ) (hl : 392 ≤ x) (hh : x < 394) :
    fullRoot x = true := by
  by_cases cut : x < 393
  ·
    have hh := packedRootCheckslrlrrllrll (⟨x - 392, by omega⟩ : Fin 1)
    rwa [show 392 + (x - 392) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrrllrlr (⟨x - 393, by omega⟩ : Fin 1)
    rwa [show 393 + (x - 393) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrllrrl : ∀ x : Fin 1, fullRoot (394 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrllrrrl : ∀ x : Fin 1, fullRoot (395 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrllrrrr : ∀ x : Fin 1, fullRoot (396 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrrllrrr (x : ℕ) (hl : 395 ≤ x) (hh : x < 397) :
    fullRoot x = true := by
  by_cases cut : x < 396
  ·
    have hh := packedRootCheckslrlrrllrrrl (⟨x - 395, by omega⟩ : Fin 1)
    rwa [show 395 + (x - 395) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrrllrrrr (⟨x - 396, by omega⟩ : Fin 1)
    rwa [show 396 + (x - 396) = x by omega] at hh

theorem packedRootCheckslrlrrllrr (x : ℕ) (hl : 394 ≤ x) (hh : x < 397) :
    fullRoot x = true := by
  by_cases cut : x < 395
  ·
    have hh := packedRootCheckslrlrrllrrl (⟨x - 394, by omega⟩ : Fin 1)
    rwa [show 394 + (x - 394) = x by omega] at hh
  ·
    exact packedRootCheckslrlrrllrrr x (by omega) hh

theorem packedRootCheckslrlrrllr (x : ℕ) (hl : 392 ≤ x) (hh : x < 397) :
    fullRoot x = true := by
  by_cases cut : x < 394
  ·
    exact packedRootCheckslrlrrllrl x hl cut
  ·
    exact packedRootCheckslrlrrllrr x (by omega) hh

theorem packedRootCheckslrlrrll (x : ℕ) (hl : 388 ≤ x) (hh : x < 397) :
    fullRoot x = true := by
  by_cases cut : x < 392
  ·
    exact packedRootCheckslrlrrlll x hl cut
  ·
    exact packedRootCheckslrlrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrlrlll : ∀ x : Fin 1, fullRoot (397 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrlrllr : ∀ x : Fin 1, fullRoot (398 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrrlrll (x : ℕ) (hl : 397 ≤ x) (hh : x < 399) :
    fullRoot x = true := by
  by_cases cut : x < 398
  ·
    have hh := packedRootCheckslrlrrlrlll (⟨x - 397, by omega⟩ : Fin 1)
    rwa [show 397 + (x - 397) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrrlrllr (⟨x - 398, by omega⟩ : Fin 1)
    rwa [show 398 + (x - 398) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrlrlrl : ∀ x : Fin 1, fullRoot (399 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrlrlrr : ∀ x : Fin 1, fullRoot (400 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrrlrlr (x : ℕ) (hl : 399 ≤ x) (hh : x < 401) :
    fullRoot x = true := by
  by_cases cut : x < 400
  ·
    have hh := packedRootCheckslrlrrlrlrl (⟨x - 399, by omega⟩ : Fin 1)
    rwa [show 399 + (x - 399) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrrlrlrr (⟨x - 400, by omega⟩ : Fin 1)
    rwa [show 400 + (x - 400) = x by omega] at hh

theorem packedRootCheckslrlrrlrl (x : ℕ) (hl : 397 ≤ x) (hh : x < 401) :
    fullRoot x = true := by
  by_cases cut : x < 399
  ·
    exact packedRootCheckslrlrrlrll x hl cut
  ·
    exact packedRootCheckslrlrrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrlrrll : ∀ x : Fin 1, fullRoot (401 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrlrrlr : ∀ x : Fin 1, fullRoot (402 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrrlrrl (x : ℕ) (hl : 401 ≤ x) (hh : x < 403) :
    fullRoot x = true := by
  by_cases cut : x < 402
  ·
    have hh := packedRootCheckslrlrrlrrll (⟨x - 401, by omega⟩ : Fin 1)
    rwa [show 401 + (x - 401) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrrlrrlr (⟨x - 402, by omega⟩ : Fin 1)
    rwa [show 402 + (x - 402) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrlrrrl : ∀ x : Fin 1, fullRoot (403 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrlrrrrl : ∀ x : Fin 1, fullRoot (404 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrlrrrrr : ∀ x : Fin 1, fullRoot (405 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrrlrrrr (x : ℕ) (hl : 404 ≤ x) (hh : x < 406) :
    fullRoot x = true := by
  by_cases cut : x < 405
  ·
    have hh := packedRootCheckslrlrrlrrrrl (⟨x - 404, by omega⟩ : Fin 1)
    rwa [show 404 + (x - 404) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrrlrrrrr (⟨x - 405, by omega⟩ : Fin 1)
    rwa [show 405 + (x - 405) = x by omega] at hh

theorem packedRootCheckslrlrrlrrr (x : ℕ) (hl : 403 ≤ x) (hh : x < 406) :
    fullRoot x = true := by
  by_cases cut : x < 404
  ·
    have hh := packedRootCheckslrlrrlrrrl (⟨x - 403, by omega⟩ : Fin 1)
    rwa [show 403 + (x - 403) = x by omega] at hh
  ·
    exact packedRootCheckslrlrrlrrrr x (by omega) hh

theorem packedRootCheckslrlrrlrr (x : ℕ) (hl : 401 ≤ x) (hh : x < 406) :
    fullRoot x = true := by
  by_cases cut : x < 403
  ·
    exact packedRootCheckslrlrrlrrl x hl cut
  ·
    exact packedRootCheckslrlrrlrrr x (by omega) hh

theorem packedRootCheckslrlrrlr (x : ℕ) (hl : 397 ≤ x) (hh : x < 406) :
    fullRoot x = true := by
  by_cases cut : x < 401
  ·
    exact packedRootCheckslrlrrlrl x hl cut
  ·
    exact packedRootCheckslrlrrlrr x (by omega) hh

theorem packedRootCheckslrlrrl (x : ℕ) (hl : 388 ≤ x) (hh : x < 406) :
    fullRoot x = true := by
  by_cases cut : x < 397
  ·
    exact packedRootCheckslrlrrll x hl cut
  ·
    exact packedRootCheckslrlrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrrllll : ∀ x : Fin 1, fullRoot (406 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrrlllr : ∀ x : Fin 1, fullRoot (407 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrrrlll (x : ℕ) (hl : 406 ≤ x) (hh : x < 408) :
    fullRoot x = true := by
  by_cases cut : x < 407
  ·
    have hh := packedRootCheckslrlrrrllll (⟨x - 406, by omega⟩ : Fin 1)
    rwa [show 406 + (x - 406) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrrrlllr (⟨x - 407, by omega⟩ : Fin 1)
    rwa [show 407 + (x - 407) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrrllrl : ∀ x : Fin 1, fullRoot (408 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrrllrr : ∀ x : Fin 1, fullRoot (409 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrrrllr (x : ℕ) (hl : 408 ≤ x) (hh : x < 410) :
    fullRoot x = true := by
  by_cases cut : x < 409
  ·
    have hh := packedRootCheckslrlrrrllrl (⟨x - 408, by omega⟩ : Fin 1)
    rwa [show 408 + (x - 408) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrrrllrr (⟨x - 409, by omega⟩ : Fin 1)
    rwa [show 409 + (x - 409) = x by omega] at hh

theorem packedRootCheckslrlrrrll (x : ℕ) (hl : 406 ≤ x) (hh : x < 410) :
    fullRoot x = true := by
  by_cases cut : x < 408
  ·
    exact packedRootCheckslrlrrrlll x hl cut
  ·
    exact packedRootCheckslrlrrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrrlrll : ∀ x : Fin 1, fullRoot (410 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrrlrlr : ∀ x : Fin 1, fullRoot (411 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrrrlrl (x : ℕ) (hl : 410 ≤ x) (hh : x < 412) :
    fullRoot x = true := by
  by_cases cut : x < 411
  ·
    have hh := packedRootCheckslrlrrrlrll (⟨x - 410, by omega⟩ : Fin 1)
    rwa [show 410 + (x - 410) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrrrlrlr (⟨x - 411, by omega⟩ : Fin 1)
    rwa [show 411 + (x - 411) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrrlrrl : ∀ x : Fin 1, fullRoot (412 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrrlrrrl : ∀ x : Fin 1, fullRoot (413 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrrlrrrr : ∀ x : Fin 1, fullRoot (414 + x.val) = true := by
  decide +kernel

end JR13
