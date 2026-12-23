import Conjectures.TriangleLogSaving.Jr13.G279Jr13GeometryAndDisjointDataPart01

namespace JR13
open Finset

theorem geometryCheckslrlrllr (x : ℕ) (hl : 360 ≤ x) (hh : x < 369) :
    checkGeometry x = true := by
  by_cases cut : x < 364
  ·
    have hh := geometryCheckslrlrllrl (⟨x - 360, by omega⟩ : Fin 4)
    rwa [show 360 + (x - 360) = x by omega] at hh
  ·
    have hh := geometryCheckslrlrllrr (⟨x - 364, by omega⟩ : Fin 5)
    rwa [show 364 + (x - 364) = x by omega] at hh

theorem geometryCheckslrlrll (x : ℕ) (hl : 352 ≤ x) (hh : x < 369) :
    checkGeometry x = true := by
  by_cases cut : x < 360
  ·
    have hh := geometryCheckslrlrlll (⟨x - 352, by omega⟩ : Fin 8)
    rwa [show 352 + (x - 352) = x by omega] at hh
  ·
    exact geometryCheckslrlrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrlrlrll : ∀ x : Fin 4, checkGeometry (369 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrlrlrlr : ∀ x : Fin 5, checkGeometry (373 + x.val) = true := by
  decide +kernel

theorem geometryCheckslrlrlrl (x : ℕ) (hl : 369 ≤ x) (hh : x < 378) :
    checkGeometry x = true := by
  by_cases cut : x < 373
  ·
    have hh := geometryCheckslrlrlrll (⟨x - 369, by omega⟩ : Fin 4)
    rwa [show 369 + (x - 369) = x by omega] at hh
  ·
    have hh := geometryCheckslrlrlrlr (⟨x - 373, by omega⟩ : Fin 5)
    rwa [show 373 + (x - 373) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrlrlrrl : ∀ x : Fin 4, checkGeometry (378 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrlrlrrr : ∀ x : Fin 5, checkGeometry (382 + x.val) = true := by
  decide +kernel

theorem geometryCheckslrlrlrr (x : ℕ) (hl : 378 ≤ x) (hh : x < 387) :
    checkGeometry x = true := by
  by_cases cut : x < 382
  ·
    have hh := geometryCheckslrlrlrrl (⟨x - 378, by omega⟩ : Fin 4)
    rwa [show 378 + (x - 378) = x by omega] at hh
  ·
    have hh := geometryCheckslrlrlrrr (⟨x - 382, by omega⟩ : Fin 5)
    rwa [show 382 + (x - 382) = x by omega] at hh

theorem geometryCheckslrlrlr (x : ℕ) (hl : 369 ≤ x) (hh : x < 387) :
    checkGeometry x = true := by
  by_cases cut : x < 378
  ·
    exact geometryCheckslrlrlrl x hl cut
  ·
    exact geometryCheckslrlrlrr x (by omega) hh

theorem geometryCheckslrlrl (x : ℕ) (hl : 352 ≤ x) (hh : x < 387) :
    checkGeometry x = true := by
  by_cases cut : x < 369
  ·
    exact geometryCheckslrlrll x hl cut
  ·
    exact geometryCheckslrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrlrrlll : ∀ x : Fin 4, checkGeometry (387 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrlrrllr : ∀ x : Fin 5, checkGeometry (391 + x.val) = true := by
  decide +kernel

theorem geometryCheckslrlrrll (x : ℕ) (hl : 387 ≤ x) (hh : x < 396) :
    checkGeometry x = true := by
  by_cases cut : x < 391
  ·
    have hh := geometryCheckslrlrrlll (⟨x - 387, by omega⟩ : Fin 4)
    rwa [show 387 + (x - 387) = x by omega] at hh
  ·
    have hh := geometryCheckslrlrrllr (⟨x - 391, by omega⟩ : Fin 5)
    rwa [show 391 + (x - 391) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrlrrlrl : ∀ x : Fin 4, checkGeometry (396 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrlrrlrr : ∀ x : Fin 5, checkGeometry (400 + x.val) = true := by
  decide +kernel

theorem geometryCheckslrlrrlr (x : ℕ) (hl : 396 ≤ x) (hh : x < 405) :
    checkGeometry x = true := by
  by_cases cut : x < 400
  ·
    have hh := geometryCheckslrlrrlrl (⟨x - 396, by omega⟩ : Fin 4)
    rwa [show 396 + (x - 396) = x by omega] at hh
  ·
    have hh := geometryCheckslrlrrlrr (⟨x - 400, by omega⟩ : Fin 5)
    rwa [show 400 + (x - 400) = x by omega] at hh

theorem geometryCheckslrlrrl (x : ℕ) (hl : 387 ≤ x) (hh : x < 405) :
    checkGeometry x = true := by
  by_cases cut : x < 396
  ·
    exact geometryCheckslrlrrll x hl cut
  ·
    exact geometryCheckslrlrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrlrrrll : ∀ x : Fin 4, checkGeometry (405 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrlrrrlr : ∀ x : Fin 5, checkGeometry (409 + x.val) = true := by
  decide +kernel

theorem geometryCheckslrlrrrl (x : ℕ) (hl : 405 ≤ x) (hh : x < 414) :
    checkGeometry x = true := by
  by_cases cut : x < 409
  ·
    have hh := geometryCheckslrlrrrll (⟨x - 405, by omega⟩ : Fin 4)
    rwa [show 405 + (x - 405) = x by omega] at hh
  ·
    have hh := geometryCheckslrlrrrlr (⟨x - 409, by omega⟩ : Fin 5)
    rwa [show 409 + (x - 409) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrlrrrrl : ∀ x : Fin 4, checkGeometry (414 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrlrrrrr : ∀ x : Fin 5, checkGeometry (418 + x.val) = true := by
  decide +kernel

theorem geometryCheckslrlrrrr (x : ℕ) (hl : 414 ≤ x) (hh : x < 423) :
    checkGeometry x = true := by
  by_cases cut : x < 418
  ·
    have hh := geometryCheckslrlrrrrl (⟨x - 414, by omega⟩ : Fin 4)
    rwa [show 414 + (x - 414) = x by omega] at hh
  ·
    have hh := geometryCheckslrlrrrrr (⟨x - 418, by omega⟩ : Fin 5)
    rwa [show 418 + (x - 418) = x by omega] at hh

theorem geometryCheckslrlrrr (x : ℕ) (hl : 405 ≤ x) (hh : x < 423) :
    checkGeometry x = true := by
  by_cases cut : x < 414
  ·
    exact geometryCheckslrlrrrl x hl cut
  ·
    exact geometryCheckslrlrrrr x (by omega) hh

theorem geometryCheckslrlrr (x : ℕ) (hl : 387 ≤ x) (hh : x < 423) :
    checkGeometry x = true := by
  by_cases cut : x < 405
  ·
    exact geometryCheckslrlrrl x hl cut
  ·
    exact geometryCheckslrlrrr x (by omega) hh

theorem geometryCheckslrlr (x : ℕ) (hl : 352 ≤ x) (hh : x < 423) :
    checkGeometry x = true := by
  by_cases cut : x < 387
  ·
    exact geometryCheckslrlrl x hl cut
  ·
    exact geometryCheckslrlrr x (by omega) hh

theorem geometryCheckslrl (x : ℕ) (hl : 282 ≤ x) (hh : x < 423) :
    checkGeometry x = true := by
  by_cases cut : x < 352
  ·
    exact geometryCheckslrll x hl cut
  ·
    exact geometryCheckslrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrllll : ∀ x : Fin 8, checkGeometry (423 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrlllrl : ∀ x : Fin 4, checkGeometry (431 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrlllrr : ∀ x : Fin 5, checkGeometry (435 + x.val) = true := by
  decide +kernel

theorem geometryCheckslrrlllr (x : ℕ) (hl : 431 ≤ x) (hh : x < 440) :
    checkGeometry x = true := by
  by_cases cut : x < 435
  ·
    have hh := geometryCheckslrrlllrl (⟨x - 431, by omega⟩ : Fin 4)
    rwa [show 431 + (x - 431) = x by omega] at hh
  ·
    have hh := geometryCheckslrrlllrr (⟨x - 435, by omega⟩ : Fin 5)
    rwa [show 435 + (x - 435) = x by omega] at hh

theorem geometryCheckslrrlll (x : ℕ) (hl : 423 ≤ x) (hh : x < 440) :
    checkGeometry x = true := by
  by_cases cut : x < 431
  ·
    have hh := geometryCheckslrrllll (⟨x - 423, by omega⟩ : Fin 8)
    rwa [show 423 + (x - 423) = x by omega] at hh
  ·
    exact geometryCheckslrrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrllrll : ∀ x : Fin 4, checkGeometry (440 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrllrlr : ∀ x : Fin 5, checkGeometry (444 + x.val) = true := by
  decide +kernel

theorem geometryCheckslrrllrl (x : ℕ) (hl : 440 ≤ x) (hh : x < 449) :
    checkGeometry x = true := by
  by_cases cut : x < 444
  ·
    have hh := geometryCheckslrrllrll (⟨x - 440, by omega⟩ : Fin 4)
    rwa [show 440 + (x - 440) = x by omega] at hh
  ·
    have hh := geometryCheckslrrllrlr (⟨x - 444, by omega⟩ : Fin 5)
    rwa [show 444 + (x - 444) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrllrrl : ∀ x : Fin 4, checkGeometry (449 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrllrrr : ∀ x : Fin 5, checkGeometry (453 + x.val) = true := by
  decide +kernel

theorem geometryCheckslrrllrr (x : ℕ) (hl : 449 ≤ x) (hh : x < 458) :
    checkGeometry x = true := by
  by_cases cut : x < 453
  ·
    have hh := geometryCheckslrrllrrl (⟨x - 449, by omega⟩ : Fin 4)
    rwa [show 449 + (x - 449) = x by omega] at hh
  ·
    have hh := geometryCheckslrrllrrr (⟨x - 453, by omega⟩ : Fin 5)
    rwa [show 453 + (x - 453) = x by omega] at hh

theorem geometryCheckslrrllr (x : ℕ) (hl : 440 ≤ x) (hh : x < 458) :
    checkGeometry x = true := by
  by_cases cut : x < 449
  ·
    exact geometryCheckslrrllrl x hl cut
  ·
    exact geometryCheckslrrllrr x (by omega) hh

theorem geometryCheckslrrll (x : ℕ) (hl : 423 ≤ x) (hh : x < 458) :
    checkGeometry x = true := by
  by_cases cut : x < 440
  ·
    exact geometryCheckslrrlll x hl cut
  ·
    exact geometryCheckslrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrlrll : ∀ x : Fin 8, checkGeometry (458 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrlrlrl : ∀ x : Fin 4, checkGeometry (466 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrlrlrr : ∀ x : Fin 5, checkGeometry (470 + x.val) = true := by
  decide +kernel

theorem geometryCheckslrrlrlr (x : ℕ) (hl : 466 ≤ x) (hh : x < 475) :
    checkGeometry x = true := by
  by_cases cut : x < 470
  ·
    have hh := geometryCheckslrrlrlrl (⟨x - 466, by omega⟩ : Fin 4)
    rwa [show 466 + (x - 466) = x by omega] at hh
  ·
    have hh := geometryCheckslrrlrlrr (⟨x - 470, by omega⟩ : Fin 5)
    rwa [show 470 + (x - 470) = x by omega] at hh

theorem geometryCheckslrrlrl (x : ℕ) (hl : 458 ≤ x) (hh : x < 475) :
    checkGeometry x = true := by
  by_cases cut : x < 466
  ·
    have hh := geometryCheckslrrlrll (⟨x - 458, by omega⟩ : Fin 8)
    rwa [show 458 + (x - 458) = x by omega] at hh
  ·
    exact geometryCheckslrrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrlrrll : ∀ x : Fin 4, checkGeometry (475 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrlrrlr : ∀ x : Fin 5, checkGeometry (479 + x.val) = true := by
  decide +kernel

theorem geometryCheckslrrlrrl (x : ℕ) (hl : 475 ≤ x) (hh : x < 484) :
    checkGeometry x = true := by
  by_cases cut : x < 479
  ·
    have hh := geometryCheckslrrlrrll (⟨x - 475, by omega⟩ : Fin 4)
    rwa [show 475 + (x - 475) = x by omega] at hh
  ·
    have hh := geometryCheckslrrlrrlr (⟨x - 479, by omega⟩ : Fin 5)
    rwa [show 479 + (x - 479) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrlrrrl : ∀ x : Fin 4, checkGeometry (484 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrlrrrr : ∀ x : Fin 5, checkGeometry (488 + x.val) = true := by
  decide +kernel

theorem geometryCheckslrrlrrr (x : ℕ) (hl : 484 ≤ x) (hh : x < 493) :
    checkGeometry x = true := by
  by_cases cut : x < 488
  ·
    have hh := geometryCheckslrrlrrrl (⟨x - 484, by omega⟩ : Fin 4)
    rwa [show 484 + (x - 484) = x by omega] at hh
  ·
    have hh := geometryCheckslrrlrrrr (⟨x - 488, by omega⟩ : Fin 5)
    rwa [show 488 + (x - 488) = x by omega] at hh

theorem geometryCheckslrrlrr (x : ℕ) (hl : 475 ≤ x) (hh : x < 493) :
    checkGeometry x = true := by
  by_cases cut : x < 484
  ·
    exact geometryCheckslrrlrrl x hl cut
  ·
    exact geometryCheckslrrlrrr x (by omega) hh

theorem geometryCheckslrrlr (x : ℕ) (hl : 458 ≤ x) (hh : x < 493) :
    checkGeometry x = true := by
  by_cases cut : x < 475
  ·
    exact geometryCheckslrrlrl x hl cut
  ·
    exact geometryCheckslrrlrr x (by omega) hh

theorem geometryCheckslrrl (x : ℕ) (hl : 423 ≤ x) (hh : x < 493) :
    checkGeometry x = true := by
  by_cases cut : x < 458
  ·
    exact geometryCheckslrrll x hl cut
  ·
    exact geometryCheckslrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrrlll : ∀ x : Fin 8, checkGeometry (493 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrrllrl : ∀ x : Fin 4, checkGeometry (501 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrrllrr : ∀ x : Fin 5, checkGeometry (505 + x.val) = true := by
  decide +kernel

theorem geometryCheckslrrrllr (x : ℕ) (hl : 501 ≤ x) (hh : x < 510) :
    checkGeometry x = true := by
  by_cases cut : x < 505
  ·
    have hh := geometryCheckslrrrllrl (⟨x - 501, by omega⟩ : Fin 4)
    rwa [show 501 + (x - 501) = x by omega] at hh
  ·
    have hh := geometryCheckslrrrllrr (⟨x - 505, by omega⟩ : Fin 5)
    rwa [show 505 + (x - 505) = x by omega] at hh

theorem geometryCheckslrrrll (x : ℕ) (hl : 493 ≤ x) (hh : x < 510) :
    checkGeometry x = true := by
  by_cases cut : x < 501
  ·
    have hh := geometryCheckslrrrlll (⟨x - 493, by omega⟩ : Fin 8)
    rwa [show 493 + (x - 493) = x by omega] at hh
  ·
    exact geometryCheckslrrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrrlrll : ∀ x : Fin 4, checkGeometry (510 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrrlrlr : ∀ x : Fin 5, checkGeometry (514 + x.val) = true := by
  decide +kernel

theorem geometryCheckslrrrlrl (x : ℕ) (hl : 510 ≤ x) (hh : x < 519) :
    checkGeometry x = true := by
  by_cases cut : x < 514
  ·
    have hh := geometryCheckslrrrlrll (⟨x - 510, by omega⟩ : Fin 4)
    rwa [show 510 + (x - 510) = x by omega] at hh
  ·
    have hh := geometryCheckslrrrlrlr (⟨x - 514, by omega⟩ : Fin 5)
    rwa [show 514 + (x - 514) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrrlrrl : ∀ x : Fin 4, checkGeometry (519 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrrlrrr : ∀ x : Fin 5, checkGeometry (523 + x.val) = true := by
  decide +kernel

theorem geometryCheckslrrrlrr (x : ℕ) (hl : 519 ≤ x) (hh : x < 528) :
    checkGeometry x = true := by
  by_cases cut : x < 523
  ·
    have hh := geometryCheckslrrrlrrl (⟨x - 519, by omega⟩ : Fin 4)
    rwa [show 519 + (x - 519) = x by omega] at hh
  ·
    have hh := geometryCheckslrrrlrrr (⟨x - 523, by omega⟩ : Fin 5)
    rwa [show 523 + (x - 523) = x by omega] at hh

theorem geometryCheckslrrrlr (x : ℕ) (hl : 510 ≤ x) (hh : x < 528) :
    checkGeometry x = true := by
  by_cases cut : x < 519
  ·
    exact geometryCheckslrrrlrl x hl cut
  ·
    exact geometryCheckslrrrlrr x (by omega) hh

theorem geometryCheckslrrrl (x : ℕ) (hl : 493 ≤ x) (hh : x < 528) :
    checkGeometry x = true := by
  by_cases cut : x < 510
  ·
    exact geometryCheckslrrrll x hl cut
  ·
    exact geometryCheckslrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrrrlll : ∀ x : Fin 4, checkGeometry (528 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrrrllr : ∀ x : Fin 5, checkGeometry (532 + x.val) = true := by
  decide +kernel

theorem geometryCheckslrrrrll (x : ℕ) (hl : 528 ≤ x) (hh : x < 537) :
    checkGeometry x = true := by
  by_cases cut : x < 532
  ·
    have hh := geometryCheckslrrrrlll (⟨x - 528, by omega⟩ : Fin 4)
    rwa [show 528 + (x - 528) = x by omega] at hh
  ·
    have hh := geometryCheckslrrrrllr (⟨x - 532, by omega⟩ : Fin 5)
    rwa [show 532 + (x - 532) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrrrlrl : ∀ x : Fin 4, checkGeometry (537 + x.val) = true := by
  decide +kernel

end JR13
