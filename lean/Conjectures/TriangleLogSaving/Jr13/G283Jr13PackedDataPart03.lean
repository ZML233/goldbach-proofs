import Conjectures.TriangleLogSaving.Jr13.G283Jr13PackedDataPart02

namespace JR13
open Finset

theorem packedRootCheckslrlrrrlrrr (x : ℕ) (hl : 413 ≤ x) (hh : x < 415) :
    fullRoot x = true := by
  by_cases cut : x < 414
  ·
    have hh := packedRootCheckslrlrrrlrrrl (⟨x - 413, by omega⟩ : Fin 1)
    rwa [show 413 + (x - 413) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrrrlrrrr (⟨x - 414, by omega⟩ : Fin 1)
    rwa [show 414 + (x - 414) = x by omega] at hh

theorem packedRootCheckslrlrrrlrr (x : ℕ) (hl : 412 ≤ x) (hh : x < 415) :
    fullRoot x = true := by
  by_cases cut : x < 413
  ·
    have hh := packedRootCheckslrlrrrlrrl (⟨x - 412, by omega⟩ : Fin 1)
    rwa [show 412 + (x - 412) = x by omega] at hh
  ·
    exact packedRootCheckslrlrrrlrrr x (by omega) hh

theorem packedRootCheckslrlrrrlr (x : ℕ) (hl : 410 ≤ x) (hh : x < 415) :
    fullRoot x = true := by
  by_cases cut : x < 412
  ·
    exact packedRootCheckslrlrrrlrl x hl cut
  ·
    exact packedRootCheckslrlrrrlrr x (by omega) hh

theorem packedRootCheckslrlrrrl (x : ℕ) (hl : 406 ≤ x) (hh : x < 415) :
    fullRoot x = true := by
  by_cases cut : x < 410
  ·
    exact packedRootCheckslrlrrrll x hl cut
  ·
    exact packedRootCheckslrlrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrrrlll : ∀ x : Fin 1, fullRoot (415 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrrrllr : ∀ x : Fin 1, fullRoot (416 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrrrrll (x : ℕ) (hl : 415 ≤ x) (hh : x < 417) :
    fullRoot x = true := by
  by_cases cut : x < 416
  ·
    have hh := packedRootCheckslrlrrrrlll (⟨x - 415, by omega⟩ : Fin 1)
    rwa [show 415 + (x - 415) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrrrrllr (⟨x - 416, by omega⟩ : Fin 1)
    rwa [show 416 + (x - 416) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrrrlrl : ∀ x : Fin 1, fullRoot (417 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrrrlrr : ∀ x : Fin 1, fullRoot (418 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrrrrlr (x : ℕ) (hl : 417 ≤ x) (hh : x < 419) :
    fullRoot x = true := by
  by_cases cut : x < 418
  ·
    have hh := packedRootCheckslrlrrrrlrl (⟨x - 417, by omega⟩ : Fin 1)
    rwa [show 417 + (x - 417) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrrrrlrr (⟨x - 418, by omega⟩ : Fin 1)
    rwa [show 418 + (x - 418) = x by omega] at hh

theorem packedRootCheckslrlrrrrl (x : ℕ) (hl : 415 ≤ x) (hh : x < 419) :
    fullRoot x = true := by
  by_cases cut : x < 417
  ·
    exact packedRootCheckslrlrrrrll x hl cut
  ·
    exact packedRootCheckslrlrrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrrrrll : ∀ x : Fin 1, fullRoot (419 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrrrrlr : ∀ x : Fin 1, fullRoot (420 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrrrrrl (x : ℕ) (hl : 419 ≤ x) (hh : x < 421) :
    fullRoot x = true := by
  by_cases cut : x < 420
  ·
    have hh := packedRootCheckslrlrrrrrll (⟨x - 419, by omega⟩ : Fin 1)
    rwa [show 419 + (x - 419) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrrrrrlr (⟨x - 420, by omega⟩ : Fin 1)
    rwa [show 420 + (x - 420) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrrrrrl : ∀ x : Fin 1, fullRoot (421 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrrrrrrl : ∀ x : Fin 1, fullRoot (422 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrlrrrrrrrr : ∀ x : Fin 1, fullRoot (423 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrlrrrrrrr (x : ℕ) (hl : 422 ≤ x) (hh : x < 424) :
    fullRoot x = true := by
  by_cases cut : x < 423
  ·
    have hh := packedRootCheckslrlrrrrrrrl (⟨x - 422, by omega⟩ : Fin 1)
    rwa [show 422 + (x - 422) = x by omega] at hh
  ·
    have hh := packedRootCheckslrlrrrrrrrr (⟨x - 423, by omega⟩ : Fin 1)
    rwa [show 423 + (x - 423) = x by omega] at hh

theorem packedRootCheckslrlrrrrrr (x : ℕ) (hl : 421 ≤ x) (hh : x < 424) :
    fullRoot x = true := by
  by_cases cut : x < 422
  ·
    have hh := packedRootCheckslrlrrrrrrl (⟨x - 421, by omega⟩ : Fin 1)
    rwa [show 421 + (x - 421) = x by omega] at hh
  ·
    exact packedRootCheckslrlrrrrrrr x (by omega) hh

theorem packedRootCheckslrlrrrrr (x : ℕ) (hl : 419 ≤ x) (hh : x < 424) :
    fullRoot x = true := by
  by_cases cut : x < 421
  ·
    exact packedRootCheckslrlrrrrrl x hl cut
  ·
    exact packedRootCheckslrlrrrrrr x (by omega) hh

theorem packedRootCheckslrlrrrr (x : ℕ) (hl : 415 ≤ x) (hh : x < 424) :
    fullRoot x = true := by
  by_cases cut : x < 419
  ·
    exact packedRootCheckslrlrrrrl x hl cut
  ·
    exact packedRootCheckslrlrrrrr x (by omega) hh

theorem packedRootCheckslrlrrr (x : ℕ) (hl : 406 ≤ x) (hh : x < 424) :
    fullRoot x = true := by
  by_cases cut : x < 415
  ·
    exact packedRootCheckslrlrrrl x hl cut
  ·
    exact packedRootCheckslrlrrrr x (by omega) hh

theorem packedRootCheckslrlrr (x : ℕ) (hl : 388 ≤ x) (hh : x < 424) :
    fullRoot x = true := by
  by_cases cut : x < 406
  ·
    exact packedRootCheckslrlrrl x hl cut
  ·
    exact packedRootCheckslrlrrr x (by omega) hh

theorem packedRootCheckslrlr (x : ℕ) (hl : 353 ≤ x) (hh : x < 424) :
    fullRoot x = true := by
  by_cases cut : x < 388
  ·
    exact packedRootCheckslrlrl x hl cut
  ·
    exact packedRootCheckslrlrr x (by omega) hh

theorem packedRootCheckslrl (x : ℕ) (hl : 283 ≤ x) (hh : x < 424) :
    fullRoot x = true := by
  by_cases cut : x < 353
  ·
    exact packedRootCheckslrll x hl cut
  ·
    exact packedRootCheckslrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlllllll : ∀ x : Fin 1, fullRoot (424 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrllllllr : ∀ x : Fin 1, fullRoot (425 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrllllll (x : ℕ) (hl : 424 ≤ x) (hh : x < 426) :
    fullRoot x = true := by
  by_cases cut : x < 425
  ·
    have hh := packedRootCheckslrrlllllll (⟨x - 424, by omega⟩ : Fin 1)
    rwa [show 424 + (x - 424) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrllllllr (⟨x - 425, by omega⟩ : Fin 1)
    rwa [show 425 + (x - 425) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlllllrl : ∀ x : Fin 1, fullRoot (426 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlllllrr : ∀ x : Fin 1, fullRoot (427 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrlllllr (x : ℕ) (hl : 426 ≤ x) (hh : x < 428) :
    fullRoot x = true := by
  by_cases cut : x < 427
  ·
    have hh := packedRootCheckslrrlllllrl (⟨x - 426, by omega⟩ : Fin 1)
    rwa [show 426 + (x - 426) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrlllllrr (⟨x - 427, by omega⟩ : Fin 1)
    rwa [show 427 + (x - 427) = x by omega] at hh

theorem packedRootCheckslrrlllll (x : ℕ) (hl : 424 ≤ x) (hh : x < 428) :
    fullRoot x = true := by
  by_cases cut : x < 426
  ·
    exact packedRootCheckslrrllllll x hl cut
  ·
    exact packedRootCheckslrrlllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrllllrll : ∀ x : Fin 1, fullRoot (428 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrllllrlr : ∀ x : Fin 1, fullRoot (429 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrllllrl (x : ℕ) (hl : 428 ≤ x) (hh : x < 430) :
    fullRoot x = true := by
  by_cases cut : x < 429
  ·
    have hh := packedRootCheckslrrllllrll (⟨x - 428, by omega⟩ : Fin 1)
    rwa [show 428 + (x - 428) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrllllrlr (⟨x - 429, by omega⟩ : Fin 1)
    rwa [show 429 + (x - 429) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrllllrrl : ∀ x : Fin 1, fullRoot (430 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrllllrrr : ∀ x : Fin 1, fullRoot (431 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrllllrr (x : ℕ) (hl : 430 ≤ x) (hh : x < 432) :
    fullRoot x = true := by
  by_cases cut : x < 431
  ·
    have hh := packedRootCheckslrrllllrrl (⟨x - 430, by omega⟩ : Fin 1)
    rwa [show 430 + (x - 430) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrllllrrr (⟨x - 431, by omega⟩ : Fin 1)
    rwa [show 431 + (x - 431) = x by omega] at hh

theorem packedRootCheckslrrllllr (x : ℕ) (hl : 428 ≤ x) (hh : x < 432) :
    fullRoot x = true := by
  by_cases cut : x < 430
  ·
    exact packedRootCheckslrrllllrl x hl cut
  ·
    exact packedRootCheckslrrllllrr x (by omega) hh

theorem packedRootCheckslrrllll (x : ℕ) (hl : 424 ≤ x) (hh : x < 432) :
    fullRoot x = true := by
  by_cases cut : x < 428
  ·
    exact packedRootCheckslrrlllll x hl cut
  ·
    exact packedRootCheckslrrllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlllrlll : ∀ x : Fin 1, fullRoot (432 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlllrllr : ∀ x : Fin 1, fullRoot (433 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrlllrll (x : ℕ) (hl : 432 ≤ x) (hh : x < 434) :
    fullRoot x = true := by
  by_cases cut : x < 433
  ·
    have hh := packedRootCheckslrrlllrlll (⟨x - 432, by omega⟩ : Fin 1)
    rwa [show 432 + (x - 432) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrlllrllr (⟨x - 433, by omega⟩ : Fin 1)
    rwa [show 433 + (x - 433) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlllrlrl : ∀ x : Fin 1, fullRoot (434 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlllrlrr : ∀ x : Fin 1, fullRoot (435 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrlllrlr (x : ℕ) (hl : 434 ≤ x) (hh : x < 436) :
    fullRoot x = true := by
  by_cases cut : x < 435
  ·
    have hh := packedRootCheckslrrlllrlrl (⟨x - 434, by omega⟩ : Fin 1)
    rwa [show 434 + (x - 434) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrlllrlrr (⟨x - 435, by omega⟩ : Fin 1)
    rwa [show 435 + (x - 435) = x by omega] at hh

theorem packedRootCheckslrrlllrl (x : ℕ) (hl : 432 ≤ x) (hh : x < 436) :
    fullRoot x = true := by
  by_cases cut : x < 434
  ·
    exact packedRootCheckslrrlllrll x hl cut
  ·
    exact packedRootCheckslrrlllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlllrrll : ∀ x : Fin 1, fullRoot (436 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlllrrlr : ∀ x : Fin 1, fullRoot (437 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrlllrrl (x : ℕ) (hl : 436 ≤ x) (hh : x < 438) :
    fullRoot x = true := by
  by_cases cut : x < 437
  ·
    have hh := packedRootCheckslrrlllrrll (⟨x - 436, by omega⟩ : Fin 1)
    rwa [show 436 + (x - 436) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrlllrrlr (⟨x - 437, by omega⟩ : Fin 1)
    rwa [show 437 + (x - 437) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlllrrrl : ∀ x : Fin 1, fullRoot (438 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlllrrrrl : ∀ x : Fin 1, fullRoot (439 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlllrrrrr : ∀ x : Fin 1, fullRoot (440 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrlllrrrr (x : ℕ) (hl : 439 ≤ x) (hh : x < 441) :
    fullRoot x = true := by
  by_cases cut : x < 440
  ·
    have hh := packedRootCheckslrrlllrrrrl (⟨x - 439, by omega⟩ : Fin 1)
    rwa [show 439 + (x - 439) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrlllrrrrr (⟨x - 440, by omega⟩ : Fin 1)
    rwa [show 440 + (x - 440) = x by omega] at hh

theorem packedRootCheckslrrlllrrr (x : ℕ) (hl : 438 ≤ x) (hh : x < 441) :
    fullRoot x = true := by
  by_cases cut : x < 439
  ·
    have hh := packedRootCheckslrrlllrrrl (⟨x - 438, by omega⟩ : Fin 1)
    rwa [show 438 + (x - 438) = x by omega] at hh
  ·
    exact packedRootCheckslrrlllrrrr x (by omega) hh

theorem packedRootCheckslrrlllrr (x : ℕ) (hl : 436 ≤ x) (hh : x < 441) :
    fullRoot x = true := by
  by_cases cut : x < 438
  ·
    exact packedRootCheckslrrlllrrl x hl cut
  ·
    exact packedRootCheckslrrlllrrr x (by omega) hh

theorem packedRootCheckslrrlllr (x : ℕ) (hl : 432 ≤ x) (hh : x < 441) :
    fullRoot x = true := by
  by_cases cut : x < 436
  ·
    exact packedRootCheckslrrlllrl x hl cut
  ·
    exact packedRootCheckslrrlllrr x (by omega) hh

theorem packedRootCheckslrrlll (x : ℕ) (hl : 424 ≤ x) (hh : x < 441) :
    fullRoot x = true := by
  by_cases cut : x < 432
  ·
    exact packedRootCheckslrrllll x hl cut
  ·
    exact packedRootCheckslrrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrllrllll : ∀ x : Fin 1, fullRoot (441 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrllrlllr : ∀ x : Fin 1, fullRoot (442 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrllrlll (x : ℕ) (hl : 441 ≤ x) (hh : x < 443) :
    fullRoot x = true := by
  by_cases cut : x < 442
  ·
    have hh := packedRootCheckslrrllrllll (⟨x - 441, by omega⟩ : Fin 1)
    rwa [show 441 + (x - 441) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrllrlllr (⟨x - 442, by omega⟩ : Fin 1)
    rwa [show 442 + (x - 442) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrllrllrl : ∀ x : Fin 1, fullRoot (443 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrllrllrr : ∀ x : Fin 1, fullRoot (444 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrllrllr (x : ℕ) (hl : 443 ≤ x) (hh : x < 445) :
    fullRoot x = true := by
  by_cases cut : x < 444
  ·
    have hh := packedRootCheckslrrllrllrl (⟨x - 443, by omega⟩ : Fin 1)
    rwa [show 443 + (x - 443) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrllrllrr (⟨x - 444, by omega⟩ : Fin 1)
    rwa [show 444 + (x - 444) = x by omega] at hh

theorem packedRootCheckslrrllrll (x : ℕ) (hl : 441 ≤ x) (hh : x < 445) :
    fullRoot x = true := by
  by_cases cut : x < 443
  ·
    exact packedRootCheckslrrllrlll x hl cut
  ·
    exact packedRootCheckslrrllrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrllrlrll : ∀ x : Fin 1, fullRoot (445 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrllrlrlr : ∀ x : Fin 1, fullRoot (446 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrllrlrl (x : ℕ) (hl : 445 ≤ x) (hh : x < 447) :
    fullRoot x = true := by
  by_cases cut : x < 446
  ·
    have hh := packedRootCheckslrrllrlrll (⟨x - 445, by omega⟩ : Fin 1)
    rwa [show 445 + (x - 445) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrllrlrlr (⟨x - 446, by omega⟩ : Fin 1)
    rwa [show 446 + (x - 446) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrllrlrrl : ∀ x : Fin 1, fullRoot (447 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrllrlrrrl : ∀ x : Fin 1, fullRoot (448 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrllrlrrrr : ∀ x : Fin 1, fullRoot (449 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrllrlrrr (x : ℕ) (hl : 448 ≤ x) (hh : x < 450) :
    fullRoot x = true := by
  by_cases cut : x < 449
  ·
    have hh := packedRootCheckslrrllrlrrrl (⟨x - 448, by omega⟩ : Fin 1)
    rwa [show 448 + (x - 448) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrllrlrrrr (⟨x - 449, by omega⟩ : Fin 1)
    rwa [show 449 + (x - 449) = x by omega] at hh

theorem packedRootCheckslrrllrlrr (x : ℕ) (hl : 447 ≤ x) (hh : x < 450) :
    fullRoot x = true := by
  by_cases cut : x < 448
  ·
    have hh := packedRootCheckslrrllrlrrl (⟨x - 447, by omega⟩ : Fin 1)
    rwa [show 447 + (x - 447) = x by omega] at hh
  ·
    exact packedRootCheckslrrllrlrrr x (by omega) hh

theorem packedRootCheckslrrllrlr (x : ℕ) (hl : 445 ≤ x) (hh : x < 450) :
    fullRoot x = true := by
  by_cases cut : x < 447
  ·
    exact packedRootCheckslrrllrlrl x hl cut
  ·
    exact packedRootCheckslrrllrlrr x (by omega) hh

theorem packedRootCheckslrrllrl (x : ℕ) (hl : 441 ≤ x) (hh : x < 450) :
    fullRoot x = true := by
  by_cases cut : x < 445
  ·
    exact packedRootCheckslrrllrll x hl cut
  ·
    exact packedRootCheckslrrllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrllrrlll : ∀ x : Fin 1, fullRoot (450 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrllrrllr : ∀ x : Fin 1, fullRoot (451 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrllrrll (x : ℕ) (hl : 450 ≤ x) (hh : x < 452) :
    fullRoot x = true := by
  by_cases cut : x < 451
  ·
    have hh := packedRootCheckslrrllrrlll (⟨x - 450, by omega⟩ : Fin 1)
    rwa [show 450 + (x - 450) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrllrrllr (⟨x - 451, by omega⟩ : Fin 1)
    rwa [show 451 + (x - 451) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrllrrlrl : ∀ x : Fin 1, fullRoot (452 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrllrrlrr : ∀ x : Fin 1, fullRoot (453 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrllrrlr (x : ℕ) (hl : 452 ≤ x) (hh : x < 454) :
    fullRoot x = true := by
  by_cases cut : x < 453
  ·
    have hh := packedRootCheckslrrllrrlrl (⟨x - 452, by omega⟩ : Fin 1)
    rwa [show 452 + (x - 452) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrllrrlrr (⟨x - 453, by omega⟩ : Fin 1)
    rwa [show 453 + (x - 453) = x by omega] at hh

theorem packedRootCheckslrrllrrl (x : ℕ) (hl : 450 ≤ x) (hh : x < 454) :
    fullRoot x = true := by
  by_cases cut : x < 452
  ·
    exact packedRootCheckslrrllrrll x hl cut
  ·
    exact packedRootCheckslrrllrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrllrrrll : ∀ x : Fin 1, fullRoot (454 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrllrrrlr : ∀ x : Fin 1, fullRoot (455 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrllrrrl (x : ℕ) (hl : 454 ≤ x) (hh : x < 456) :
    fullRoot x = true := by
  by_cases cut : x < 455
  ·
    have hh := packedRootCheckslrrllrrrll (⟨x - 454, by omega⟩ : Fin 1)
    rwa [show 454 + (x - 454) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrllrrrlr (⟨x - 455, by omega⟩ : Fin 1)
    rwa [show 455 + (x - 455) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrllrrrrl : ∀ x : Fin 1, fullRoot (456 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrllrrrrrl : ∀ x : Fin 1, fullRoot (457 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrllrrrrrr : ∀ x : Fin 1, fullRoot (458 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrllrrrrr (x : ℕ) (hl : 457 ≤ x) (hh : x < 459) :
    fullRoot x = true := by
  by_cases cut : x < 458
  ·
    have hh := packedRootCheckslrrllrrrrrl (⟨x - 457, by omega⟩ : Fin 1)
    rwa [show 457 + (x - 457) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrllrrrrrr (⟨x - 458, by omega⟩ : Fin 1)
    rwa [show 458 + (x - 458) = x by omega] at hh

theorem packedRootCheckslrrllrrrr (x : ℕ) (hl : 456 ≤ x) (hh : x < 459) :
    fullRoot x = true := by
  by_cases cut : x < 457
  ·
    have hh := packedRootCheckslrrllrrrrl (⟨x - 456, by omega⟩ : Fin 1)
    rwa [show 456 + (x - 456) = x by omega] at hh
  ·
    exact packedRootCheckslrrllrrrrr x (by omega) hh

theorem packedRootCheckslrrllrrr (x : ℕ) (hl : 454 ≤ x) (hh : x < 459) :
    fullRoot x = true := by
  by_cases cut : x < 456
  ·
    exact packedRootCheckslrrllrrrl x hl cut
  ·
    exact packedRootCheckslrrllrrrr x (by omega) hh

theorem packedRootCheckslrrllrr (x : ℕ) (hl : 450 ≤ x) (hh : x < 459) :
    fullRoot x = true := by
  by_cases cut : x < 454
  ·
    exact packedRootCheckslrrllrrl x hl cut
  ·
    exact packedRootCheckslrrllrrr x (by omega) hh

theorem packedRootCheckslrrllr (x : ℕ) (hl : 441 ≤ x) (hh : x < 459) :
    fullRoot x = true := by
  by_cases cut : x < 450
  ·
    exact packedRootCheckslrrllrl x hl cut
  ·
    exact packedRootCheckslrrllrr x (by omega) hh

theorem packedRootCheckslrrll (x : ℕ) (hl : 424 ≤ x) (hh : x < 459) :
    fullRoot x = true := by
  by_cases cut : x < 441
  ·
    exact packedRootCheckslrrlll x hl cut
  ·
    exact packedRootCheckslrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrlllll : ∀ x : Fin 1, fullRoot (459 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrllllr : ∀ x : Fin 1, fullRoot (460 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrlrllll (x : ℕ) (hl : 459 ≤ x) (hh : x < 461) :
    fullRoot x = true := by
  by_cases cut : x < 460
  ·
    have hh := packedRootCheckslrrlrlllll (⟨x - 459, by omega⟩ : Fin 1)
    rwa [show 459 + (x - 459) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrlrllllr (⟨x - 460, by omega⟩ : Fin 1)
    rwa [show 460 + (x - 460) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrlllrl : ∀ x : Fin 1, fullRoot (461 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrlllrr : ∀ x : Fin 1, fullRoot (462 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrlrlllr (x : ℕ) (hl : 461 ≤ x) (hh : x < 463) :
    fullRoot x = true := by
  by_cases cut : x < 462
  ·
    have hh := packedRootCheckslrrlrlllrl (⟨x - 461, by omega⟩ : Fin 1)
    rwa [show 461 + (x - 461) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrlrlllrr (⟨x - 462, by omega⟩ : Fin 1)
    rwa [show 462 + (x - 462) = x by omega] at hh

theorem packedRootCheckslrrlrlll (x : ℕ) (hl : 459 ≤ x) (hh : x < 463) :
    fullRoot x = true := by
  by_cases cut : x < 461
  ·
    exact packedRootCheckslrrlrllll x hl cut
  ·
    exact packedRootCheckslrrlrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrllrll : ∀ x : Fin 1, fullRoot (463 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrllrlr : ∀ x : Fin 1, fullRoot (464 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrlrllrl (x : ℕ) (hl : 463 ≤ x) (hh : x < 465) :
    fullRoot x = true := by
  by_cases cut : x < 464
  ·
    have hh := packedRootCheckslrrlrllrll (⟨x - 463, by omega⟩ : Fin 1)
    rwa [show 463 + (x - 463) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrlrllrlr (⟨x - 464, by omega⟩ : Fin 1)
    rwa [show 464 + (x - 464) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrllrrl : ∀ x : Fin 1, fullRoot (465 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrllrrrl : ∀ x : Fin 1, fullRoot (466 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrllrrrr : ∀ x : Fin 1, fullRoot (467 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrlrllrrr (x : ℕ) (hl : 466 ≤ x) (hh : x < 468) :
    fullRoot x = true := by
  by_cases cut : x < 467
  ·
    have hh := packedRootCheckslrrlrllrrrl (⟨x - 466, by omega⟩ : Fin 1)
    rwa [show 466 + (x - 466) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrlrllrrrr (⟨x - 467, by omega⟩ : Fin 1)
    rwa [show 467 + (x - 467) = x by omega] at hh

theorem packedRootCheckslrrlrllrr (x : ℕ) (hl : 465 ≤ x) (hh : x < 468) :
    fullRoot x = true := by
  by_cases cut : x < 466
  ·
    have hh := packedRootCheckslrrlrllrrl (⟨x - 465, by omega⟩ : Fin 1)
    rwa [show 465 + (x - 465) = x by omega] at hh
  ·
    exact packedRootCheckslrrlrllrrr x (by omega) hh

theorem packedRootCheckslrrlrllr (x : ℕ) (hl : 463 ≤ x) (hh : x < 468) :
    fullRoot x = true := by
  by_cases cut : x < 465
  ·
    exact packedRootCheckslrrlrllrl x hl cut
  ·
    exact packedRootCheckslrrlrllrr x (by omega) hh

theorem packedRootCheckslrrlrll (x : ℕ) (hl : 459 ≤ x) (hh : x < 468) :
    fullRoot x = true := by
  by_cases cut : x < 463
  ·
    exact packedRootCheckslrrlrlll x hl cut
  ·
    exact packedRootCheckslrrlrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrlrlll : ∀ x : Fin 1, fullRoot (468 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrlrllr : ∀ x : Fin 1, fullRoot (469 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrlrlrll (x : ℕ) (hl : 468 ≤ x) (hh : x < 470) :
    fullRoot x = true := by
  by_cases cut : x < 469
  ·
    have hh := packedRootCheckslrrlrlrlll (⟨x - 468, by omega⟩ : Fin 1)
    rwa [show 468 + (x - 468) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrlrlrllr (⟨x - 469, by omega⟩ : Fin 1)
    rwa [show 469 + (x - 469) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrlrlrl : ∀ x : Fin 1, fullRoot (470 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrlrlrr : ∀ x : Fin 1, fullRoot (471 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrlrlrlr (x : ℕ) (hl : 470 ≤ x) (hh : x < 472) :
    fullRoot x = true := by
  by_cases cut : x < 471
  ·
    have hh := packedRootCheckslrrlrlrlrl (⟨x - 470, by omega⟩ : Fin 1)
    rwa [show 470 + (x - 470) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrlrlrlrr (⟨x - 471, by omega⟩ : Fin 1)
    rwa [show 471 + (x - 471) = x by omega] at hh

theorem packedRootCheckslrrlrlrl (x : ℕ) (hl : 468 ≤ x) (hh : x < 472) :
    fullRoot x = true := by
  by_cases cut : x < 470
  ·
    exact packedRootCheckslrrlrlrll x hl cut
  ·
    exact packedRootCheckslrrlrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrlrrll : ∀ x : Fin 1, fullRoot (472 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrlrrlr : ∀ x : Fin 1, fullRoot (473 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrlrlrrl (x : ℕ) (hl : 472 ≤ x) (hh : x < 474) :
    fullRoot x = true := by
  by_cases cut : x < 473
  ·
    have hh := packedRootCheckslrrlrlrrll (⟨x - 472, by omega⟩ : Fin 1)
    rwa [show 472 + (x - 472) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrlrlrrlr (⟨x - 473, by omega⟩ : Fin 1)
    rwa [show 473 + (x - 473) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrlrrrl : ∀ x : Fin 1, fullRoot (474 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrlrrrrl : ∀ x : Fin 1, fullRoot (475 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrlrrrrr : ∀ x : Fin 1, fullRoot (476 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrlrlrrrr (x : ℕ) (hl : 475 ≤ x) (hh : x < 477) :
    fullRoot x = true := by
  by_cases cut : x < 476
  ·
    have hh := packedRootCheckslrrlrlrrrrl (⟨x - 475, by omega⟩ : Fin 1)
    rwa [show 475 + (x - 475) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrlrlrrrrr (⟨x - 476, by omega⟩ : Fin 1)
    rwa [show 476 + (x - 476) = x by omega] at hh

theorem packedRootCheckslrrlrlrrr (x : ℕ) (hl : 474 ≤ x) (hh : x < 477) :
    fullRoot x = true := by
  by_cases cut : x < 475
  ·
    have hh := packedRootCheckslrrlrlrrrl (⟨x - 474, by omega⟩ : Fin 1)
    rwa [show 474 + (x - 474) = x by omega] at hh
  ·
    exact packedRootCheckslrrlrlrrrr x (by omega) hh

theorem packedRootCheckslrrlrlrr (x : ℕ) (hl : 472 ≤ x) (hh : x < 477) :
    fullRoot x = true := by
  by_cases cut : x < 474
  ·
    exact packedRootCheckslrrlrlrrl x hl cut
  ·
    exact packedRootCheckslrrlrlrrr x (by omega) hh

theorem packedRootCheckslrrlrlr (x : ℕ) (hl : 468 ≤ x) (hh : x < 477) :
    fullRoot x = true := by
  by_cases cut : x < 472
  ·
    exact packedRootCheckslrrlrlrl x hl cut
  ·
    exact packedRootCheckslrrlrlrr x (by omega) hh

theorem packedRootCheckslrrlrl (x : ℕ) (hl : 459 ≤ x) (hh : x < 477) :
    fullRoot x = true := by
  by_cases cut : x < 468
  ·
    exact packedRootCheckslrrlrll x hl cut
  ·
    exact packedRootCheckslrrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrrllll : ∀ x : Fin 1, fullRoot (477 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrrlllr : ∀ x : Fin 1, fullRoot (478 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrlrrlll (x : ℕ) (hl : 477 ≤ x) (hh : x < 479) :
    fullRoot x = true := by
  by_cases cut : x < 478
  ·
    have hh := packedRootCheckslrrlrrllll (⟨x - 477, by omega⟩ : Fin 1)
    rwa [show 477 + (x - 477) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrlrrlllr (⟨x - 478, by omega⟩ : Fin 1)
    rwa [show 478 + (x - 478) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrrllrl : ∀ x : Fin 1, fullRoot (479 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrrllrr : ∀ x : Fin 1, fullRoot (480 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrlrrllr (x : ℕ) (hl : 479 ≤ x) (hh : x < 481) :
    fullRoot x = true := by
  by_cases cut : x < 480
  ·
    have hh := packedRootCheckslrrlrrllrl (⟨x - 479, by omega⟩ : Fin 1)
    rwa [show 479 + (x - 479) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrlrrllrr (⟨x - 480, by omega⟩ : Fin 1)
    rwa [show 480 + (x - 480) = x by omega] at hh

theorem packedRootCheckslrrlrrll (x : ℕ) (hl : 477 ≤ x) (hh : x < 481) :
    fullRoot x = true := by
  by_cases cut : x < 479
  ·
    exact packedRootCheckslrrlrrlll x hl cut
  ·
    exact packedRootCheckslrrlrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrrlrll : ∀ x : Fin 1, fullRoot (481 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrrlrlr : ∀ x : Fin 1, fullRoot (482 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrlrrlrl (x : ℕ) (hl : 481 ≤ x) (hh : x < 483) :
    fullRoot x = true := by
  by_cases cut : x < 482
  ·
    have hh := packedRootCheckslrrlrrlrll (⟨x - 481, by omega⟩ : Fin 1)
    rwa [show 481 + (x - 481) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrlrrlrlr (⟨x - 482, by omega⟩ : Fin 1)
    rwa [show 482 + (x - 482) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrrlrrl : ∀ x : Fin 1, fullRoot (483 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrrlrrrl : ∀ x : Fin 1, fullRoot (484 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrrlrrrr : ∀ x : Fin 1, fullRoot (485 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrlrrlrrr (x : ℕ) (hl : 484 ≤ x) (hh : x < 486) :
    fullRoot x = true := by
  by_cases cut : x < 485
  ·
    have hh := packedRootCheckslrrlrrlrrrl (⟨x - 484, by omega⟩ : Fin 1)
    rwa [show 484 + (x - 484) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrlrrlrrrr (⟨x - 485, by omega⟩ : Fin 1)
    rwa [show 485 + (x - 485) = x by omega] at hh

theorem packedRootCheckslrrlrrlrr (x : ℕ) (hl : 483 ≤ x) (hh : x < 486) :
    fullRoot x = true := by
  by_cases cut : x < 484
  ·
    have hh := packedRootCheckslrrlrrlrrl (⟨x - 483, by omega⟩ : Fin 1)
    rwa [show 483 + (x - 483) = x by omega] at hh
  ·
    exact packedRootCheckslrrlrrlrrr x (by omega) hh

theorem packedRootCheckslrrlrrlr (x : ℕ) (hl : 481 ≤ x) (hh : x < 486) :
    fullRoot x = true := by
  by_cases cut : x < 483
  ·
    exact packedRootCheckslrrlrrlrl x hl cut
  ·
    exact packedRootCheckslrrlrrlrr x (by omega) hh

theorem packedRootCheckslrrlrrl (x : ℕ) (hl : 477 ≤ x) (hh : x < 486) :
    fullRoot x = true := by
  by_cases cut : x < 481
  ·
    exact packedRootCheckslrrlrrll x hl cut
  ·
    exact packedRootCheckslrrlrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrrrlll : ∀ x : Fin 1, fullRoot (486 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrrrllr : ∀ x : Fin 1, fullRoot (487 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrlrrrll (x : ℕ) (hl : 486 ≤ x) (hh : x < 488) :
    fullRoot x = true := by
  by_cases cut : x < 487
  ·
    have hh := packedRootCheckslrrlrrrlll (⟨x - 486, by omega⟩ : Fin 1)
    rwa [show 486 + (x - 486) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrlrrrllr (⟨x - 487, by omega⟩ : Fin 1)
    rwa [show 487 + (x - 487) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrrrlrl : ∀ x : Fin 1, fullRoot (488 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrrrlrr : ∀ x : Fin 1, fullRoot (489 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrlrrrlr (x : ℕ) (hl : 488 ≤ x) (hh : x < 490) :
    fullRoot x = true := by
  by_cases cut : x < 489
  ·
    have hh := packedRootCheckslrrlrrrlrl (⟨x - 488, by omega⟩ : Fin 1)
    rwa [show 488 + (x - 488) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrlrrrlrr (⟨x - 489, by omega⟩ : Fin 1)
    rwa [show 489 + (x - 489) = x by omega] at hh

theorem packedRootCheckslrrlrrrl (x : ℕ) (hl : 486 ≤ x) (hh : x < 490) :
    fullRoot x = true := by
  by_cases cut : x < 488
  ·
    exact packedRootCheckslrrlrrrll x hl cut
  ·
    exact packedRootCheckslrrlrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrrrrll : ∀ x : Fin 1, fullRoot (490 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrrrrlr : ∀ x : Fin 1, fullRoot (491 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrlrrrrl (x : ℕ) (hl : 490 ≤ x) (hh : x < 492) :
    fullRoot x = true := by
  by_cases cut : x < 491
  ·
    have hh := packedRootCheckslrrlrrrrll (⟨x - 490, by omega⟩ : Fin 1)
    rwa [show 490 + (x - 490) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrlrrrrlr (⟨x - 491, by omega⟩ : Fin 1)
    rwa [show 491 + (x - 491) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrrrrrl : ∀ x : Fin 1, fullRoot (492 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrrrrrrl : ∀ x : Fin 1, fullRoot (493 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrlrrrrrrr : ∀ x : Fin 1, fullRoot (494 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrlrrrrrr (x : ℕ) (hl : 493 ≤ x) (hh : x < 495) :
    fullRoot x = true := by
  by_cases cut : x < 494
  ·
    have hh := packedRootCheckslrrlrrrrrrl (⟨x - 493, by omega⟩ : Fin 1)
    rwa [show 493 + (x - 493) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrlrrrrrrr (⟨x - 494, by omega⟩ : Fin 1)
    rwa [show 494 + (x - 494) = x by omega] at hh

theorem packedRootCheckslrrlrrrrr (x : ℕ) (hl : 492 ≤ x) (hh : x < 495) :
    fullRoot x = true := by
  by_cases cut : x < 493
  ·
    have hh := packedRootCheckslrrlrrrrrl (⟨x - 492, by omega⟩ : Fin 1)
    rwa [show 492 + (x - 492) = x by omega] at hh
  ·
    exact packedRootCheckslrrlrrrrrr x (by omega) hh

theorem packedRootCheckslrrlrrrr (x : ℕ) (hl : 490 ≤ x) (hh : x < 495) :
    fullRoot x = true := by
  by_cases cut : x < 492
  ·
    exact packedRootCheckslrrlrrrrl x hl cut
  ·
    exact packedRootCheckslrrlrrrrr x (by omega) hh

theorem packedRootCheckslrrlrrr (x : ℕ) (hl : 486 ≤ x) (hh : x < 495) :
    fullRoot x = true := by
  by_cases cut : x < 490
  ·
    exact packedRootCheckslrrlrrrl x hl cut
  ·
    exact packedRootCheckslrrlrrrr x (by omega) hh

theorem packedRootCheckslrrlrr (x : ℕ) (hl : 477 ≤ x) (hh : x < 495) :
    fullRoot x = true := by
  by_cases cut : x < 486
  ·
    exact packedRootCheckslrrlrrl x hl cut
  ·
    exact packedRootCheckslrrlrrr x (by omega) hh

theorem packedRootCheckslrrlr (x : ℕ) (hl : 459 ≤ x) (hh : x < 495) :
    fullRoot x = true := by
  by_cases cut : x < 477
  ·
    exact packedRootCheckslrrlrl x hl cut
  ·
    exact packedRootCheckslrrlrr x (by omega) hh

theorem packedRootCheckslrrl (x : ℕ) (hl : 424 ≤ x) (hh : x < 495) :
    fullRoot x = true := by
  by_cases cut : x < 459
  ·
    exact packedRootCheckslrrll x hl cut
  ·
    exact packedRootCheckslrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrllllll : ∀ x : Fin 1, fullRoot (495 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrlllllr : ∀ x : Fin 1, fullRoot (496 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrlllll (x : ℕ) (hl : 495 ≤ x) (hh : x < 497) :
    fullRoot x = true := by
  by_cases cut : x < 496
  ·
    have hh := packedRootCheckslrrrllllll (⟨x - 495, by omega⟩ : Fin 1)
    rwa [show 495 + (x - 495) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrlllllr (⟨x - 496, by omega⟩ : Fin 1)
    rwa [show 496 + (x - 496) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrllllrl : ∀ x : Fin 1, fullRoot (497 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrllllrr : ∀ x : Fin 1, fullRoot (498 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrllllr (x : ℕ) (hl : 497 ≤ x) (hh : x < 499) :
    fullRoot x = true := by
  by_cases cut : x < 498
  ·
    have hh := packedRootCheckslrrrllllrl (⟨x - 497, by omega⟩ : Fin 1)
    rwa [show 497 + (x - 497) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrllllrr (⟨x - 498, by omega⟩ : Fin 1)
    rwa [show 498 + (x - 498) = x by omega] at hh

theorem packedRootCheckslrrrllll (x : ℕ) (hl : 495 ≤ x) (hh : x < 499) :
    fullRoot x = true := by
  by_cases cut : x < 497
  ·
    exact packedRootCheckslrrrlllll x hl cut
  ·
    exact packedRootCheckslrrrllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrlllrll : ∀ x : Fin 1, fullRoot (499 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrlllrlr : ∀ x : Fin 1, fullRoot (500 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrlllrl (x : ℕ) (hl : 499 ≤ x) (hh : x < 501) :
    fullRoot x = true := by
  by_cases cut : x < 500
  ·
    have hh := packedRootCheckslrrrlllrll (⟨x - 499, by omega⟩ : Fin 1)
    rwa [show 499 + (x - 499) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrlllrlr (⟨x - 500, by omega⟩ : Fin 1)
    rwa [show 500 + (x - 500) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrlllrrl : ∀ x : Fin 1, fullRoot (501 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrlllrrr : ∀ x : Fin 1, fullRoot (502 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrlllrr (x : ℕ) (hl : 501 ≤ x) (hh : x < 503) :
    fullRoot x = true := by
  by_cases cut : x < 502
  ·
    have hh := packedRootCheckslrrrlllrrl (⟨x - 501, by omega⟩ : Fin 1)
    rwa [show 501 + (x - 501) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrlllrrr (⟨x - 502, by omega⟩ : Fin 1)
    rwa [show 502 + (x - 502) = x by omega] at hh

theorem packedRootCheckslrrrlllr (x : ℕ) (hl : 499 ≤ x) (hh : x < 503) :
    fullRoot x = true := by
  by_cases cut : x < 501
  ·
    exact packedRootCheckslrrrlllrl x hl cut
  ·
    exact packedRootCheckslrrrlllrr x (by omega) hh

theorem packedRootCheckslrrrlll (x : ℕ) (hl : 495 ≤ x) (hh : x < 503) :
    fullRoot x = true := by
  by_cases cut : x < 499
  ·
    exact packedRootCheckslrrrllll x hl cut
  ·
    exact packedRootCheckslrrrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrllrlll : ∀ x : Fin 1, fullRoot (503 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrllrllr : ∀ x : Fin 1, fullRoot (504 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrllrll (x : ℕ) (hl : 503 ≤ x) (hh : x < 505) :
    fullRoot x = true := by
  by_cases cut : x < 504
  ·
    have hh := packedRootCheckslrrrllrlll (⟨x - 503, by omega⟩ : Fin 1)
    rwa [show 503 + (x - 503) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrllrllr (⟨x - 504, by omega⟩ : Fin 1)
    rwa [show 504 + (x - 504) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrllrlrl : ∀ x : Fin 1, fullRoot (505 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrllrlrr : ∀ x : Fin 1, fullRoot (506 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrllrlr (x : ℕ) (hl : 505 ≤ x) (hh : x < 507) :
    fullRoot x = true := by
  by_cases cut : x < 506
  ·
    have hh := packedRootCheckslrrrllrlrl (⟨x - 505, by omega⟩ : Fin 1)
    rwa [show 505 + (x - 505) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrllrlrr (⟨x - 506, by omega⟩ : Fin 1)
    rwa [show 506 + (x - 506) = x by omega] at hh

theorem packedRootCheckslrrrllrl (x : ℕ) (hl : 503 ≤ x) (hh : x < 507) :
    fullRoot x = true := by
  by_cases cut : x < 505
  ·
    exact packedRootCheckslrrrllrll x hl cut
  ·
    exact packedRootCheckslrrrllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrllrrll : ∀ x : Fin 1, fullRoot (507 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrllrrlr : ∀ x : Fin 1, fullRoot (508 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrllrrl (x : ℕ) (hl : 507 ≤ x) (hh : x < 509) :
    fullRoot x = true := by
  by_cases cut : x < 508
  ·
    have hh := packedRootCheckslrrrllrrll (⟨x - 507, by omega⟩ : Fin 1)
    rwa [show 507 + (x - 507) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrllrrlr (⟨x - 508, by omega⟩ : Fin 1)
    rwa [show 508 + (x - 508) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrllrrrl : ∀ x : Fin 1, fullRoot (509 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrllrrrrl : ∀ x : Fin 1, fullRoot (510 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrllrrrrr : ∀ x : Fin 1, fullRoot (511 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrllrrrr (x : ℕ) (hl : 510 ≤ x) (hh : x < 512) :
    fullRoot x = true := by
  by_cases cut : x < 511
  ·
    have hh := packedRootCheckslrrrllrrrrl (⟨x - 510, by omega⟩ : Fin 1)
    rwa [show 510 + (x - 510) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrllrrrrr (⟨x - 511, by omega⟩ : Fin 1)
    rwa [show 511 + (x - 511) = x by omega] at hh

theorem packedRootCheckslrrrllrrr (x : ℕ) (hl : 509 ≤ x) (hh : x < 512) :
    fullRoot x = true := by
  by_cases cut : x < 510
  ·
    have hh := packedRootCheckslrrrllrrrl (⟨x - 509, by omega⟩ : Fin 1)
    rwa [show 509 + (x - 509) = x by omega] at hh
  ·
    exact packedRootCheckslrrrllrrrr x (by omega) hh

theorem packedRootCheckslrrrllrr (x : ℕ) (hl : 507 ≤ x) (hh : x < 512) :
    fullRoot x = true := by
  by_cases cut : x < 509
  ·
    exact packedRootCheckslrrrllrrl x hl cut
  ·
    exact packedRootCheckslrrrllrrr x (by omega) hh

theorem packedRootCheckslrrrllr (x : ℕ) (hl : 503 ≤ x) (hh : x < 512) :
    fullRoot x = true := by
  by_cases cut : x < 507
  ·
    exact packedRootCheckslrrrllrl x hl cut
  ·
    exact packedRootCheckslrrrllrr x (by omega) hh

theorem packedRootCheckslrrrll (x : ℕ) (hl : 495 ≤ x) (hh : x < 512) :
    fullRoot x = true := by
  by_cases cut : x < 503
  ·
    exact packedRootCheckslrrrlll x hl cut
  ·
    exact packedRootCheckslrrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrlrllll : ∀ x : Fin 1, fullRoot (512 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrlrlllr : ∀ x : Fin 1, fullRoot (513 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrlrlll (x : ℕ) (hl : 512 ≤ x) (hh : x < 514) :
    fullRoot x = true := by
  by_cases cut : x < 513
  ·
    have hh := packedRootCheckslrrrlrllll (⟨x - 512, by omega⟩ : Fin 1)
    rwa [show 512 + (x - 512) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrlrlllr (⟨x - 513, by omega⟩ : Fin 1)
    rwa [show 513 + (x - 513) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrlrllrl : ∀ x : Fin 1, fullRoot (514 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrlrllrr : ∀ x : Fin 1, fullRoot (515 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrlrllr (x : ℕ) (hl : 514 ≤ x) (hh : x < 516) :
    fullRoot x = true := by
  by_cases cut : x < 515
  ·
    have hh := packedRootCheckslrrrlrllrl (⟨x - 514, by omega⟩ : Fin 1)
    rwa [show 514 + (x - 514) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrlrllrr (⟨x - 515, by omega⟩ : Fin 1)
    rwa [show 515 + (x - 515) = x by omega] at hh

theorem packedRootCheckslrrrlrll (x : ℕ) (hl : 512 ≤ x) (hh : x < 516) :
    fullRoot x = true := by
  by_cases cut : x < 514
  ·
    exact packedRootCheckslrrrlrlll x hl cut
  ·
    exact packedRootCheckslrrrlrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrlrlrll : ∀ x : Fin 1, fullRoot (516 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrlrlrlr : ∀ x : Fin 1, fullRoot (517 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrlrlrl (x : ℕ) (hl : 516 ≤ x) (hh : x < 518) :
    fullRoot x = true := by
  by_cases cut : x < 517
  ·
    have hh := packedRootCheckslrrrlrlrll (⟨x - 516, by omega⟩ : Fin 1)
    rwa [show 516 + (x - 516) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrlrlrlr (⟨x - 517, by omega⟩ : Fin 1)
    rwa [show 517 + (x - 517) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrlrlrrl : ∀ x : Fin 1, fullRoot (518 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrlrlrrrl : ∀ x : Fin 1, fullRoot (519 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrlrlrrrr : ∀ x : Fin 1, fullRoot (520 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrlrlrrr (x : ℕ) (hl : 519 ≤ x) (hh : x < 521) :
    fullRoot x = true := by
  by_cases cut : x < 520
  ·
    have hh := packedRootCheckslrrrlrlrrrl (⟨x - 519, by omega⟩ : Fin 1)
    rwa [show 519 + (x - 519) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrlrlrrrr (⟨x - 520, by omega⟩ : Fin 1)
    rwa [show 520 + (x - 520) = x by omega] at hh

theorem packedRootCheckslrrrlrlrr (x : ℕ) (hl : 518 ≤ x) (hh : x < 521) :
    fullRoot x = true := by
  by_cases cut : x < 519
  ·
    have hh := packedRootCheckslrrrlrlrrl (⟨x - 518, by omega⟩ : Fin 1)
    rwa [show 518 + (x - 518) = x by omega] at hh
  ·
    exact packedRootCheckslrrrlrlrrr x (by omega) hh

theorem packedRootCheckslrrrlrlr (x : ℕ) (hl : 516 ≤ x) (hh : x < 521) :
    fullRoot x = true := by
  by_cases cut : x < 518
  ·
    exact packedRootCheckslrrrlrlrl x hl cut
  ·
    exact packedRootCheckslrrrlrlrr x (by omega) hh

theorem packedRootCheckslrrrlrl (x : ℕ) (hl : 512 ≤ x) (hh : x < 521) :
    fullRoot x = true := by
  by_cases cut : x < 516
  ·
    exact packedRootCheckslrrrlrll x hl cut
  ·
    exact packedRootCheckslrrrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrlrrlll : ∀ x : Fin 1, fullRoot (521 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrlrrllr : ∀ x : Fin 1, fullRoot (522 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrlrrll (x : ℕ) (hl : 521 ≤ x) (hh : x < 523) :
    fullRoot x = true := by
  by_cases cut : x < 522
  ·
    have hh := packedRootCheckslrrrlrrlll (⟨x - 521, by omega⟩ : Fin 1)
    rwa [show 521 + (x - 521) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrlrrllr (⟨x - 522, by omega⟩ : Fin 1)
    rwa [show 522 + (x - 522) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrlrrlrl : ∀ x : Fin 1, fullRoot (523 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrlrrlrr : ∀ x : Fin 1, fullRoot (524 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrlrrlr (x : ℕ) (hl : 523 ≤ x) (hh : x < 525) :
    fullRoot x = true := by
  by_cases cut : x < 524
  ·
    have hh := packedRootCheckslrrrlrrlrl (⟨x - 523, by omega⟩ : Fin 1)
    rwa [show 523 + (x - 523) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrlrrlrr (⟨x - 524, by omega⟩ : Fin 1)
    rwa [show 524 + (x - 524) = x by omega] at hh

theorem packedRootCheckslrrrlrrl (x : ℕ) (hl : 521 ≤ x) (hh : x < 525) :
    fullRoot x = true := by
  by_cases cut : x < 523
  ·
    exact packedRootCheckslrrrlrrll x hl cut
  ·
    exact packedRootCheckslrrrlrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrlrrrll : ∀ x : Fin 1, fullRoot (525 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrlrrrlr : ∀ x : Fin 1, fullRoot (526 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrlrrrl (x : ℕ) (hl : 525 ≤ x) (hh : x < 527) :
    fullRoot x = true := by
  by_cases cut : x < 526
  ·
    have hh := packedRootCheckslrrrlrrrll (⟨x - 525, by omega⟩ : Fin 1)
    rwa [show 525 + (x - 525) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrlrrrlr (⟨x - 526, by omega⟩ : Fin 1)
    rwa [show 526 + (x - 526) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrlrrrrl : ∀ x : Fin 1, fullRoot (527 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrlrrrrrl : ∀ x : Fin 1, fullRoot (528 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrlrrrrrr : ∀ x : Fin 1, fullRoot (529 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrlrrrrr (x : ℕ) (hl : 528 ≤ x) (hh : x < 530) :
    fullRoot x = true := by
  by_cases cut : x < 529
  ·
    have hh := packedRootCheckslrrrlrrrrrl (⟨x - 528, by omega⟩ : Fin 1)
    rwa [show 528 + (x - 528) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrlrrrrrr (⟨x - 529, by omega⟩ : Fin 1)
    rwa [show 529 + (x - 529) = x by omega] at hh

theorem packedRootCheckslrrrlrrrr (x : ℕ) (hl : 527 ≤ x) (hh : x < 530) :
    fullRoot x = true := by
  by_cases cut : x < 528
  ·
    have hh := packedRootCheckslrrrlrrrrl (⟨x - 527, by omega⟩ : Fin 1)
    rwa [show 527 + (x - 527) = x by omega] at hh
  ·
    exact packedRootCheckslrrrlrrrrr x (by omega) hh

theorem packedRootCheckslrrrlrrr (x : ℕ) (hl : 525 ≤ x) (hh : x < 530) :
    fullRoot x = true := by
  by_cases cut : x < 527
  ·
    exact packedRootCheckslrrrlrrrl x hl cut
  ·
    exact packedRootCheckslrrrlrrrr x (by omega) hh

theorem packedRootCheckslrrrlrr (x : ℕ) (hl : 521 ≤ x) (hh : x < 530) :
    fullRoot x = true := by
  by_cases cut : x < 525
  ·
    exact packedRootCheckslrrrlrrl x hl cut
  ·
    exact packedRootCheckslrrrlrrr x (by omega) hh

theorem packedRootCheckslrrrlr (x : ℕ) (hl : 512 ≤ x) (hh : x < 530) :
    fullRoot x = true := by
  by_cases cut : x < 521
  ·
    exact packedRootCheckslrrrlrl x hl cut
  ·
    exact packedRootCheckslrrrlrr x (by omega) hh

theorem packedRootCheckslrrrl (x : ℕ) (hl : 495 ≤ x) (hh : x < 530) :
    fullRoot x = true := by
  by_cases cut : x < 512
  ·
    exact packedRootCheckslrrrll x hl cut
  ·
    exact packedRootCheckslrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrlllll : ∀ x : Fin 1, fullRoot (530 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrllllr : ∀ x : Fin 1, fullRoot (531 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrrllll (x : ℕ) (hl : 530 ≤ x) (hh : x < 532) :
    fullRoot x = true := by
  by_cases cut : x < 531
  ·
    have hh := packedRootCheckslrrrrlllll (⟨x - 530, by omega⟩ : Fin 1)
    rwa [show 530 + (x - 530) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrrllllr (⟨x - 531, by omega⟩ : Fin 1)
    rwa [show 531 + (x - 531) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrlllrl : ∀ x : Fin 1, fullRoot (532 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrlllrr : ∀ x : Fin 1, fullRoot (533 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrrlllr (x : ℕ) (hl : 532 ≤ x) (hh : x < 534) :
    fullRoot x = true := by
  by_cases cut : x < 533
  ·
    have hh := packedRootCheckslrrrrlllrl (⟨x - 532, by omega⟩ : Fin 1)
    rwa [show 532 + (x - 532) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrrlllrr (⟨x - 533, by omega⟩ : Fin 1)
    rwa [show 533 + (x - 533) = x by omega] at hh

theorem packedRootCheckslrrrrlll (x : ℕ) (hl : 530 ≤ x) (hh : x < 534) :
    fullRoot x = true := by
  by_cases cut : x < 532
  ·
    exact packedRootCheckslrrrrllll x hl cut
  ·
    exact packedRootCheckslrrrrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrllrll : ∀ x : Fin 1, fullRoot (534 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrllrlr : ∀ x : Fin 1, fullRoot (535 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrrllrl (x : ℕ) (hl : 534 ≤ x) (hh : x < 536) :
    fullRoot x = true := by
  by_cases cut : x < 535
  ·
    have hh := packedRootCheckslrrrrllrll (⟨x - 534, by omega⟩ : Fin 1)
    rwa [show 534 + (x - 534) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrrllrlr (⟨x - 535, by omega⟩ : Fin 1)
    rwa [show 535 + (x - 535) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrllrrl : ∀ x : Fin 1, fullRoot (536 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrllrrrl : ∀ x : Fin 1, fullRoot (537 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrllrrrr : ∀ x : Fin 1, fullRoot (538 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrrllrrr (x : ℕ) (hl : 537 ≤ x) (hh : x < 539) :
    fullRoot x = true := by
  by_cases cut : x < 538
  ·
    have hh := packedRootCheckslrrrrllrrrl (⟨x - 537, by omega⟩ : Fin 1)
    rwa [show 537 + (x - 537) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrrllrrrr (⟨x - 538, by omega⟩ : Fin 1)
    rwa [show 538 + (x - 538) = x by omega] at hh

theorem packedRootCheckslrrrrllrr (x : ℕ) (hl : 536 ≤ x) (hh : x < 539) :
    fullRoot x = true := by
  by_cases cut : x < 537
  ·
    have hh := packedRootCheckslrrrrllrrl (⟨x - 536, by omega⟩ : Fin 1)
    rwa [show 536 + (x - 536) = x by omega] at hh
  ·
    exact packedRootCheckslrrrrllrrr x (by omega) hh

theorem packedRootCheckslrrrrllr (x : ℕ) (hl : 534 ≤ x) (hh : x < 539) :
    fullRoot x = true := by
  by_cases cut : x < 536
  ·
    exact packedRootCheckslrrrrllrl x hl cut
  ·
    exact packedRootCheckslrrrrllrr x (by omega) hh

theorem packedRootCheckslrrrrll (x : ℕ) (hl : 530 ≤ x) (hh : x < 539) :
    fullRoot x = true := by
  by_cases cut : x < 534
  ·
    exact packedRootCheckslrrrrlll x hl cut
  ·
    exact packedRootCheckslrrrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrlrlll : ∀ x : Fin 1, fullRoot (539 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrlrllr : ∀ x : Fin 1, fullRoot (540 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrrlrll (x : ℕ) (hl : 539 ≤ x) (hh : x < 541) :
    fullRoot x = true := by
  by_cases cut : x < 540
  ·
    have hh := packedRootCheckslrrrrlrlll (⟨x - 539, by omega⟩ : Fin 1)
    rwa [show 539 + (x - 539) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrrlrllr (⟨x - 540, by omega⟩ : Fin 1)
    rwa [show 540 + (x - 540) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrlrlrl : ∀ x : Fin 1, fullRoot (541 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrlrlrr : ∀ x : Fin 1, fullRoot (542 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrrlrlr (x : ℕ) (hl : 541 ≤ x) (hh : x < 543) :
    fullRoot x = true := by
  by_cases cut : x < 542
  ·
    have hh := packedRootCheckslrrrrlrlrl (⟨x - 541, by omega⟩ : Fin 1)
    rwa [show 541 + (x - 541) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrrlrlrr (⟨x - 542, by omega⟩ : Fin 1)
    rwa [show 542 + (x - 542) = x by omega] at hh

theorem packedRootCheckslrrrrlrl (x : ℕ) (hl : 539 ≤ x) (hh : x < 543) :
    fullRoot x = true := by
  by_cases cut : x < 541
  ·
    exact packedRootCheckslrrrrlrll x hl cut
  ·
    exact packedRootCheckslrrrrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrlrrll : ∀ x : Fin 1, fullRoot (543 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrlrrlr : ∀ x : Fin 1, fullRoot (544 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrrlrrl (x : ℕ) (hl : 543 ≤ x) (hh : x < 545) :
    fullRoot x = true := by
  by_cases cut : x < 544
  ·
    have hh := packedRootCheckslrrrrlrrll (⟨x - 543, by omega⟩ : Fin 1)
    rwa [show 543 + (x - 543) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrrlrrlr (⟨x - 544, by omega⟩ : Fin 1)
    rwa [show 544 + (x - 544) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrlrrrl : ∀ x : Fin 1, fullRoot (545 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrlrrrrl : ∀ x : Fin 1, fullRoot (546 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrlrrrrr : ∀ x : Fin 1, fullRoot (547 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrrlrrrr (x : ℕ) (hl : 546 ≤ x) (hh : x < 548) :
    fullRoot x = true := by
  by_cases cut : x < 547
  ·
    have hh := packedRootCheckslrrrrlrrrrl (⟨x - 546, by omega⟩ : Fin 1)
    rwa [show 546 + (x - 546) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrrlrrrrr (⟨x - 547, by omega⟩ : Fin 1)
    rwa [show 547 + (x - 547) = x by omega] at hh

theorem packedRootCheckslrrrrlrrr (x : ℕ) (hl : 545 ≤ x) (hh : x < 548) :
    fullRoot x = true := by
  by_cases cut : x < 546
  ·
    have hh := packedRootCheckslrrrrlrrrl (⟨x - 545, by omega⟩ : Fin 1)
    rwa [show 545 + (x - 545) = x by omega] at hh
  ·
    exact packedRootCheckslrrrrlrrrr x (by omega) hh

theorem packedRootCheckslrrrrlrr (x : ℕ) (hl : 543 ≤ x) (hh : x < 548) :
    fullRoot x = true := by
  by_cases cut : x < 545
  ·
    exact packedRootCheckslrrrrlrrl x hl cut
  ·
    exact packedRootCheckslrrrrlrrr x (by omega) hh

theorem packedRootCheckslrrrrlr (x : ℕ) (hl : 539 ≤ x) (hh : x < 548) :
    fullRoot x = true := by
  by_cases cut : x < 543
  ·
    exact packedRootCheckslrrrrlrl x hl cut
  ·
    exact packedRootCheckslrrrrlrr x (by omega) hh

theorem packedRootCheckslrrrrl (x : ℕ) (hl : 530 ≤ x) (hh : x < 548) :
    fullRoot x = true := by
  by_cases cut : x < 539
  ·
    exact packedRootCheckslrrrrll x hl cut
  ·
    exact packedRootCheckslrrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrrllll : ∀ x : Fin 1, fullRoot (548 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrrlllr : ∀ x : Fin 1, fullRoot (549 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrrrlll (x : ℕ) (hl : 548 ≤ x) (hh : x < 550) :
    fullRoot x = true := by
  by_cases cut : x < 549
  ·
    have hh := packedRootCheckslrrrrrllll (⟨x - 548, by omega⟩ : Fin 1)
    rwa [show 548 + (x - 548) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrrrlllr (⟨x - 549, by omega⟩ : Fin 1)
    rwa [show 549 + (x - 549) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrrllrl : ∀ x : Fin 1, fullRoot (550 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrrllrr : ∀ x : Fin 1, fullRoot (551 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrrrllr (x : ℕ) (hl : 550 ≤ x) (hh : x < 552) :
    fullRoot x = true := by
  by_cases cut : x < 551
  ·
    have hh := packedRootCheckslrrrrrllrl (⟨x - 550, by omega⟩ : Fin 1)
    rwa [show 550 + (x - 550) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrrrllrr (⟨x - 551, by omega⟩ : Fin 1)
    rwa [show 551 + (x - 551) = x by omega] at hh

theorem packedRootCheckslrrrrrll (x : ℕ) (hl : 548 ≤ x) (hh : x < 552) :
    fullRoot x = true := by
  by_cases cut : x < 550
  ·
    exact packedRootCheckslrrrrrlll x hl cut
  ·
    exact packedRootCheckslrrrrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrrlrll : ∀ x : Fin 1, fullRoot (552 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrrlrlr : ∀ x : Fin 1, fullRoot (553 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrrrlrl (x : ℕ) (hl : 552 ≤ x) (hh : x < 554) :
    fullRoot x = true := by
  by_cases cut : x < 553
  ·
    have hh := packedRootCheckslrrrrrlrll (⟨x - 552, by omega⟩ : Fin 1)
    rwa [show 552 + (x - 552) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrrrlrlr (⟨x - 553, by omega⟩ : Fin 1)
    rwa [show 553 + (x - 553) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrrlrrl : ∀ x : Fin 1, fullRoot (554 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrrlrrrl : ∀ x : Fin 1, fullRoot (555 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrrlrrrr : ∀ x : Fin 1, fullRoot (556 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrrrlrrr (x : ℕ) (hl : 555 ≤ x) (hh : x < 557) :
    fullRoot x = true := by
  by_cases cut : x < 556
  ·
    have hh := packedRootCheckslrrrrrlrrrl (⟨x - 555, by omega⟩ : Fin 1)
    rwa [show 555 + (x - 555) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrrrlrrrr (⟨x - 556, by omega⟩ : Fin 1)
    rwa [show 556 + (x - 556) = x by omega] at hh

end JR13
