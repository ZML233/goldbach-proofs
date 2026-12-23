import Conjectures.TriangleLogSaving.Jr13.G283Jr13PackedDataPart03

namespace JR13
open Finset

theorem packedRootCheckslrrrrrlrr (x : ℕ) (hl : 554 ≤ x) (hh : x < 557) :
    fullRoot x = true := by
  by_cases cut : x < 555
  ·
    have hh := packedRootCheckslrrrrrlrrl (⟨x - 554, by omega⟩ : Fin 1)
    rwa [show 554 + (x - 554) = x by omega] at hh
  ·
    exact packedRootCheckslrrrrrlrrr x (by omega) hh

theorem packedRootCheckslrrrrrlr (x : ℕ) (hl : 552 ≤ x) (hh : x < 557) :
    fullRoot x = true := by
  by_cases cut : x < 554
  ·
    exact packedRootCheckslrrrrrlrl x hl cut
  ·
    exact packedRootCheckslrrrrrlrr x (by omega) hh

theorem packedRootCheckslrrrrrl (x : ℕ) (hl : 548 ≤ x) (hh : x < 557) :
    fullRoot x = true := by
  by_cases cut : x < 552
  ·
    exact packedRootCheckslrrrrrll x hl cut
  ·
    exact packedRootCheckslrrrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrrrlll : ∀ x : Fin 1, fullRoot (557 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrrrllr : ∀ x : Fin 1, fullRoot (558 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrrrrll (x : ℕ) (hl : 557 ≤ x) (hh : x < 559) :
    fullRoot x = true := by
  by_cases cut : x < 558
  ·
    have hh := packedRootCheckslrrrrrrlll (⟨x - 557, by omega⟩ : Fin 1)
    rwa [show 557 + (x - 557) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrrrrllr (⟨x - 558, by omega⟩ : Fin 1)
    rwa [show 558 + (x - 558) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrrrlrl : ∀ x : Fin 1, fullRoot (559 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrrrlrr : ∀ x : Fin 1, fullRoot (560 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrrrrlr (x : ℕ) (hl : 559 ≤ x) (hh : x < 561) :
    fullRoot x = true := by
  by_cases cut : x < 560
  ·
    have hh := packedRootCheckslrrrrrrlrl (⟨x - 559, by omega⟩ : Fin 1)
    rwa [show 559 + (x - 559) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrrrrlrr (⟨x - 560, by omega⟩ : Fin 1)
    rwa [show 560 + (x - 560) = x by omega] at hh

theorem packedRootCheckslrrrrrrl (x : ℕ) (hl : 557 ≤ x) (hh : x < 561) :
    fullRoot x = true := by
  by_cases cut : x < 559
  ·
    exact packedRootCheckslrrrrrrll x hl cut
  ·
    exact packedRootCheckslrrrrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrrrrll : ∀ x : Fin 1, fullRoot (561 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrrrrlr : ∀ x : Fin 1, fullRoot (562 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrrrrrl (x : ℕ) (hl : 561 ≤ x) (hh : x < 563) :
    fullRoot x = true := by
  by_cases cut : x < 562
  ·
    have hh := packedRootCheckslrrrrrrrll (⟨x - 561, by omega⟩ : Fin 1)
    rwa [show 561 + (x - 561) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrrrrrlr (⟨x - 562, by omega⟩ : Fin 1)
    rwa [show 562 + (x - 562) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrrrrrl : ∀ x : Fin 1, fullRoot (563 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrrrrrrl : ∀ x : Fin 1, fullRoot (564 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootCheckslrrrrrrrrrr : ∀ x : Fin 1, fullRoot (565 + x.val) = true := by
  decide +kernel

theorem packedRootCheckslrrrrrrrrr (x : ℕ) (hl : 564 ≤ x) (hh : x < 566) :
    fullRoot x = true := by
  by_cases cut : x < 565
  ·
    have hh := packedRootCheckslrrrrrrrrrl (⟨x - 564, by omega⟩ : Fin 1)
    rwa [show 564 + (x - 564) = x by omega] at hh
  ·
    have hh := packedRootCheckslrrrrrrrrrr (⟨x - 565, by omega⟩ : Fin 1)
    rwa [show 565 + (x - 565) = x by omega] at hh

theorem packedRootCheckslrrrrrrrr (x : ℕ) (hl : 563 ≤ x) (hh : x < 566) :
    fullRoot x = true := by
  by_cases cut : x < 564
  ·
    have hh := packedRootCheckslrrrrrrrrl (⟨x - 563, by omega⟩ : Fin 1)
    rwa [show 563 + (x - 563) = x by omega] at hh
  ·
    exact packedRootCheckslrrrrrrrrr x (by omega) hh

theorem packedRootCheckslrrrrrrr (x : ℕ) (hl : 561 ≤ x) (hh : x < 566) :
    fullRoot x = true := by
  by_cases cut : x < 563
  ·
    exact packedRootCheckslrrrrrrrl x hl cut
  ·
    exact packedRootCheckslrrrrrrrr x (by omega) hh

theorem packedRootCheckslrrrrrr (x : ℕ) (hl : 557 ≤ x) (hh : x < 566) :
    fullRoot x = true := by
  by_cases cut : x < 561
  ·
    exact packedRootCheckslrrrrrrl x hl cut
  ·
    exact packedRootCheckslrrrrrrr x (by omega) hh

theorem packedRootCheckslrrrrr (x : ℕ) (hl : 548 ≤ x) (hh : x < 566) :
    fullRoot x = true := by
  by_cases cut : x < 557
  ·
    exact packedRootCheckslrrrrrl x hl cut
  ·
    exact packedRootCheckslrrrrrr x (by omega) hh

theorem packedRootCheckslrrrr (x : ℕ) (hl : 530 ≤ x) (hh : x < 566) :
    fullRoot x = true := by
  by_cases cut : x < 548
  ·
    exact packedRootCheckslrrrrl x hl cut
  ·
    exact packedRootCheckslrrrrr x (by omega) hh

theorem packedRootCheckslrrr (x : ℕ) (hl : 495 ≤ x) (hh : x < 566) :
    fullRoot x = true := by
  by_cases cut : x < 530
  ·
    exact packedRootCheckslrrrl x hl cut
  ·
    exact packedRootCheckslrrrr x (by omega) hh

theorem packedRootCheckslrr (x : ℕ) (hl : 424 ≤ x) (hh : x < 566) :
    fullRoot x = true := by
  by_cases cut : x < 495
  ·
    exact packedRootCheckslrrl x hl cut
  ·
    exact packedRootCheckslrrr x (by omega) hh

theorem packedRootCheckslr (x : ℕ) (hl : 283 ≤ x) (hh : x < 566) :
    fullRoot x = true := by
  by_cases cut : x < 424
  ·
    exact packedRootCheckslrl x hl cut
  ·
    exact packedRootCheckslrr x (by omega) hh

theorem packedRootChecksl (x : ℕ) (hl : 0 ≤ x) (hh : x < 566) :
    fullRoot x = true := by
  by_cases cut : x < 283
  ·
    exact packedRootChecksll x hl cut
  ·
    exact packedRootCheckslr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllllllll : ∀ x : Fin 1, fullRoot (566 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllllllllr : ∀ x : Fin 1, fullRoot (567 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllllllll (x : ℕ) (hl : 566 ≤ x) (hh : x < 568) :
    fullRoot x = true := by
  by_cases cut : x < 567
  ·
    have hh := packedRootChecksrlllllllll (⟨x - 566, by omega⟩ : Fin 1)
    rwa [show 566 + (x - 566) = x by omega] at hh
  ·
    have hh := packedRootChecksrllllllllr (⟨x - 567, by omega⟩ : Fin 1)
    rwa [show 567 + (x - 567) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllllllrl : ∀ x : Fin 1, fullRoot (568 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllllllrr : ∀ x : Fin 1, fullRoot (569 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlllllllr (x : ℕ) (hl : 568 ≤ x) (hh : x < 570) :
    fullRoot x = true := by
  by_cases cut : x < 569
  ·
    have hh := packedRootChecksrlllllllrl (⟨x - 568, by omega⟩ : Fin 1)
    rwa [show 568 + (x - 568) = x by omega] at hh
  ·
    have hh := packedRootChecksrlllllllrr (⟨x - 569, by omega⟩ : Fin 1)
    rwa [show 569 + (x - 569) = x by omega] at hh

theorem packedRootChecksrlllllll (x : ℕ) (hl : 566 ≤ x) (hh : x < 570) :
    fullRoot x = true := by
  by_cases cut : x < 568
  ·
    exact packedRootChecksrllllllll x hl cut
  ·
    exact packedRootChecksrlllllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllllllrll : ∀ x : Fin 1, fullRoot (570 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllllllrlr : ∀ x : Fin 1, fullRoot (571 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllllllrl (x : ℕ) (hl : 570 ≤ x) (hh : x < 572) :
    fullRoot x = true := by
  by_cases cut : x < 571
  ·
    have hh := packedRootChecksrllllllrll (⟨x - 570, by omega⟩ : Fin 1)
    rwa [show 570 + (x - 570) = x by omega] at hh
  ·
    have hh := packedRootChecksrllllllrlr (⟨x - 571, by omega⟩ : Fin 1)
    rwa [show 571 + (x - 571) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllllllrrl : ∀ x : Fin 1, fullRoot (572 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllllllrrr : ∀ x : Fin 1, fullRoot (573 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllllllrr (x : ℕ) (hl : 572 ≤ x) (hh : x < 574) :
    fullRoot x = true := by
  by_cases cut : x < 573
  ·
    have hh := packedRootChecksrllllllrrl (⟨x - 572, by omega⟩ : Fin 1)
    rwa [show 572 + (x - 572) = x by omega] at hh
  ·
    have hh := packedRootChecksrllllllrrr (⟨x - 573, by omega⟩ : Fin 1)
    rwa [show 573 + (x - 573) = x by omega] at hh

theorem packedRootChecksrllllllr (x : ℕ) (hl : 570 ≤ x) (hh : x < 574) :
    fullRoot x = true := by
  by_cases cut : x < 572
  ·
    exact packedRootChecksrllllllrl x hl cut
  ·
    exact packedRootChecksrllllllrr x (by omega) hh

theorem packedRootChecksrllllll (x : ℕ) (hl : 566 ≤ x) (hh : x < 574) :
    fullRoot x = true := by
  by_cases cut : x < 570
  ·
    exact packedRootChecksrlllllll x hl cut
  ·
    exact packedRootChecksrllllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllllrlll : ∀ x : Fin 1, fullRoot (574 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllllrllr : ∀ x : Fin 1, fullRoot (575 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlllllrll (x : ℕ) (hl : 574 ≤ x) (hh : x < 576) :
    fullRoot x = true := by
  by_cases cut : x < 575
  ·
    have hh := packedRootChecksrlllllrlll (⟨x - 574, by omega⟩ : Fin 1)
    rwa [show 574 + (x - 574) = x by omega] at hh
  ·
    have hh := packedRootChecksrlllllrllr (⟨x - 575, by omega⟩ : Fin 1)
    rwa [show 575 + (x - 575) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllllrlrl : ∀ x : Fin 1, fullRoot (576 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllllrlrr : ∀ x : Fin 1, fullRoot (577 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlllllrlr (x : ℕ) (hl : 576 ≤ x) (hh : x < 578) :
    fullRoot x = true := by
  by_cases cut : x < 577
  ·
    have hh := packedRootChecksrlllllrlrl (⟨x - 576, by omega⟩ : Fin 1)
    rwa [show 576 + (x - 576) = x by omega] at hh
  ·
    have hh := packedRootChecksrlllllrlrr (⟨x - 577, by omega⟩ : Fin 1)
    rwa [show 577 + (x - 577) = x by omega] at hh

theorem packedRootChecksrlllllrl (x : ℕ) (hl : 574 ≤ x) (hh : x < 578) :
    fullRoot x = true := by
  by_cases cut : x < 576
  ·
    exact packedRootChecksrlllllrll x hl cut
  ·
    exact packedRootChecksrlllllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllllrrll : ∀ x : Fin 1, fullRoot (578 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllllrrlr : ∀ x : Fin 1, fullRoot (579 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlllllrrl (x : ℕ) (hl : 578 ≤ x) (hh : x < 580) :
    fullRoot x = true := by
  by_cases cut : x < 579
  ·
    have hh := packedRootChecksrlllllrrll (⟨x - 578, by omega⟩ : Fin 1)
    rwa [show 578 + (x - 578) = x by omega] at hh
  ·
    have hh := packedRootChecksrlllllrrlr (⟨x - 579, by omega⟩ : Fin 1)
    rwa [show 579 + (x - 579) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllllrrrl : ∀ x : Fin 1, fullRoot (580 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllllrrrrl : ∀ x : Fin 1, fullRoot (581 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllllrrrrr : ∀ x : Fin 1, fullRoot (582 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlllllrrrr (x : ℕ) (hl : 581 ≤ x) (hh : x < 583) :
    fullRoot x = true := by
  by_cases cut : x < 582
  ·
    have hh := packedRootChecksrlllllrrrrl (⟨x - 581, by omega⟩ : Fin 1)
    rwa [show 581 + (x - 581) = x by omega] at hh
  ·
    have hh := packedRootChecksrlllllrrrrr (⟨x - 582, by omega⟩ : Fin 1)
    rwa [show 582 + (x - 582) = x by omega] at hh

theorem packedRootChecksrlllllrrr (x : ℕ) (hl : 580 ≤ x) (hh : x < 583) :
    fullRoot x = true := by
  by_cases cut : x < 581
  ·
    have hh := packedRootChecksrlllllrrrl (⟨x - 580, by omega⟩ : Fin 1)
    rwa [show 580 + (x - 580) = x by omega] at hh
  ·
    exact packedRootChecksrlllllrrrr x (by omega) hh

theorem packedRootChecksrlllllrr (x : ℕ) (hl : 578 ≤ x) (hh : x < 583) :
    fullRoot x = true := by
  by_cases cut : x < 580
  ·
    exact packedRootChecksrlllllrrl x hl cut
  ·
    exact packedRootChecksrlllllrrr x (by omega) hh

theorem packedRootChecksrlllllr (x : ℕ) (hl : 574 ≤ x) (hh : x < 583) :
    fullRoot x = true := by
  by_cases cut : x < 578
  ·
    exact packedRootChecksrlllllrl x hl cut
  ·
    exact packedRootChecksrlllllrr x (by omega) hh

theorem packedRootChecksrlllll (x : ℕ) (hl : 566 ≤ x) (hh : x < 583) :
    fullRoot x = true := by
  by_cases cut : x < 574
  ·
    exact packedRootChecksrllllll x hl cut
  ·
    exact packedRootChecksrlllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllllrllll : ∀ x : Fin 1, fullRoot (583 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllllrlllr : ∀ x : Fin 1, fullRoot (584 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllllrlll (x : ℕ) (hl : 583 ≤ x) (hh : x < 585) :
    fullRoot x = true := by
  by_cases cut : x < 584
  ·
    have hh := packedRootChecksrllllrllll (⟨x - 583, by omega⟩ : Fin 1)
    rwa [show 583 + (x - 583) = x by omega] at hh
  ·
    have hh := packedRootChecksrllllrlllr (⟨x - 584, by omega⟩ : Fin 1)
    rwa [show 584 + (x - 584) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllllrllrl : ∀ x : Fin 1, fullRoot (585 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllllrllrr : ∀ x : Fin 1, fullRoot (586 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllllrllr (x : ℕ) (hl : 585 ≤ x) (hh : x < 587) :
    fullRoot x = true := by
  by_cases cut : x < 586
  ·
    have hh := packedRootChecksrllllrllrl (⟨x - 585, by omega⟩ : Fin 1)
    rwa [show 585 + (x - 585) = x by omega] at hh
  ·
    have hh := packedRootChecksrllllrllrr (⟨x - 586, by omega⟩ : Fin 1)
    rwa [show 586 + (x - 586) = x by omega] at hh

theorem packedRootChecksrllllrll (x : ℕ) (hl : 583 ≤ x) (hh : x < 587) :
    fullRoot x = true := by
  by_cases cut : x < 585
  ·
    exact packedRootChecksrllllrlll x hl cut
  ·
    exact packedRootChecksrllllrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllllrlrll : ∀ x : Fin 1, fullRoot (587 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllllrlrlr : ∀ x : Fin 1, fullRoot (588 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllllrlrl (x : ℕ) (hl : 587 ≤ x) (hh : x < 589) :
    fullRoot x = true := by
  by_cases cut : x < 588
  ·
    have hh := packedRootChecksrllllrlrll (⟨x - 587, by omega⟩ : Fin 1)
    rwa [show 587 + (x - 587) = x by omega] at hh
  ·
    have hh := packedRootChecksrllllrlrlr (⟨x - 588, by omega⟩ : Fin 1)
    rwa [show 588 + (x - 588) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllllrlrrl : ∀ x : Fin 1, fullRoot (589 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllllrlrrrl : ∀ x : Fin 1, fullRoot (590 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllllrlrrrr : ∀ x : Fin 1, fullRoot (591 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllllrlrrr (x : ℕ) (hl : 590 ≤ x) (hh : x < 592) :
    fullRoot x = true := by
  by_cases cut : x < 591
  ·
    have hh := packedRootChecksrllllrlrrrl (⟨x - 590, by omega⟩ : Fin 1)
    rwa [show 590 + (x - 590) = x by omega] at hh
  ·
    have hh := packedRootChecksrllllrlrrrr (⟨x - 591, by omega⟩ : Fin 1)
    rwa [show 591 + (x - 591) = x by omega] at hh

theorem packedRootChecksrllllrlrr (x : ℕ) (hl : 589 ≤ x) (hh : x < 592) :
    fullRoot x = true := by
  by_cases cut : x < 590
  ·
    have hh := packedRootChecksrllllrlrrl (⟨x - 589, by omega⟩ : Fin 1)
    rwa [show 589 + (x - 589) = x by omega] at hh
  ·
    exact packedRootChecksrllllrlrrr x (by omega) hh

theorem packedRootChecksrllllrlr (x : ℕ) (hl : 587 ≤ x) (hh : x < 592) :
    fullRoot x = true := by
  by_cases cut : x < 589
  ·
    exact packedRootChecksrllllrlrl x hl cut
  ·
    exact packedRootChecksrllllrlrr x (by omega) hh

theorem packedRootChecksrllllrl (x : ℕ) (hl : 583 ≤ x) (hh : x < 592) :
    fullRoot x = true := by
  by_cases cut : x < 587
  ·
    exact packedRootChecksrllllrll x hl cut
  ·
    exact packedRootChecksrllllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllllrrlll : ∀ x : Fin 1, fullRoot (592 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllllrrllr : ∀ x : Fin 1, fullRoot (593 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllllrrll (x : ℕ) (hl : 592 ≤ x) (hh : x < 594) :
    fullRoot x = true := by
  by_cases cut : x < 593
  ·
    have hh := packedRootChecksrllllrrlll (⟨x - 592, by omega⟩ : Fin 1)
    rwa [show 592 + (x - 592) = x by omega] at hh
  ·
    have hh := packedRootChecksrllllrrllr (⟨x - 593, by omega⟩ : Fin 1)
    rwa [show 593 + (x - 593) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllllrrlrl : ∀ x : Fin 1, fullRoot (594 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllllrrlrr : ∀ x : Fin 1, fullRoot (595 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllllrrlr (x : ℕ) (hl : 594 ≤ x) (hh : x < 596) :
    fullRoot x = true := by
  by_cases cut : x < 595
  ·
    have hh := packedRootChecksrllllrrlrl (⟨x - 594, by omega⟩ : Fin 1)
    rwa [show 594 + (x - 594) = x by omega] at hh
  ·
    have hh := packedRootChecksrllllrrlrr (⟨x - 595, by omega⟩ : Fin 1)
    rwa [show 595 + (x - 595) = x by omega] at hh

theorem packedRootChecksrllllrrl (x : ℕ) (hl : 592 ≤ x) (hh : x < 596) :
    fullRoot x = true := by
  by_cases cut : x < 594
  ·
    exact packedRootChecksrllllrrll x hl cut
  ·
    exact packedRootChecksrllllrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllllrrrll : ∀ x : Fin 1, fullRoot (596 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllllrrrlr : ∀ x : Fin 1, fullRoot (597 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllllrrrl (x : ℕ) (hl : 596 ≤ x) (hh : x < 598) :
    fullRoot x = true := by
  by_cases cut : x < 597
  ·
    have hh := packedRootChecksrllllrrrll (⟨x - 596, by omega⟩ : Fin 1)
    rwa [show 596 + (x - 596) = x by omega] at hh
  ·
    have hh := packedRootChecksrllllrrrlr (⟨x - 597, by omega⟩ : Fin 1)
    rwa [show 597 + (x - 597) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllllrrrrl : ∀ x : Fin 1, fullRoot (598 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllllrrrrrl : ∀ x : Fin 1, fullRoot (599 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllllrrrrrr : ∀ x : Fin 1, fullRoot (600 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllllrrrrr (x : ℕ) (hl : 599 ≤ x) (hh : x < 601) :
    fullRoot x = true := by
  by_cases cut : x < 600
  ·
    have hh := packedRootChecksrllllrrrrrl (⟨x - 599, by omega⟩ : Fin 1)
    rwa [show 599 + (x - 599) = x by omega] at hh
  ·
    have hh := packedRootChecksrllllrrrrrr (⟨x - 600, by omega⟩ : Fin 1)
    rwa [show 600 + (x - 600) = x by omega] at hh

theorem packedRootChecksrllllrrrr (x : ℕ) (hl : 598 ≤ x) (hh : x < 601) :
    fullRoot x = true := by
  by_cases cut : x < 599
  ·
    have hh := packedRootChecksrllllrrrrl (⟨x - 598, by omega⟩ : Fin 1)
    rwa [show 598 + (x - 598) = x by omega] at hh
  ·
    exact packedRootChecksrllllrrrrr x (by omega) hh

theorem packedRootChecksrllllrrr (x : ℕ) (hl : 596 ≤ x) (hh : x < 601) :
    fullRoot x = true := by
  by_cases cut : x < 598
  ·
    exact packedRootChecksrllllrrrl x hl cut
  ·
    exact packedRootChecksrllllrrrr x (by omega) hh

theorem packedRootChecksrllllrr (x : ℕ) (hl : 592 ≤ x) (hh : x < 601) :
    fullRoot x = true := by
  by_cases cut : x < 596
  ·
    exact packedRootChecksrllllrrl x hl cut
  ·
    exact packedRootChecksrllllrrr x (by omega) hh

theorem packedRootChecksrllllr (x : ℕ) (hl : 583 ≤ x) (hh : x < 601) :
    fullRoot x = true := by
  by_cases cut : x < 592
  ·
    exact packedRootChecksrllllrl x hl cut
  ·
    exact packedRootChecksrllllrr x (by omega) hh

theorem packedRootChecksrllll (x : ℕ) (hl : 566 ≤ x) (hh : x < 601) :
    fullRoot x = true := by
  by_cases cut : x < 583
  ·
    exact packedRootChecksrlllll x hl cut
  ·
    exact packedRootChecksrllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrlllll : ∀ x : Fin 1, fullRoot (601 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrllllr : ∀ x : Fin 1, fullRoot (602 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlllrllll (x : ℕ) (hl : 601 ≤ x) (hh : x < 603) :
    fullRoot x = true := by
  by_cases cut : x < 602
  ·
    have hh := packedRootChecksrlllrlllll (⟨x - 601, by omega⟩ : Fin 1)
    rwa [show 601 + (x - 601) = x by omega] at hh
  ·
    have hh := packedRootChecksrlllrllllr (⟨x - 602, by omega⟩ : Fin 1)
    rwa [show 602 + (x - 602) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrlllrl : ∀ x : Fin 1, fullRoot (603 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrlllrr : ∀ x : Fin 1, fullRoot (604 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlllrlllr (x : ℕ) (hl : 603 ≤ x) (hh : x < 605) :
    fullRoot x = true := by
  by_cases cut : x < 604
  ·
    have hh := packedRootChecksrlllrlllrl (⟨x - 603, by omega⟩ : Fin 1)
    rwa [show 603 + (x - 603) = x by omega] at hh
  ·
    have hh := packedRootChecksrlllrlllrr (⟨x - 604, by omega⟩ : Fin 1)
    rwa [show 604 + (x - 604) = x by omega] at hh

theorem packedRootChecksrlllrlll (x : ℕ) (hl : 601 ≤ x) (hh : x < 605) :
    fullRoot x = true := by
  by_cases cut : x < 603
  ·
    exact packedRootChecksrlllrllll x hl cut
  ·
    exact packedRootChecksrlllrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrllrll : ∀ x : Fin 1, fullRoot (605 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrllrlr : ∀ x : Fin 1, fullRoot (606 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlllrllrl (x : ℕ) (hl : 605 ≤ x) (hh : x < 607) :
    fullRoot x = true := by
  by_cases cut : x < 606
  ·
    have hh := packedRootChecksrlllrllrll (⟨x - 605, by omega⟩ : Fin 1)
    rwa [show 605 + (x - 605) = x by omega] at hh
  ·
    have hh := packedRootChecksrlllrllrlr (⟨x - 606, by omega⟩ : Fin 1)
    rwa [show 606 + (x - 606) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrllrrl : ∀ x : Fin 1, fullRoot (607 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrllrrr : ∀ x : Fin 1, fullRoot (608 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlllrllrr (x : ℕ) (hl : 607 ≤ x) (hh : x < 609) :
    fullRoot x = true := by
  by_cases cut : x < 608
  ·
    have hh := packedRootChecksrlllrllrrl (⟨x - 607, by omega⟩ : Fin 1)
    rwa [show 607 + (x - 607) = x by omega] at hh
  ·
    have hh := packedRootChecksrlllrllrrr (⟨x - 608, by omega⟩ : Fin 1)
    rwa [show 608 + (x - 608) = x by omega] at hh

theorem packedRootChecksrlllrllr (x : ℕ) (hl : 605 ≤ x) (hh : x < 609) :
    fullRoot x = true := by
  by_cases cut : x < 607
  ·
    exact packedRootChecksrlllrllrl x hl cut
  ·
    exact packedRootChecksrlllrllrr x (by omega) hh

theorem packedRootChecksrlllrll (x : ℕ) (hl : 601 ≤ x) (hh : x < 609) :
    fullRoot x = true := by
  by_cases cut : x < 605
  ·
    exact packedRootChecksrlllrlll x hl cut
  ·
    exact packedRootChecksrlllrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrlrlll : ∀ x : Fin 1, fullRoot (609 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrlrllr : ∀ x : Fin 1, fullRoot (610 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlllrlrll (x : ℕ) (hl : 609 ≤ x) (hh : x < 611) :
    fullRoot x = true := by
  by_cases cut : x < 610
  ·
    have hh := packedRootChecksrlllrlrlll (⟨x - 609, by omega⟩ : Fin 1)
    rwa [show 609 + (x - 609) = x by omega] at hh
  ·
    have hh := packedRootChecksrlllrlrllr (⟨x - 610, by omega⟩ : Fin 1)
    rwa [show 610 + (x - 610) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrlrlrl : ∀ x : Fin 1, fullRoot (611 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrlrlrr : ∀ x : Fin 1, fullRoot (612 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlllrlrlr (x : ℕ) (hl : 611 ≤ x) (hh : x < 613) :
    fullRoot x = true := by
  by_cases cut : x < 612
  ·
    have hh := packedRootChecksrlllrlrlrl (⟨x - 611, by omega⟩ : Fin 1)
    rwa [show 611 + (x - 611) = x by omega] at hh
  ·
    have hh := packedRootChecksrlllrlrlrr (⟨x - 612, by omega⟩ : Fin 1)
    rwa [show 612 + (x - 612) = x by omega] at hh

theorem packedRootChecksrlllrlrl (x : ℕ) (hl : 609 ≤ x) (hh : x < 613) :
    fullRoot x = true := by
  by_cases cut : x < 611
  ·
    exact packedRootChecksrlllrlrll x hl cut
  ·
    exact packedRootChecksrlllrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrlrrll : ∀ x : Fin 1, fullRoot (613 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrlrrlr : ∀ x : Fin 1, fullRoot (614 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlllrlrrl (x : ℕ) (hl : 613 ≤ x) (hh : x < 615) :
    fullRoot x = true := by
  by_cases cut : x < 614
  ·
    have hh := packedRootChecksrlllrlrrll (⟨x - 613, by omega⟩ : Fin 1)
    rwa [show 613 + (x - 613) = x by omega] at hh
  ·
    have hh := packedRootChecksrlllrlrrlr (⟨x - 614, by omega⟩ : Fin 1)
    rwa [show 614 + (x - 614) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrlrrrl : ∀ x : Fin 1, fullRoot (615 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrlrrrrl : ∀ x : Fin 1, fullRoot (616 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrlrrrrr : ∀ x : Fin 1, fullRoot (617 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlllrlrrrr (x : ℕ) (hl : 616 ≤ x) (hh : x < 618) :
    fullRoot x = true := by
  by_cases cut : x < 617
  ·
    have hh := packedRootChecksrlllrlrrrrl (⟨x - 616, by omega⟩ : Fin 1)
    rwa [show 616 + (x - 616) = x by omega] at hh
  ·
    have hh := packedRootChecksrlllrlrrrrr (⟨x - 617, by omega⟩ : Fin 1)
    rwa [show 617 + (x - 617) = x by omega] at hh

theorem packedRootChecksrlllrlrrr (x : ℕ) (hl : 615 ≤ x) (hh : x < 618) :
    fullRoot x = true := by
  by_cases cut : x < 616
  ·
    have hh := packedRootChecksrlllrlrrrl (⟨x - 615, by omega⟩ : Fin 1)
    rwa [show 615 + (x - 615) = x by omega] at hh
  ·
    exact packedRootChecksrlllrlrrrr x (by omega) hh

theorem packedRootChecksrlllrlrr (x : ℕ) (hl : 613 ≤ x) (hh : x < 618) :
    fullRoot x = true := by
  by_cases cut : x < 615
  ·
    exact packedRootChecksrlllrlrrl x hl cut
  ·
    exact packedRootChecksrlllrlrrr x (by omega) hh

theorem packedRootChecksrlllrlr (x : ℕ) (hl : 609 ≤ x) (hh : x < 618) :
    fullRoot x = true := by
  by_cases cut : x < 613
  ·
    exact packedRootChecksrlllrlrl x hl cut
  ·
    exact packedRootChecksrlllrlrr x (by omega) hh

theorem packedRootChecksrlllrl (x : ℕ) (hl : 601 ≤ x) (hh : x < 618) :
    fullRoot x = true := by
  by_cases cut : x < 609
  ·
    exact packedRootChecksrlllrll x hl cut
  ·
    exact packedRootChecksrlllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrrllll : ∀ x : Fin 1, fullRoot (618 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrrlllr : ∀ x : Fin 1, fullRoot (619 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlllrrlll (x : ℕ) (hl : 618 ≤ x) (hh : x < 620) :
    fullRoot x = true := by
  by_cases cut : x < 619
  ·
    have hh := packedRootChecksrlllrrllll (⟨x - 618, by omega⟩ : Fin 1)
    rwa [show 618 + (x - 618) = x by omega] at hh
  ·
    have hh := packedRootChecksrlllrrlllr (⟨x - 619, by omega⟩ : Fin 1)
    rwa [show 619 + (x - 619) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrrllrl : ∀ x : Fin 1, fullRoot (620 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrrllrr : ∀ x : Fin 1, fullRoot (621 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlllrrllr (x : ℕ) (hl : 620 ≤ x) (hh : x < 622) :
    fullRoot x = true := by
  by_cases cut : x < 621
  ·
    have hh := packedRootChecksrlllrrllrl (⟨x - 620, by omega⟩ : Fin 1)
    rwa [show 620 + (x - 620) = x by omega] at hh
  ·
    have hh := packedRootChecksrlllrrllrr (⟨x - 621, by omega⟩ : Fin 1)
    rwa [show 621 + (x - 621) = x by omega] at hh

theorem packedRootChecksrlllrrll (x : ℕ) (hl : 618 ≤ x) (hh : x < 622) :
    fullRoot x = true := by
  by_cases cut : x < 620
  ·
    exact packedRootChecksrlllrrlll x hl cut
  ·
    exact packedRootChecksrlllrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrrlrll : ∀ x : Fin 1, fullRoot (622 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrrlrlr : ∀ x : Fin 1, fullRoot (623 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlllrrlrl (x : ℕ) (hl : 622 ≤ x) (hh : x < 624) :
    fullRoot x = true := by
  by_cases cut : x < 623
  ·
    have hh := packedRootChecksrlllrrlrll (⟨x - 622, by omega⟩ : Fin 1)
    rwa [show 622 + (x - 622) = x by omega] at hh
  ·
    have hh := packedRootChecksrlllrrlrlr (⟨x - 623, by omega⟩ : Fin 1)
    rwa [show 623 + (x - 623) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrrlrrl : ∀ x : Fin 1, fullRoot (624 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrrlrrrl : ∀ x : Fin 1, fullRoot (625 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrrlrrrr : ∀ x : Fin 1, fullRoot (626 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlllrrlrrr (x : ℕ) (hl : 625 ≤ x) (hh : x < 627) :
    fullRoot x = true := by
  by_cases cut : x < 626
  ·
    have hh := packedRootChecksrlllrrlrrrl (⟨x - 625, by omega⟩ : Fin 1)
    rwa [show 625 + (x - 625) = x by omega] at hh
  ·
    have hh := packedRootChecksrlllrrlrrrr (⟨x - 626, by omega⟩ : Fin 1)
    rwa [show 626 + (x - 626) = x by omega] at hh

theorem packedRootChecksrlllrrlrr (x : ℕ) (hl : 624 ≤ x) (hh : x < 627) :
    fullRoot x = true := by
  by_cases cut : x < 625
  ·
    have hh := packedRootChecksrlllrrlrrl (⟨x - 624, by omega⟩ : Fin 1)
    rwa [show 624 + (x - 624) = x by omega] at hh
  ·
    exact packedRootChecksrlllrrlrrr x (by omega) hh

theorem packedRootChecksrlllrrlr (x : ℕ) (hl : 622 ≤ x) (hh : x < 627) :
    fullRoot x = true := by
  by_cases cut : x < 624
  ·
    exact packedRootChecksrlllrrlrl x hl cut
  ·
    exact packedRootChecksrlllrrlrr x (by omega) hh

theorem packedRootChecksrlllrrl (x : ℕ) (hl : 618 ≤ x) (hh : x < 627) :
    fullRoot x = true := by
  by_cases cut : x < 622
  ·
    exact packedRootChecksrlllrrll x hl cut
  ·
    exact packedRootChecksrlllrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrrrlll : ∀ x : Fin 1, fullRoot (627 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrrrllr : ∀ x : Fin 1, fullRoot (628 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlllrrrll (x : ℕ) (hl : 627 ≤ x) (hh : x < 629) :
    fullRoot x = true := by
  by_cases cut : x < 628
  ·
    have hh := packedRootChecksrlllrrrlll (⟨x - 627, by omega⟩ : Fin 1)
    rwa [show 627 + (x - 627) = x by omega] at hh
  ·
    have hh := packedRootChecksrlllrrrllr (⟨x - 628, by omega⟩ : Fin 1)
    rwa [show 628 + (x - 628) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrrrlrl : ∀ x : Fin 1, fullRoot (629 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrrrlrr : ∀ x : Fin 1, fullRoot (630 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlllrrrlr (x : ℕ) (hl : 629 ≤ x) (hh : x < 631) :
    fullRoot x = true := by
  by_cases cut : x < 630
  ·
    have hh := packedRootChecksrlllrrrlrl (⟨x - 629, by omega⟩ : Fin 1)
    rwa [show 629 + (x - 629) = x by omega] at hh
  ·
    have hh := packedRootChecksrlllrrrlrr (⟨x - 630, by omega⟩ : Fin 1)
    rwa [show 630 + (x - 630) = x by omega] at hh

theorem packedRootChecksrlllrrrl (x : ℕ) (hl : 627 ≤ x) (hh : x < 631) :
    fullRoot x = true := by
  by_cases cut : x < 629
  ·
    exact packedRootChecksrlllrrrll x hl cut
  ·
    exact packedRootChecksrlllrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrrrrll : ∀ x : Fin 1, fullRoot (631 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrrrrlr : ∀ x : Fin 1, fullRoot (632 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlllrrrrl (x : ℕ) (hl : 631 ≤ x) (hh : x < 633) :
    fullRoot x = true := by
  by_cases cut : x < 632
  ·
    have hh := packedRootChecksrlllrrrrll (⟨x - 631, by omega⟩ : Fin 1)
    rwa [show 631 + (x - 631) = x by omega] at hh
  ·
    have hh := packedRootChecksrlllrrrrlr (⟨x - 632, by omega⟩ : Fin 1)
    rwa [show 632 + (x - 632) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrrrrrl : ∀ x : Fin 1, fullRoot (633 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrrrrrrl : ∀ x : Fin 1, fullRoot (634 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlllrrrrrrr : ∀ x : Fin 1, fullRoot (635 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlllrrrrrr (x : ℕ) (hl : 634 ≤ x) (hh : x < 636) :
    fullRoot x = true := by
  by_cases cut : x < 635
  ·
    have hh := packedRootChecksrlllrrrrrrl (⟨x - 634, by omega⟩ : Fin 1)
    rwa [show 634 + (x - 634) = x by omega] at hh
  ·
    have hh := packedRootChecksrlllrrrrrrr (⟨x - 635, by omega⟩ : Fin 1)
    rwa [show 635 + (x - 635) = x by omega] at hh

theorem packedRootChecksrlllrrrrr (x : ℕ) (hl : 633 ≤ x) (hh : x < 636) :
    fullRoot x = true := by
  by_cases cut : x < 634
  ·
    have hh := packedRootChecksrlllrrrrrl (⟨x - 633, by omega⟩ : Fin 1)
    rwa [show 633 + (x - 633) = x by omega] at hh
  ·
    exact packedRootChecksrlllrrrrrr x (by omega) hh

theorem packedRootChecksrlllrrrr (x : ℕ) (hl : 631 ≤ x) (hh : x < 636) :
    fullRoot x = true := by
  by_cases cut : x < 633
  ·
    exact packedRootChecksrlllrrrrl x hl cut
  ·
    exact packedRootChecksrlllrrrrr x (by omega) hh

theorem packedRootChecksrlllrrr (x : ℕ) (hl : 627 ≤ x) (hh : x < 636) :
    fullRoot x = true := by
  by_cases cut : x < 631
  ·
    exact packedRootChecksrlllrrrl x hl cut
  ·
    exact packedRootChecksrlllrrrr x (by omega) hh

theorem packedRootChecksrlllrr (x : ℕ) (hl : 618 ≤ x) (hh : x < 636) :
    fullRoot x = true := by
  by_cases cut : x < 627
  ·
    exact packedRootChecksrlllrrl x hl cut
  ·
    exact packedRootChecksrlllrrr x (by omega) hh

theorem packedRootChecksrlllr (x : ℕ) (hl : 601 ≤ x) (hh : x < 636) :
    fullRoot x = true := by
  by_cases cut : x < 618
  ·
    exact packedRootChecksrlllrl x hl cut
  ·
    exact packedRootChecksrlllrr x (by omega) hh

theorem packedRootChecksrlll (x : ℕ) (hl : 566 ≤ x) (hh : x < 636) :
    fullRoot x = true := by
  by_cases cut : x < 601
  ·
    exact packedRootChecksrllll x hl cut
  ·
    exact packedRootChecksrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrllllll : ∀ x : Fin 1, fullRoot (636 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrlllllr : ∀ x : Fin 1, fullRoot (637 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrlllll (x : ℕ) (hl : 636 ≤ x) (hh : x < 638) :
    fullRoot x = true := by
  by_cases cut : x < 637
  ·
    have hh := packedRootChecksrllrllllll (⟨x - 636, by omega⟩ : Fin 1)
    rwa [show 636 + (x - 636) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrlllllr (⟨x - 637, by omega⟩ : Fin 1)
    rwa [show 637 + (x - 637) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrllllrl : ∀ x : Fin 1, fullRoot (638 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrllllrr : ∀ x : Fin 1, fullRoot (639 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrllllr (x : ℕ) (hl : 638 ≤ x) (hh : x < 640) :
    fullRoot x = true := by
  by_cases cut : x < 639
  ·
    have hh := packedRootChecksrllrllllrl (⟨x - 638, by omega⟩ : Fin 1)
    rwa [show 638 + (x - 638) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrllllrr (⟨x - 639, by omega⟩ : Fin 1)
    rwa [show 639 + (x - 639) = x by omega] at hh

theorem packedRootChecksrllrllll (x : ℕ) (hl : 636 ≤ x) (hh : x < 640) :
    fullRoot x = true := by
  by_cases cut : x < 638
  ·
    exact packedRootChecksrllrlllll x hl cut
  ·
    exact packedRootChecksrllrllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrlllrll : ∀ x : Fin 1, fullRoot (640 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrlllrlr : ∀ x : Fin 1, fullRoot (641 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrlllrl (x : ℕ) (hl : 640 ≤ x) (hh : x < 642) :
    fullRoot x = true := by
  by_cases cut : x < 641
  ·
    have hh := packedRootChecksrllrlllrll (⟨x - 640, by omega⟩ : Fin 1)
    rwa [show 640 + (x - 640) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrlllrlr (⟨x - 641, by omega⟩ : Fin 1)
    rwa [show 641 + (x - 641) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrlllrrl : ∀ x : Fin 1, fullRoot (642 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrlllrrr : ∀ x : Fin 1, fullRoot (643 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrlllrr (x : ℕ) (hl : 642 ≤ x) (hh : x < 644) :
    fullRoot x = true := by
  by_cases cut : x < 643
  ·
    have hh := packedRootChecksrllrlllrrl (⟨x - 642, by omega⟩ : Fin 1)
    rwa [show 642 + (x - 642) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrlllrrr (⟨x - 643, by omega⟩ : Fin 1)
    rwa [show 643 + (x - 643) = x by omega] at hh

theorem packedRootChecksrllrlllr (x : ℕ) (hl : 640 ≤ x) (hh : x < 644) :
    fullRoot x = true := by
  by_cases cut : x < 642
  ·
    exact packedRootChecksrllrlllrl x hl cut
  ·
    exact packedRootChecksrllrlllrr x (by omega) hh

theorem packedRootChecksrllrlll (x : ℕ) (hl : 636 ≤ x) (hh : x < 644) :
    fullRoot x = true := by
  by_cases cut : x < 640
  ·
    exact packedRootChecksrllrllll x hl cut
  ·
    exact packedRootChecksrllrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrllrlll : ∀ x : Fin 1, fullRoot (644 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrllrllr : ∀ x : Fin 1, fullRoot (645 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrllrll (x : ℕ) (hl : 644 ≤ x) (hh : x < 646) :
    fullRoot x = true := by
  by_cases cut : x < 645
  ·
    have hh := packedRootChecksrllrllrlll (⟨x - 644, by omega⟩ : Fin 1)
    rwa [show 644 + (x - 644) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrllrllr (⟨x - 645, by omega⟩ : Fin 1)
    rwa [show 645 + (x - 645) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrllrlrl : ∀ x : Fin 1, fullRoot (646 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrllrlrr : ∀ x : Fin 1, fullRoot (647 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrllrlr (x : ℕ) (hl : 646 ≤ x) (hh : x < 648) :
    fullRoot x = true := by
  by_cases cut : x < 647
  ·
    have hh := packedRootChecksrllrllrlrl (⟨x - 646, by omega⟩ : Fin 1)
    rwa [show 646 + (x - 646) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrllrlrr (⟨x - 647, by omega⟩ : Fin 1)
    rwa [show 647 + (x - 647) = x by omega] at hh

theorem packedRootChecksrllrllrl (x : ℕ) (hl : 644 ≤ x) (hh : x < 648) :
    fullRoot x = true := by
  by_cases cut : x < 646
  ·
    exact packedRootChecksrllrllrll x hl cut
  ·
    exact packedRootChecksrllrllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrllrrll : ∀ x : Fin 1, fullRoot (648 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrllrrlr : ∀ x : Fin 1, fullRoot (649 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrllrrl (x : ℕ) (hl : 648 ≤ x) (hh : x < 650) :
    fullRoot x = true := by
  by_cases cut : x < 649
  ·
    have hh := packedRootChecksrllrllrrll (⟨x - 648, by omega⟩ : Fin 1)
    rwa [show 648 + (x - 648) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrllrrlr (⟨x - 649, by omega⟩ : Fin 1)
    rwa [show 649 + (x - 649) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrllrrrl : ∀ x : Fin 1, fullRoot (650 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrllrrrrl : ∀ x : Fin 1, fullRoot (651 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrllrrrrr : ∀ x : Fin 1, fullRoot (652 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrllrrrr (x : ℕ) (hl : 651 ≤ x) (hh : x < 653) :
    fullRoot x = true := by
  by_cases cut : x < 652
  ·
    have hh := packedRootChecksrllrllrrrrl (⟨x - 651, by omega⟩ : Fin 1)
    rwa [show 651 + (x - 651) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrllrrrrr (⟨x - 652, by omega⟩ : Fin 1)
    rwa [show 652 + (x - 652) = x by omega] at hh

theorem packedRootChecksrllrllrrr (x : ℕ) (hl : 650 ≤ x) (hh : x < 653) :
    fullRoot x = true := by
  by_cases cut : x < 651
  ·
    have hh := packedRootChecksrllrllrrrl (⟨x - 650, by omega⟩ : Fin 1)
    rwa [show 650 + (x - 650) = x by omega] at hh
  ·
    exact packedRootChecksrllrllrrrr x (by omega) hh

theorem packedRootChecksrllrllrr (x : ℕ) (hl : 648 ≤ x) (hh : x < 653) :
    fullRoot x = true := by
  by_cases cut : x < 650
  ·
    exact packedRootChecksrllrllrrl x hl cut
  ·
    exact packedRootChecksrllrllrrr x (by omega) hh

theorem packedRootChecksrllrllr (x : ℕ) (hl : 644 ≤ x) (hh : x < 653) :
    fullRoot x = true := by
  by_cases cut : x < 648
  ·
    exact packedRootChecksrllrllrl x hl cut
  ·
    exact packedRootChecksrllrllrr x (by omega) hh

theorem packedRootChecksrllrll (x : ℕ) (hl : 636 ≤ x) (hh : x < 653) :
    fullRoot x = true := by
  by_cases cut : x < 644
  ·
    exact packedRootChecksrllrlll x hl cut
  ·
    exact packedRootChecksrllrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrlrllll : ∀ x : Fin 1, fullRoot (653 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrlrlllr : ∀ x : Fin 1, fullRoot (654 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrlrlll (x : ℕ) (hl : 653 ≤ x) (hh : x < 655) :
    fullRoot x = true := by
  by_cases cut : x < 654
  ·
    have hh := packedRootChecksrllrlrllll (⟨x - 653, by omega⟩ : Fin 1)
    rwa [show 653 + (x - 653) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrlrlllr (⟨x - 654, by omega⟩ : Fin 1)
    rwa [show 654 + (x - 654) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrlrllrl : ∀ x : Fin 1, fullRoot (655 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrlrllrr : ∀ x : Fin 1, fullRoot (656 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrlrllr (x : ℕ) (hl : 655 ≤ x) (hh : x < 657) :
    fullRoot x = true := by
  by_cases cut : x < 656
  ·
    have hh := packedRootChecksrllrlrllrl (⟨x - 655, by omega⟩ : Fin 1)
    rwa [show 655 + (x - 655) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrlrllrr (⟨x - 656, by omega⟩ : Fin 1)
    rwa [show 656 + (x - 656) = x by omega] at hh

theorem packedRootChecksrllrlrll (x : ℕ) (hl : 653 ≤ x) (hh : x < 657) :
    fullRoot x = true := by
  by_cases cut : x < 655
  ·
    exact packedRootChecksrllrlrlll x hl cut
  ·
    exact packedRootChecksrllrlrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrlrlrll : ∀ x : Fin 1, fullRoot (657 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrlrlrlr : ∀ x : Fin 1, fullRoot (658 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrlrlrl (x : ℕ) (hl : 657 ≤ x) (hh : x < 659) :
    fullRoot x = true := by
  by_cases cut : x < 658
  ·
    have hh := packedRootChecksrllrlrlrll (⟨x - 657, by omega⟩ : Fin 1)
    rwa [show 657 + (x - 657) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrlrlrlr (⟨x - 658, by omega⟩ : Fin 1)
    rwa [show 658 + (x - 658) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrlrlrrl : ∀ x : Fin 1, fullRoot (659 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrlrlrrrl : ∀ x : Fin 1, fullRoot (660 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrlrlrrrr : ∀ x : Fin 1, fullRoot (661 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrlrlrrr (x : ℕ) (hl : 660 ≤ x) (hh : x < 662) :
    fullRoot x = true := by
  by_cases cut : x < 661
  ·
    have hh := packedRootChecksrllrlrlrrrl (⟨x - 660, by omega⟩ : Fin 1)
    rwa [show 660 + (x - 660) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrlrlrrrr (⟨x - 661, by omega⟩ : Fin 1)
    rwa [show 661 + (x - 661) = x by omega] at hh

theorem packedRootChecksrllrlrlrr (x : ℕ) (hl : 659 ≤ x) (hh : x < 662) :
    fullRoot x = true := by
  by_cases cut : x < 660
  ·
    have hh := packedRootChecksrllrlrlrrl (⟨x - 659, by omega⟩ : Fin 1)
    rwa [show 659 + (x - 659) = x by omega] at hh
  ·
    exact packedRootChecksrllrlrlrrr x (by omega) hh

theorem packedRootChecksrllrlrlr (x : ℕ) (hl : 657 ≤ x) (hh : x < 662) :
    fullRoot x = true := by
  by_cases cut : x < 659
  ·
    exact packedRootChecksrllrlrlrl x hl cut
  ·
    exact packedRootChecksrllrlrlrr x (by omega) hh

theorem packedRootChecksrllrlrl (x : ℕ) (hl : 653 ≤ x) (hh : x < 662) :
    fullRoot x = true := by
  by_cases cut : x < 657
  ·
    exact packedRootChecksrllrlrll x hl cut
  ·
    exact packedRootChecksrllrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrlrrlll : ∀ x : Fin 1, fullRoot (662 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrlrrllr : ∀ x : Fin 1, fullRoot (663 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrlrrll (x : ℕ) (hl : 662 ≤ x) (hh : x < 664) :
    fullRoot x = true := by
  by_cases cut : x < 663
  ·
    have hh := packedRootChecksrllrlrrlll (⟨x - 662, by omega⟩ : Fin 1)
    rwa [show 662 + (x - 662) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrlrrllr (⟨x - 663, by omega⟩ : Fin 1)
    rwa [show 663 + (x - 663) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrlrrlrl : ∀ x : Fin 1, fullRoot (664 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrlrrlrr : ∀ x : Fin 1, fullRoot (665 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrlrrlr (x : ℕ) (hl : 664 ≤ x) (hh : x < 666) :
    fullRoot x = true := by
  by_cases cut : x < 665
  ·
    have hh := packedRootChecksrllrlrrlrl (⟨x - 664, by omega⟩ : Fin 1)
    rwa [show 664 + (x - 664) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrlrrlrr (⟨x - 665, by omega⟩ : Fin 1)
    rwa [show 665 + (x - 665) = x by omega] at hh

theorem packedRootChecksrllrlrrl (x : ℕ) (hl : 662 ≤ x) (hh : x < 666) :
    fullRoot x = true := by
  by_cases cut : x < 664
  ·
    exact packedRootChecksrllrlrrll x hl cut
  ·
    exact packedRootChecksrllrlrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrlrrrll : ∀ x : Fin 1, fullRoot (666 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrlrrrlr : ∀ x : Fin 1, fullRoot (667 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrlrrrl (x : ℕ) (hl : 666 ≤ x) (hh : x < 668) :
    fullRoot x = true := by
  by_cases cut : x < 667
  ·
    have hh := packedRootChecksrllrlrrrll (⟨x - 666, by omega⟩ : Fin 1)
    rwa [show 666 + (x - 666) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrlrrrlr (⟨x - 667, by omega⟩ : Fin 1)
    rwa [show 667 + (x - 667) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrlrrrrl : ∀ x : Fin 1, fullRoot (668 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrlrrrrrl : ∀ x : Fin 1, fullRoot (669 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrlrrrrrr : ∀ x : Fin 1, fullRoot (670 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrlrrrrr (x : ℕ) (hl : 669 ≤ x) (hh : x < 671) :
    fullRoot x = true := by
  by_cases cut : x < 670
  ·
    have hh := packedRootChecksrllrlrrrrrl (⟨x - 669, by omega⟩ : Fin 1)
    rwa [show 669 + (x - 669) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrlrrrrrr (⟨x - 670, by omega⟩ : Fin 1)
    rwa [show 670 + (x - 670) = x by omega] at hh

theorem packedRootChecksrllrlrrrr (x : ℕ) (hl : 668 ≤ x) (hh : x < 671) :
    fullRoot x = true := by
  by_cases cut : x < 669
  ·
    have hh := packedRootChecksrllrlrrrrl (⟨x - 668, by omega⟩ : Fin 1)
    rwa [show 668 + (x - 668) = x by omega] at hh
  ·
    exact packedRootChecksrllrlrrrrr x (by omega) hh

theorem packedRootChecksrllrlrrr (x : ℕ) (hl : 666 ≤ x) (hh : x < 671) :
    fullRoot x = true := by
  by_cases cut : x < 668
  ·
    exact packedRootChecksrllrlrrrl x hl cut
  ·
    exact packedRootChecksrllrlrrrr x (by omega) hh

theorem packedRootChecksrllrlrr (x : ℕ) (hl : 662 ≤ x) (hh : x < 671) :
    fullRoot x = true := by
  by_cases cut : x < 666
  ·
    exact packedRootChecksrllrlrrl x hl cut
  ·
    exact packedRootChecksrllrlrrr x (by omega) hh

theorem packedRootChecksrllrlr (x : ℕ) (hl : 653 ≤ x) (hh : x < 671) :
    fullRoot x = true := by
  by_cases cut : x < 662
  ·
    exact packedRootChecksrllrlrl x hl cut
  ·
    exact packedRootChecksrllrlrr x (by omega) hh

theorem packedRootChecksrllrl (x : ℕ) (hl : 636 ≤ x) (hh : x < 671) :
    fullRoot x = true := by
  by_cases cut : x < 653
  ·
    exact packedRootChecksrllrll x hl cut
  ·
    exact packedRootChecksrllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrlllll : ∀ x : Fin 1, fullRoot (671 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrllllr : ∀ x : Fin 1, fullRoot (672 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrrllll (x : ℕ) (hl : 671 ≤ x) (hh : x < 673) :
    fullRoot x = true := by
  by_cases cut : x < 672
  ·
    have hh := packedRootChecksrllrrlllll (⟨x - 671, by omega⟩ : Fin 1)
    rwa [show 671 + (x - 671) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrrllllr (⟨x - 672, by omega⟩ : Fin 1)
    rwa [show 672 + (x - 672) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrlllrl : ∀ x : Fin 1, fullRoot (673 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrlllrr : ∀ x : Fin 1, fullRoot (674 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrrlllr (x : ℕ) (hl : 673 ≤ x) (hh : x < 675) :
    fullRoot x = true := by
  by_cases cut : x < 674
  ·
    have hh := packedRootChecksrllrrlllrl (⟨x - 673, by omega⟩ : Fin 1)
    rwa [show 673 + (x - 673) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrrlllrr (⟨x - 674, by omega⟩ : Fin 1)
    rwa [show 674 + (x - 674) = x by omega] at hh

theorem packedRootChecksrllrrlll (x : ℕ) (hl : 671 ≤ x) (hh : x < 675) :
    fullRoot x = true := by
  by_cases cut : x < 673
  ·
    exact packedRootChecksrllrrllll x hl cut
  ·
    exact packedRootChecksrllrrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrllrll : ∀ x : Fin 1, fullRoot (675 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrllrlr : ∀ x : Fin 1, fullRoot (676 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrrllrl (x : ℕ) (hl : 675 ≤ x) (hh : x < 677) :
    fullRoot x = true := by
  by_cases cut : x < 676
  ·
    have hh := packedRootChecksrllrrllrll (⟨x - 675, by omega⟩ : Fin 1)
    rwa [show 675 + (x - 675) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrrllrlr (⟨x - 676, by omega⟩ : Fin 1)
    rwa [show 676 + (x - 676) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrllrrl : ∀ x : Fin 1, fullRoot (677 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrllrrrl : ∀ x : Fin 1, fullRoot (678 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrllrrrr : ∀ x : Fin 1, fullRoot (679 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrrllrrr (x : ℕ) (hl : 678 ≤ x) (hh : x < 680) :
    fullRoot x = true := by
  by_cases cut : x < 679
  ·
    have hh := packedRootChecksrllrrllrrrl (⟨x - 678, by omega⟩ : Fin 1)
    rwa [show 678 + (x - 678) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrrllrrrr (⟨x - 679, by omega⟩ : Fin 1)
    rwa [show 679 + (x - 679) = x by omega] at hh

theorem packedRootChecksrllrrllrr (x : ℕ) (hl : 677 ≤ x) (hh : x < 680) :
    fullRoot x = true := by
  by_cases cut : x < 678
  ·
    have hh := packedRootChecksrllrrllrrl (⟨x - 677, by omega⟩ : Fin 1)
    rwa [show 677 + (x - 677) = x by omega] at hh
  ·
    exact packedRootChecksrllrrllrrr x (by omega) hh

theorem packedRootChecksrllrrllr (x : ℕ) (hl : 675 ≤ x) (hh : x < 680) :
    fullRoot x = true := by
  by_cases cut : x < 677
  ·
    exact packedRootChecksrllrrllrl x hl cut
  ·
    exact packedRootChecksrllrrllrr x (by omega) hh

theorem packedRootChecksrllrrll (x : ℕ) (hl : 671 ≤ x) (hh : x < 680) :
    fullRoot x = true := by
  by_cases cut : x < 675
  ·
    exact packedRootChecksrllrrlll x hl cut
  ·
    exact packedRootChecksrllrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrlrlll : ∀ x : Fin 1, fullRoot (680 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrlrllr : ∀ x : Fin 1, fullRoot (681 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrrlrll (x : ℕ) (hl : 680 ≤ x) (hh : x < 682) :
    fullRoot x = true := by
  by_cases cut : x < 681
  ·
    have hh := packedRootChecksrllrrlrlll (⟨x - 680, by omega⟩ : Fin 1)
    rwa [show 680 + (x - 680) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrrlrllr (⟨x - 681, by omega⟩ : Fin 1)
    rwa [show 681 + (x - 681) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrlrlrl : ∀ x : Fin 1, fullRoot (682 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrlrlrr : ∀ x : Fin 1, fullRoot (683 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrrlrlr (x : ℕ) (hl : 682 ≤ x) (hh : x < 684) :
    fullRoot x = true := by
  by_cases cut : x < 683
  ·
    have hh := packedRootChecksrllrrlrlrl (⟨x - 682, by omega⟩ : Fin 1)
    rwa [show 682 + (x - 682) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrrlrlrr (⟨x - 683, by omega⟩ : Fin 1)
    rwa [show 683 + (x - 683) = x by omega] at hh

theorem packedRootChecksrllrrlrl (x : ℕ) (hl : 680 ≤ x) (hh : x < 684) :
    fullRoot x = true := by
  by_cases cut : x < 682
  ·
    exact packedRootChecksrllrrlrll x hl cut
  ·
    exact packedRootChecksrllrrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrlrrll : ∀ x : Fin 1, fullRoot (684 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrlrrlr : ∀ x : Fin 1, fullRoot (685 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrrlrrl (x : ℕ) (hl : 684 ≤ x) (hh : x < 686) :
    fullRoot x = true := by
  by_cases cut : x < 685
  ·
    have hh := packedRootChecksrllrrlrrll (⟨x - 684, by omega⟩ : Fin 1)
    rwa [show 684 + (x - 684) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrrlrrlr (⟨x - 685, by omega⟩ : Fin 1)
    rwa [show 685 + (x - 685) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrlrrrl : ∀ x : Fin 1, fullRoot (686 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrlrrrrl : ∀ x : Fin 1, fullRoot (687 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrlrrrrr : ∀ x : Fin 1, fullRoot (688 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrrlrrrr (x : ℕ) (hl : 687 ≤ x) (hh : x < 689) :
    fullRoot x = true := by
  by_cases cut : x < 688
  ·
    have hh := packedRootChecksrllrrlrrrrl (⟨x - 687, by omega⟩ : Fin 1)
    rwa [show 687 + (x - 687) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrrlrrrrr (⟨x - 688, by omega⟩ : Fin 1)
    rwa [show 688 + (x - 688) = x by omega] at hh

theorem packedRootChecksrllrrlrrr (x : ℕ) (hl : 686 ≤ x) (hh : x < 689) :
    fullRoot x = true := by
  by_cases cut : x < 687
  ·
    have hh := packedRootChecksrllrrlrrrl (⟨x - 686, by omega⟩ : Fin 1)
    rwa [show 686 + (x - 686) = x by omega] at hh
  ·
    exact packedRootChecksrllrrlrrrr x (by omega) hh

theorem packedRootChecksrllrrlrr (x : ℕ) (hl : 684 ≤ x) (hh : x < 689) :
    fullRoot x = true := by
  by_cases cut : x < 686
  ·
    exact packedRootChecksrllrrlrrl x hl cut
  ·
    exact packedRootChecksrllrrlrrr x (by omega) hh

theorem packedRootChecksrllrrlr (x : ℕ) (hl : 680 ≤ x) (hh : x < 689) :
    fullRoot x = true := by
  by_cases cut : x < 684
  ·
    exact packedRootChecksrllrrlrl x hl cut
  ·
    exact packedRootChecksrllrrlrr x (by omega) hh

theorem packedRootChecksrllrrl (x : ℕ) (hl : 671 ≤ x) (hh : x < 689) :
    fullRoot x = true := by
  by_cases cut : x < 680
  ·
    exact packedRootChecksrllrrll x hl cut
  ·
    exact packedRootChecksrllrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrrllll : ∀ x : Fin 1, fullRoot (689 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrrlllr : ∀ x : Fin 1, fullRoot (690 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrrrlll (x : ℕ) (hl : 689 ≤ x) (hh : x < 691) :
    fullRoot x = true := by
  by_cases cut : x < 690
  ·
    have hh := packedRootChecksrllrrrllll (⟨x - 689, by omega⟩ : Fin 1)
    rwa [show 689 + (x - 689) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrrrlllr (⟨x - 690, by omega⟩ : Fin 1)
    rwa [show 690 + (x - 690) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrrllrl : ∀ x : Fin 1, fullRoot (691 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrrllrr : ∀ x : Fin 1, fullRoot (692 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrrrllr (x : ℕ) (hl : 691 ≤ x) (hh : x < 693) :
    fullRoot x = true := by
  by_cases cut : x < 692
  ·
    have hh := packedRootChecksrllrrrllrl (⟨x - 691, by omega⟩ : Fin 1)
    rwa [show 691 + (x - 691) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrrrllrr (⟨x - 692, by omega⟩ : Fin 1)
    rwa [show 692 + (x - 692) = x by omega] at hh

theorem packedRootChecksrllrrrll (x : ℕ) (hl : 689 ≤ x) (hh : x < 693) :
    fullRoot x = true := by
  by_cases cut : x < 691
  ·
    exact packedRootChecksrllrrrlll x hl cut
  ·
    exact packedRootChecksrllrrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrrlrll : ∀ x : Fin 1, fullRoot (693 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrrlrlr : ∀ x : Fin 1, fullRoot (694 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrrrlrl (x : ℕ) (hl : 693 ≤ x) (hh : x < 695) :
    fullRoot x = true := by
  by_cases cut : x < 694
  ·
    have hh := packedRootChecksrllrrrlrll (⟨x - 693, by omega⟩ : Fin 1)
    rwa [show 693 + (x - 693) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrrrlrlr (⟨x - 694, by omega⟩ : Fin 1)
    rwa [show 694 + (x - 694) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrrlrrl : ∀ x : Fin 1, fullRoot (695 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrrlrrrl : ∀ x : Fin 1, fullRoot (696 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrrlrrrr : ∀ x : Fin 1, fullRoot (697 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrrrlrrr (x : ℕ) (hl : 696 ≤ x) (hh : x < 698) :
    fullRoot x = true := by
  by_cases cut : x < 697
  ·
    have hh := packedRootChecksrllrrrlrrrl (⟨x - 696, by omega⟩ : Fin 1)
    rwa [show 696 + (x - 696) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrrrlrrrr (⟨x - 697, by omega⟩ : Fin 1)
    rwa [show 697 + (x - 697) = x by omega] at hh

theorem packedRootChecksrllrrrlrr (x : ℕ) (hl : 695 ≤ x) (hh : x < 698) :
    fullRoot x = true := by
  by_cases cut : x < 696
  ·
    have hh := packedRootChecksrllrrrlrrl (⟨x - 695, by omega⟩ : Fin 1)
    rwa [show 695 + (x - 695) = x by omega] at hh
  ·
    exact packedRootChecksrllrrrlrrr x (by omega) hh

theorem packedRootChecksrllrrrlr (x : ℕ) (hl : 693 ≤ x) (hh : x < 698) :
    fullRoot x = true := by
  by_cases cut : x < 695
  ·
    exact packedRootChecksrllrrrlrl x hl cut
  ·
    exact packedRootChecksrllrrrlrr x (by omega) hh

end JR13
