import Conjectures.TriangleLogSaving.Jr13.G279Jr13GeometryAndDisjointDataPart02

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrrrlrr : ∀ x : Fin 5, checkGeometry (541 + x.val) = true := by
  decide +kernel

theorem geometryCheckslrrrrlr (x : ℕ) (hl : 537 ≤ x) (hh : x < 546) :
    checkGeometry x = true := by
  by_cases cut : x < 541
  ·
    have hh := geometryCheckslrrrrlrl (⟨x - 537, by omega⟩ : Fin 4)
    rwa [show 537 + (x - 537) = x by omega] at hh
  ·
    have hh := geometryCheckslrrrrlrr (⟨x - 541, by omega⟩ : Fin 5)
    rwa [show 541 + (x - 541) = x by omega] at hh

theorem geometryCheckslrrrrl (x : ℕ) (hl : 528 ≤ x) (hh : x < 546) :
    checkGeometry x = true := by
  by_cases cut : x < 537
  ·
    exact geometryCheckslrrrrll x hl cut
  ·
    exact geometryCheckslrrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrrrrll : ∀ x : Fin 4, checkGeometry (546 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrrrrlr : ∀ x : Fin 5, checkGeometry (550 + x.val) = true := by
  decide +kernel

theorem geometryCheckslrrrrrl (x : ℕ) (hl : 546 ≤ x) (hh : x < 555) :
    checkGeometry x = true := by
  by_cases cut : x < 550
  ·
    have hh := geometryCheckslrrrrrll (⟨x - 546, by omega⟩ : Fin 4)
    rwa [show 546 + (x - 546) = x by omega] at hh
  ·
    have hh := geometryCheckslrrrrrlr (⟨x - 550, by omega⟩ : Fin 5)
    rwa [show 550 + (x - 550) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrrrrrl : ∀ x : Fin 4, checkGeometry (555 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryCheckslrrrrrrr : ∀ x : Fin 5, checkGeometry (559 + x.val) = true := by
  decide +kernel

theorem geometryCheckslrrrrrr (x : ℕ) (hl : 555 ≤ x) (hh : x < 564) :
    checkGeometry x = true := by
  by_cases cut : x < 559
  ·
    have hh := geometryCheckslrrrrrrl (⟨x - 555, by omega⟩ : Fin 4)
    rwa [show 555 + (x - 555) = x by omega] at hh
  ·
    have hh := geometryCheckslrrrrrrr (⟨x - 559, by omega⟩ : Fin 5)
    rwa [show 559 + (x - 559) = x by omega] at hh

theorem geometryCheckslrrrrr (x : ℕ) (hl : 546 ≤ x) (hh : x < 564) :
    checkGeometry x = true := by
  by_cases cut : x < 555
  ·
    exact geometryCheckslrrrrrl x hl cut
  ·
    exact geometryCheckslrrrrrr x (by omega) hh

theorem geometryCheckslrrrr (x : ℕ) (hl : 528 ≤ x) (hh : x < 564) :
    checkGeometry x = true := by
  by_cases cut : x < 546
  ·
    exact geometryCheckslrrrrl x hl cut
  ·
    exact geometryCheckslrrrrr x (by omega) hh

theorem geometryCheckslrrr (x : ℕ) (hl : 493 ≤ x) (hh : x < 564) :
    checkGeometry x = true := by
  by_cases cut : x < 528
  ·
    exact geometryCheckslrrrl x hl cut
  ·
    exact geometryCheckslrrrr x (by omega) hh

theorem geometryCheckslrr (x : ℕ) (hl : 423 ≤ x) (hh : x < 564) :
    checkGeometry x = true := by
  by_cases cut : x < 493
  ·
    exact geometryCheckslrrl x hl cut
  ·
    exact geometryCheckslrrr x (by omega) hh

theorem geometryCheckslr (x : ℕ) (hl : 282 ≤ x) (hh : x < 564) :
    checkGeometry x = true := by
  by_cases cut : x < 423
  ·
    exact geometryCheckslrl x hl cut
  ·
    exact geometryCheckslrr x (by omega) hh

theorem geometryChecksl (x : ℕ) (hl : 0 ≤ x) (hh : x < 564) :
    checkGeometry x = true := by
  by_cases cut : x < 282
  ·
    exact geometryChecksll x hl cut
  ·
    exact geometryCheckslr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrllllll : ∀ x : Fin 8, checkGeometry (564 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlllllrl : ∀ x : Fin 4, checkGeometry (572 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlllllrr : ∀ x : Fin 5, checkGeometry (576 + x.val) = true := by
  decide +kernel

theorem geometryChecksrlllllr (x : ℕ) (hl : 572 ≤ x) (hh : x < 581) :
    checkGeometry x = true := by
  by_cases cut : x < 576
  ·
    have hh := geometryChecksrlllllrl (⟨x - 572, by omega⟩ : Fin 4)
    rwa [show 572 + (x - 572) = x by omega] at hh
  ·
    have hh := geometryChecksrlllllrr (⟨x - 576, by omega⟩ : Fin 5)
    rwa [show 576 + (x - 576) = x by omega] at hh

theorem geometryChecksrlllll (x : ℕ) (hl : 564 ≤ x) (hh : x < 581) :
    checkGeometry x = true := by
  by_cases cut : x < 572
  ·
    have hh := geometryChecksrllllll (⟨x - 564, by omega⟩ : Fin 8)
    rwa [show 564 + (x - 564) = x by omega] at hh
  ·
    exact geometryChecksrlllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrllllrll : ∀ x : Fin 4, checkGeometry (581 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrllllrlr : ∀ x : Fin 5, checkGeometry (585 + x.val) = true := by
  decide +kernel

theorem geometryChecksrllllrl (x : ℕ) (hl : 581 ≤ x) (hh : x < 590) :
    checkGeometry x = true := by
  by_cases cut : x < 585
  ·
    have hh := geometryChecksrllllrll (⟨x - 581, by omega⟩ : Fin 4)
    rwa [show 581 + (x - 581) = x by omega] at hh
  ·
    have hh := geometryChecksrllllrlr (⟨x - 585, by omega⟩ : Fin 5)
    rwa [show 585 + (x - 585) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrllllrrl : ∀ x : Fin 4, checkGeometry (590 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrllllrrr : ∀ x : Fin 5, checkGeometry (594 + x.val) = true := by
  decide +kernel

theorem geometryChecksrllllrr (x : ℕ) (hl : 590 ≤ x) (hh : x < 599) :
    checkGeometry x = true := by
  by_cases cut : x < 594
  ·
    have hh := geometryChecksrllllrrl (⟨x - 590, by omega⟩ : Fin 4)
    rwa [show 590 + (x - 590) = x by omega] at hh
  ·
    have hh := geometryChecksrllllrrr (⟨x - 594, by omega⟩ : Fin 5)
    rwa [show 594 + (x - 594) = x by omega] at hh

theorem geometryChecksrllllr (x : ℕ) (hl : 581 ≤ x) (hh : x < 599) :
    checkGeometry x = true := by
  by_cases cut : x < 590
  ·
    exact geometryChecksrllllrl x hl cut
  ·
    exact geometryChecksrllllrr x (by omega) hh

theorem geometryChecksrllll (x : ℕ) (hl : 564 ≤ x) (hh : x < 599) :
    checkGeometry x = true := by
  by_cases cut : x < 581
  ·
    exact geometryChecksrlllll x hl cut
  ·
    exact geometryChecksrllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlllrll : ∀ x : Fin 8, checkGeometry (599 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlllrlrl : ∀ x : Fin 4, checkGeometry (607 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlllrlrr : ∀ x : Fin 5, checkGeometry (611 + x.val) = true := by
  decide +kernel

theorem geometryChecksrlllrlr (x : ℕ) (hl : 607 ≤ x) (hh : x < 616) :
    checkGeometry x = true := by
  by_cases cut : x < 611
  ·
    have hh := geometryChecksrlllrlrl (⟨x - 607, by omega⟩ : Fin 4)
    rwa [show 607 + (x - 607) = x by omega] at hh
  ·
    have hh := geometryChecksrlllrlrr (⟨x - 611, by omega⟩ : Fin 5)
    rwa [show 611 + (x - 611) = x by omega] at hh

theorem geometryChecksrlllrl (x : ℕ) (hl : 599 ≤ x) (hh : x < 616) :
    checkGeometry x = true := by
  by_cases cut : x < 607
  ·
    have hh := geometryChecksrlllrll (⟨x - 599, by omega⟩ : Fin 8)
    rwa [show 599 + (x - 599) = x by omega] at hh
  ·
    exact geometryChecksrlllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlllrrll : ∀ x : Fin 4, checkGeometry (616 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlllrrlr : ∀ x : Fin 5, checkGeometry (620 + x.val) = true := by
  decide +kernel

theorem geometryChecksrlllrrl (x : ℕ) (hl : 616 ≤ x) (hh : x < 625) :
    checkGeometry x = true := by
  by_cases cut : x < 620
  ·
    have hh := geometryChecksrlllrrll (⟨x - 616, by omega⟩ : Fin 4)
    rwa [show 616 + (x - 616) = x by omega] at hh
  ·
    have hh := geometryChecksrlllrrlr (⟨x - 620, by omega⟩ : Fin 5)
    rwa [show 620 + (x - 620) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlllrrrl : ∀ x : Fin 4, checkGeometry (625 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrlllrrrr : ∀ x : Fin 5, checkGeometry (629 + x.val) = true := by
  decide +kernel

theorem geometryChecksrlllrrr (x : ℕ) (hl : 625 ≤ x) (hh : x < 634) :
    checkGeometry x = true := by
  by_cases cut : x < 629
  ·
    have hh := geometryChecksrlllrrrl (⟨x - 625, by omega⟩ : Fin 4)
    rwa [show 625 + (x - 625) = x by omega] at hh
  ·
    have hh := geometryChecksrlllrrrr (⟨x - 629, by omega⟩ : Fin 5)
    rwa [show 629 + (x - 629) = x by omega] at hh

theorem geometryChecksrlllrr (x : ℕ) (hl : 616 ≤ x) (hh : x < 634) :
    checkGeometry x = true := by
  by_cases cut : x < 625
  ·
    exact geometryChecksrlllrrl x hl cut
  ·
    exact geometryChecksrlllrrr x (by omega) hh

theorem geometryChecksrlllr (x : ℕ) (hl : 599 ≤ x) (hh : x < 634) :
    checkGeometry x = true := by
  by_cases cut : x < 616
  ·
    exact geometryChecksrlllrl x hl cut
  ·
    exact geometryChecksrlllrr x (by omega) hh

theorem geometryChecksrlll (x : ℕ) (hl : 564 ≤ x) (hh : x < 634) :
    checkGeometry x = true := by
  by_cases cut : x < 599
  ·
    exact geometryChecksrllll x hl cut
  ·
    exact geometryChecksrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrllrlll : ∀ x : Fin 8, checkGeometry (634 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrllrllrl : ∀ x : Fin 4, checkGeometry (642 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrllrllrr : ∀ x : Fin 5, checkGeometry (646 + x.val) = true := by
  decide +kernel

theorem geometryChecksrllrllr (x : ℕ) (hl : 642 ≤ x) (hh : x < 651) :
    checkGeometry x = true := by
  by_cases cut : x < 646
  ·
    have hh := geometryChecksrllrllrl (⟨x - 642, by omega⟩ : Fin 4)
    rwa [show 642 + (x - 642) = x by omega] at hh
  ·
    have hh := geometryChecksrllrllrr (⟨x - 646, by omega⟩ : Fin 5)
    rwa [show 646 + (x - 646) = x by omega] at hh

theorem geometryChecksrllrll (x : ℕ) (hl : 634 ≤ x) (hh : x < 651) :
    checkGeometry x = true := by
  by_cases cut : x < 642
  ·
    have hh := geometryChecksrllrlll (⟨x - 634, by omega⟩ : Fin 8)
    rwa [show 634 + (x - 634) = x by omega] at hh
  ·
    exact geometryChecksrllrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrllrlrll : ∀ x : Fin 4, checkGeometry (651 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrllrlrlr : ∀ x : Fin 5, checkGeometry (655 + x.val) = true := by
  decide +kernel

theorem geometryChecksrllrlrl (x : ℕ) (hl : 651 ≤ x) (hh : x < 660) :
    checkGeometry x = true := by
  by_cases cut : x < 655
  ·
    have hh := geometryChecksrllrlrll (⟨x - 651, by omega⟩ : Fin 4)
    rwa [show 651 + (x - 651) = x by omega] at hh
  ·
    have hh := geometryChecksrllrlrlr (⟨x - 655, by omega⟩ : Fin 5)
    rwa [show 655 + (x - 655) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrllrlrrl : ∀ x : Fin 4, checkGeometry (660 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrllrlrrr : ∀ x : Fin 5, checkGeometry (664 + x.val) = true := by
  decide +kernel

theorem geometryChecksrllrlrr (x : ℕ) (hl : 660 ≤ x) (hh : x < 669) :
    checkGeometry x = true := by
  by_cases cut : x < 664
  ·
    have hh := geometryChecksrllrlrrl (⟨x - 660, by omega⟩ : Fin 4)
    rwa [show 660 + (x - 660) = x by omega] at hh
  ·
    have hh := geometryChecksrllrlrrr (⟨x - 664, by omega⟩ : Fin 5)
    rwa [show 664 + (x - 664) = x by omega] at hh

theorem geometryChecksrllrlr (x : ℕ) (hl : 651 ≤ x) (hh : x < 669) :
    checkGeometry x = true := by
  by_cases cut : x < 660
  ·
    exact geometryChecksrllrlrl x hl cut
  ·
    exact geometryChecksrllrlrr x (by omega) hh

theorem geometryChecksrllrl (x : ℕ) (hl : 634 ≤ x) (hh : x < 669) :
    checkGeometry x = true := by
  by_cases cut : x < 651
  ·
    exact geometryChecksrllrll x hl cut
  ·
    exact geometryChecksrllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrllrrlll : ∀ x : Fin 4, checkGeometry (669 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrllrrllr : ∀ x : Fin 5, checkGeometry (673 + x.val) = true := by
  decide +kernel

theorem geometryChecksrllrrll (x : ℕ) (hl : 669 ≤ x) (hh : x < 678) :
    checkGeometry x = true := by
  by_cases cut : x < 673
  ·
    have hh := geometryChecksrllrrlll (⟨x - 669, by omega⟩ : Fin 4)
    rwa [show 669 + (x - 669) = x by omega] at hh
  ·
    have hh := geometryChecksrllrrllr (⟨x - 673, by omega⟩ : Fin 5)
    rwa [show 673 + (x - 673) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrllrrlrl : ∀ x : Fin 4, checkGeometry (678 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrllrrlrr : ∀ x : Fin 5, checkGeometry (682 + x.val) = true := by
  decide +kernel

theorem geometryChecksrllrrlr (x : ℕ) (hl : 678 ≤ x) (hh : x < 687) :
    checkGeometry x = true := by
  by_cases cut : x < 682
  ·
    have hh := geometryChecksrllrrlrl (⟨x - 678, by omega⟩ : Fin 4)
    rwa [show 678 + (x - 678) = x by omega] at hh
  ·
    have hh := geometryChecksrllrrlrr (⟨x - 682, by omega⟩ : Fin 5)
    rwa [show 682 + (x - 682) = x by omega] at hh

theorem geometryChecksrllrrl (x : ℕ) (hl : 669 ≤ x) (hh : x < 687) :
    checkGeometry x = true := by
  by_cases cut : x < 678
  ·
    exact geometryChecksrllrrll x hl cut
  ·
    exact geometryChecksrllrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrllrrrll : ∀ x : Fin 4, checkGeometry (687 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrllrrrlr : ∀ x : Fin 5, checkGeometry (691 + x.val) = true := by
  decide +kernel

theorem geometryChecksrllrrrl (x : ℕ) (hl : 687 ≤ x) (hh : x < 696) :
    checkGeometry x = true := by
  by_cases cut : x < 691
  ·
    have hh := geometryChecksrllrrrll (⟨x - 687, by omega⟩ : Fin 4)
    rwa [show 687 + (x - 687) = x by omega] at hh
  ·
    have hh := geometryChecksrllrrrlr (⟨x - 691, by omega⟩ : Fin 5)
    rwa [show 691 + (x - 691) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem geometryChecksrllrrrrl : ∀ x : Fin 4, checkGeometry (696 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem geometryChecksrllrrrrr : ∀ x : Fin 5, checkGeometry (700 + x.val) = true := by
  decide +kernel

theorem geometryChecksrllrrrr (x : ℕ) (hl : 696 ≤ x) (hh : x < 705) :
    checkGeometry x = true := by
  by_cases cut : x < 700
  ·
    have hh := geometryChecksrllrrrrl (⟨x - 696, by omega⟩ : Fin 4)
    rwa [show 696 + (x - 696) = x by omega] at hh
  ·
    have hh := geometryChecksrllrrrrr (⟨x - 700, by omega⟩ : Fin 5)
    rwa [show 700 + (x - 700) = x by omega] at hh

theorem geometryChecksrllrrr (x : ℕ) (hl : 687 ≤ x) (hh : x < 705) :
    checkGeometry x = true := by
  by_cases cut : x < 696
  ·
    exact geometryChecksrllrrrl x hl cut
  ·
    exact geometryChecksrllrrrr x (by omega) hh

theorem geometryChecksrllrr (x : ℕ) (hl : 669 ≤ x) (hh : x < 705) :
    checkGeometry x = true := by
  by_cases cut : x < 687
  ·
    exact geometryChecksrllrrl x hl cut
  ·
    exact geometryChecksrllrrr x (by omega) hh

theorem geometryChecksrllr (x : ℕ) (hl : 634 ≤ x) (hh : x < 705) :
    checkGeometry x = true := by
  by_cases cut : x < 669
  ·
    exact geometryChecksrllrl x hl cut
  ·
    exact geometryChecksrllrr x (by omega) hh

theorem geometryChecksrll (x : ℕ) (hl : 564 ≤ x) (hh : x < 705) :
    checkGeometry x = true := by
  by_cases cut : x < 634
  ·
    exact geometryChecksrlll x hl cut
  ·
    exact geometryChecksrllr x (by omega) hh

end JR13
