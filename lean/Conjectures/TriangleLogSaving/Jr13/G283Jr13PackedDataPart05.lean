import Conjectures.TriangleLogSaving.Jr13.G283Jr13PackedDataPart04

namespace JR13
open Finset

theorem packedRootChecksrllrrrl (x : ℕ) (hl : 689 ≤ x) (hh : x < 698) :
    fullRoot x = true := by
  by_cases cut : x < 693
  ·
    exact packedRootChecksrllrrrll x hl cut
  ·
    exact packedRootChecksrllrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrrrlll : ∀ x : Fin 1, fullRoot (698 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrrrllr : ∀ x : Fin 1, fullRoot (699 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrllrrrrll (x : ℕ) (hl : 698 ≤ x) (hh : x < 700) :
    fullRoot x = true := by
  by_cases cut : x < 699
  ·
    have hh := packedRootChecksrllrrrrlll (⟨x - 698, by omega⟩ : Fin 1)
    rwa [show 698 + (x - 698) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrrrrllr (⟨x - 699, by omega⟩ : Fin 1)
    rwa [show 699 + (x - 699) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrrrlrl : ∀ x : Fin 1, fullRoot (700 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot700

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrrrlrr : ∀ x : Fin 1, fullRoot (701 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot701

theorem packedRootChecksrllrrrrlr (x : ℕ) (hl : 700 ≤ x) (hh : x < 702) :
    fullRoot x = true := by
  by_cases cut : x < 701
  ·
    have hh := packedRootChecksrllrrrrlrl (⟨x - 700, by omega⟩ : Fin 1)
    rwa [show 700 + (x - 700) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrrrrlrr (⟨x - 701, by omega⟩ : Fin 1)
    rwa [show 701 + (x - 701) = x by omega] at hh

theorem packedRootChecksrllrrrrl (x : ℕ) (hl : 698 ≤ x) (hh : x < 702) :
    fullRoot x = true := by
  by_cases cut : x < 700
  ·
    exact packedRootChecksrllrrrrll x hl cut
  ·
    exact packedRootChecksrllrrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrrrrll : ∀ x : Fin 1, fullRoot (702 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot702

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrrrrlr : ∀ x : Fin 1, fullRoot (703 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot703

theorem packedRootChecksrllrrrrrl (x : ℕ) (hl : 702 ≤ x) (hh : x < 704) :
    fullRoot x = true := by
  by_cases cut : x < 703
  ·
    have hh := packedRootChecksrllrrrrrll (⟨x - 702, by omega⟩ : Fin 1)
    rwa [show 702 + (x - 702) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrrrrrlr (⟨x - 703, by omega⟩ : Fin 1)
    rwa [show 703 + (x - 703) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrrrrrl : ∀ x : Fin 1, fullRoot (704 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot704

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrrrrrrl : ∀ x : Fin 1, fullRoot (705 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot705

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrllrrrrrrrr : ∀ x : Fin 1, fullRoot (706 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot706

theorem packedRootChecksrllrrrrrrr (x : ℕ) (hl : 705 ≤ x) (hh : x < 707) :
    fullRoot x = true := by
  by_cases cut : x < 706
  ·
    have hh := packedRootChecksrllrrrrrrrl (⟨x - 705, by omega⟩ : Fin 1)
    rwa [show 705 + (x - 705) = x by omega] at hh
  ·
    have hh := packedRootChecksrllrrrrrrrr (⟨x - 706, by omega⟩ : Fin 1)
    rwa [show 706 + (x - 706) = x by omega] at hh

theorem packedRootChecksrllrrrrrr (x : ℕ) (hl : 704 ≤ x) (hh : x < 707) :
    fullRoot x = true := by
  by_cases cut : x < 705
  ·
    have hh := packedRootChecksrllrrrrrrl (⟨x - 704, by omega⟩ : Fin 1)
    rwa [show 704 + (x - 704) = x by omega] at hh
  ·
    exact packedRootChecksrllrrrrrrr x (by omega) hh

theorem packedRootChecksrllrrrrr (x : ℕ) (hl : 702 ≤ x) (hh : x < 707) :
    fullRoot x = true := by
  by_cases cut : x < 704
  ·
    exact packedRootChecksrllrrrrrl x hl cut
  ·
    exact packedRootChecksrllrrrrrr x (by omega) hh

theorem packedRootChecksrllrrrr (x : ℕ) (hl : 698 ≤ x) (hh : x < 707) :
    fullRoot x = true := by
  by_cases cut : x < 702
  ·
    exact packedRootChecksrllrrrrl x hl cut
  ·
    exact packedRootChecksrllrrrrr x (by omega) hh

theorem packedRootChecksrllrrr (x : ℕ) (hl : 689 ≤ x) (hh : x < 707) :
    fullRoot x = true := by
  by_cases cut : x < 698
  ·
    exact packedRootChecksrllrrrl x hl cut
  ·
    exact packedRootChecksrllrrrr x (by omega) hh

theorem packedRootChecksrllrr (x : ℕ) (hl : 671 ≤ x) (hh : x < 707) :
    fullRoot x = true := by
  by_cases cut : x < 689
  ·
    exact packedRootChecksrllrrl x hl cut
  ·
    exact packedRootChecksrllrrr x (by omega) hh

theorem packedRootChecksrllr (x : ℕ) (hl : 636 ≤ x) (hh : x < 707) :
    fullRoot x = true := by
  by_cases cut : x < 671
  ·
    exact packedRootChecksrllrl x hl cut
  ·
    exact packedRootChecksrllrr x (by omega) hh

theorem packedRootChecksrll (x : ℕ) (hl : 566 ≤ x) (hh : x < 707) :
    fullRoot x = true := by
  by_cases cut : x < 636
  ·
    exact packedRootChecksrlll x hl cut
  ·
    exact packedRootChecksrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlllllll : ∀ x : Fin 1, fullRoot (707 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrllllllr : ∀ x : Fin 1, fullRoot (708 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot708

theorem packedRootChecksrlrllllll (x : ℕ) (hl : 707 ≤ x) (hh : x < 709) :
    fullRoot x = true := by
  by_cases cut : x < 708
  ·
    have hh := packedRootChecksrlrlllllll (⟨x - 707, by omega⟩ : Fin 1)
    rwa [show 707 + (x - 707) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrllllllr (⟨x - 708, by omega⟩ : Fin 1)
    rwa [show 708 + (x - 708) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlllllrl : ∀ x : Fin 1, fullRoot (709 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot709

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlllllrr : ∀ x : Fin 1, fullRoot (710 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot710

theorem packedRootChecksrlrlllllr (x : ℕ) (hl : 709 ≤ x) (hh : x < 711) :
    fullRoot x = true := by
  by_cases cut : x < 710
  ·
    have hh := packedRootChecksrlrlllllrl (⟨x - 709, by omega⟩ : Fin 1)
    rwa [show 709 + (x - 709) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrlllllrr (⟨x - 710, by omega⟩ : Fin 1)
    rwa [show 710 + (x - 710) = x by omega] at hh

theorem packedRootChecksrlrlllll (x : ℕ) (hl : 707 ≤ x) (hh : x < 711) :
    fullRoot x = true := by
  by_cases cut : x < 709
  ·
    exact packedRootChecksrlrllllll x hl cut
  ·
    exact packedRootChecksrlrlllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrllllrll : ∀ x : Fin 1, fullRoot (711 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot711

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrllllrlr : ∀ x : Fin 1, fullRoot (712 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot712

theorem packedRootChecksrlrllllrl (x : ℕ) (hl : 711 ≤ x) (hh : x < 713) :
    fullRoot x = true := by
  by_cases cut : x < 712
  ·
    have hh := packedRootChecksrlrllllrll (⟨x - 711, by omega⟩ : Fin 1)
    rwa [show 711 + (x - 711) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrllllrlr (⟨x - 712, by omega⟩ : Fin 1)
    rwa [show 712 + (x - 712) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrllllrrl : ∀ x : Fin 1, fullRoot (713 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot713

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrllllrrr : ∀ x : Fin 1, fullRoot (714 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrllllrr (x : ℕ) (hl : 713 ≤ x) (hh : x < 715) :
    fullRoot x = true := by
  by_cases cut : x < 714
  ·
    have hh := packedRootChecksrlrllllrrl (⟨x - 713, by omega⟩ : Fin 1)
    rwa [show 713 + (x - 713) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrllllrrr (⟨x - 714, by omega⟩ : Fin 1)
    rwa [show 714 + (x - 714) = x by omega] at hh

theorem packedRootChecksrlrllllr (x : ℕ) (hl : 711 ≤ x) (hh : x < 715) :
    fullRoot x = true := by
  by_cases cut : x < 713
  ·
    exact packedRootChecksrlrllllrl x hl cut
  ·
    exact packedRootChecksrlrllllrr x (by omega) hh

theorem packedRootChecksrlrllll (x : ℕ) (hl : 707 ≤ x) (hh : x < 715) :
    fullRoot x = true := by
  by_cases cut : x < 711
  ·
    exact packedRootChecksrlrlllll x hl cut
  ·
    exact packedRootChecksrlrllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlllrlll : ∀ x : Fin 1, fullRoot (715 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot715

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlllrllr : ∀ x : Fin 1, fullRoot (716 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrlllrll (x : ℕ) (hl : 715 ≤ x) (hh : x < 717) :
    fullRoot x = true := by
  by_cases cut : x < 716
  ·
    have hh := packedRootChecksrlrlllrlll (⟨x - 715, by omega⟩ : Fin 1)
    rwa [show 715 + (x - 715) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrlllrllr (⟨x - 716, by omega⟩ : Fin 1)
    rwa [show 716 + (x - 716) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlllrlrl : ∀ x : Fin 1, fullRoot (717 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot717

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlllrlrr : ∀ x : Fin 1, fullRoot (718 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot718

theorem packedRootChecksrlrlllrlr (x : ℕ) (hl : 717 ≤ x) (hh : x < 719) :
    fullRoot x = true := by
  by_cases cut : x < 718
  ·
    have hh := packedRootChecksrlrlllrlrl (⟨x - 717, by omega⟩ : Fin 1)
    rwa [show 717 + (x - 717) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrlllrlrr (⟨x - 718, by omega⟩ : Fin 1)
    rwa [show 718 + (x - 718) = x by omega] at hh

theorem packedRootChecksrlrlllrl (x : ℕ) (hl : 715 ≤ x) (hh : x < 719) :
    fullRoot x = true := by
  by_cases cut : x < 717
  ·
    exact packedRootChecksrlrlllrll x hl cut
  ·
    exact packedRootChecksrlrlllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlllrrll : ∀ x : Fin 1, fullRoot (719 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlllrrlr : ∀ x : Fin 1, fullRoot (720 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrlllrrl (x : ℕ) (hl : 719 ≤ x) (hh : x < 721) :
    fullRoot x = true := by
  by_cases cut : x < 720
  ·
    have hh := packedRootChecksrlrlllrrll (⟨x - 719, by omega⟩ : Fin 1)
    rwa [show 719 + (x - 719) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrlllrrlr (⟨x - 720, by omega⟩ : Fin 1)
    rwa [show 720 + (x - 720) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlllrrrl : ∀ x : Fin 1, fullRoot (721 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot721

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlllrrrrl : ∀ x : Fin 1, fullRoot (722 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot722

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlllrrrrr : ∀ x : Fin 1, fullRoot (723 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot723

theorem packedRootChecksrlrlllrrrr (x : ℕ) (hl : 722 ≤ x) (hh : x < 724) :
    fullRoot x = true := by
  by_cases cut : x < 723
  ·
    have hh := packedRootChecksrlrlllrrrrl (⟨x - 722, by omega⟩ : Fin 1)
    rwa [show 722 + (x - 722) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrlllrrrrr (⟨x - 723, by omega⟩ : Fin 1)
    rwa [show 723 + (x - 723) = x by omega] at hh

theorem packedRootChecksrlrlllrrr (x : ℕ) (hl : 721 ≤ x) (hh : x < 724) :
    fullRoot x = true := by
  by_cases cut : x < 722
  ·
    have hh := packedRootChecksrlrlllrrrl (⟨x - 721, by omega⟩ : Fin 1)
    rwa [show 721 + (x - 721) = x by omega] at hh
  ·
    exact packedRootChecksrlrlllrrrr x (by omega) hh

theorem packedRootChecksrlrlllrr (x : ℕ) (hl : 719 ≤ x) (hh : x < 724) :
    fullRoot x = true := by
  by_cases cut : x < 721
  ·
    exact packedRootChecksrlrlllrrl x hl cut
  ·
    exact packedRootChecksrlrlllrrr x (by omega) hh

theorem packedRootChecksrlrlllr (x : ℕ) (hl : 715 ≤ x) (hh : x < 724) :
    fullRoot x = true := by
  by_cases cut : x < 719
  ·
    exact packedRootChecksrlrlllrl x hl cut
  ·
    exact packedRootChecksrlrlllrr x (by omega) hh

theorem packedRootChecksrlrlll (x : ℕ) (hl : 707 ≤ x) (hh : x < 724) :
    fullRoot x = true := by
  by_cases cut : x < 715
  ·
    exact packedRootChecksrlrllll x hl cut
  ·
    exact packedRootChecksrlrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrllrllll : ∀ x : Fin 1, fullRoot (724 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot724

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrllrlllr : ∀ x : Fin 1, fullRoot (725 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrllrlll (x : ℕ) (hl : 724 ≤ x) (hh : x < 726) :
    fullRoot x = true := by
  by_cases cut : x < 725
  ·
    have hh := packedRootChecksrlrllrllll (⟨x - 724, by omega⟩ : Fin 1)
    rwa [show 724 + (x - 724) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrllrlllr (⟨x - 725, by omega⟩ : Fin 1)
    rwa [show 725 + (x - 725) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrllrllrl : ∀ x : Fin 1, fullRoot (726 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot726

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrllrllrr : ∀ x : Fin 1, fullRoot (727 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot727

theorem packedRootChecksrlrllrllr (x : ℕ) (hl : 726 ≤ x) (hh : x < 728) :
    fullRoot x = true := by
  by_cases cut : x < 727
  ·
    have hh := packedRootChecksrlrllrllrl (⟨x - 726, by omega⟩ : Fin 1)
    rwa [show 726 + (x - 726) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrllrllrr (⟨x - 727, by omega⟩ : Fin 1)
    rwa [show 727 + (x - 727) = x by omega] at hh

theorem packedRootChecksrlrllrll (x : ℕ) (hl : 724 ≤ x) (hh : x < 728) :
    fullRoot x = true := by
  by_cases cut : x < 726
  ·
    exact packedRootChecksrlrllrlll x hl cut
  ·
    exact packedRootChecksrlrllrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrllrlrll : ∀ x : Fin 1, fullRoot (728 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot728

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrllrlrlr : ∀ x : Fin 1, fullRoot (729 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot729

theorem packedRootChecksrlrllrlrl (x : ℕ) (hl : 728 ≤ x) (hh : x < 730) :
    fullRoot x = true := by
  by_cases cut : x < 729
  ·
    have hh := packedRootChecksrlrllrlrll (⟨x - 728, by omega⟩ : Fin 1)
    rwa [show 728 + (x - 728) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrllrlrlr (⟨x - 729, by omega⟩ : Fin 1)
    rwa [show 729 + (x - 729) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrllrlrrl : ∀ x : Fin 1, fullRoot (730 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot730

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrllrlrrrl : ∀ x : Fin 1, fullRoot (731 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot731

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrllrlrrrr : ∀ x : Fin 1, fullRoot (732 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrllrlrrr (x : ℕ) (hl : 731 ≤ x) (hh : x < 733) :
    fullRoot x = true := by
  by_cases cut : x < 732
  ·
    have hh := packedRootChecksrlrllrlrrrl (⟨x - 731, by omega⟩ : Fin 1)
    rwa [show 731 + (x - 731) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrllrlrrrr (⟨x - 732, by omega⟩ : Fin 1)
    rwa [show 732 + (x - 732) = x by omega] at hh

theorem packedRootChecksrlrllrlrr (x : ℕ) (hl : 730 ≤ x) (hh : x < 733) :
    fullRoot x = true := by
  by_cases cut : x < 731
  ·
    have hh := packedRootChecksrlrllrlrrl (⟨x - 730, by omega⟩ : Fin 1)
    rwa [show 730 + (x - 730) = x by omega] at hh
  ·
    exact packedRootChecksrlrllrlrrr x (by omega) hh

theorem packedRootChecksrlrllrlr (x : ℕ) (hl : 728 ≤ x) (hh : x < 733) :
    fullRoot x = true := by
  by_cases cut : x < 730
  ·
    exact packedRootChecksrlrllrlrl x hl cut
  ·
    exact packedRootChecksrlrllrlrr x (by omega) hh

theorem packedRootChecksrlrllrl (x : ℕ) (hl : 724 ≤ x) (hh : x < 733) :
    fullRoot x = true := by
  by_cases cut : x < 728
  ·
    exact packedRootChecksrlrllrll x hl cut
  ·
    exact packedRootChecksrlrllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrllrrlll : ∀ x : Fin 1, fullRoot (733 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot733

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrllrrllr : ∀ x : Fin 1, fullRoot (734 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrllrrll (x : ℕ) (hl : 733 ≤ x) (hh : x < 735) :
    fullRoot x = true := by
  by_cases cut : x < 734
  ·
    have hh := packedRootChecksrlrllrrlll (⟨x - 733, by omega⟩ : Fin 1)
    rwa [show 733 + (x - 733) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrllrrllr (⟨x - 734, by omega⟩ : Fin 1)
    rwa [show 734 + (x - 734) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrllrrlrl : ∀ x : Fin 1, fullRoot (735 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot735

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrllrrlrr : ∀ x : Fin 1, fullRoot (736 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot736

theorem packedRootChecksrlrllrrlr (x : ℕ) (hl : 735 ≤ x) (hh : x < 737) :
    fullRoot x = true := by
  by_cases cut : x < 736
  ·
    have hh := packedRootChecksrlrllrrlrl (⟨x - 735, by omega⟩ : Fin 1)
    rwa [show 735 + (x - 735) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrllrrlrr (⟨x - 736, by omega⟩ : Fin 1)
    rwa [show 736 + (x - 736) = x by omega] at hh

theorem packedRootChecksrlrllrrl (x : ℕ) (hl : 733 ≤ x) (hh : x < 737) :
    fullRoot x = true := by
  by_cases cut : x < 735
  ·
    exact packedRootChecksrlrllrrll x hl cut
  ·
    exact packedRootChecksrlrllrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrllrrrll : ∀ x : Fin 1, fullRoot (737 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrllrrrlr : ∀ x : Fin 1, fullRoot (738 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrllrrrl (x : ℕ) (hl : 737 ≤ x) (hh : x < 739) :
    fullRoot x = true := by
  by_cases cut : x < 738
  ·
    have hh := packedRootChecksrlrllrrrll (⟨x - 737, by omega⟩ : Fin 1)
    rwa [show 737 + (x - 737) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrllrrrlr (⟨x - 738, by omega⟩ : Fin 1)
    rwa [show 738 + (x - 738) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrllrrrrl : ∀ x : Fin 1, fullRoot (739 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot739

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrllrrrrrl : ∀ x : Fin 1, fullRoot (740 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrllrrrrrr : ∀ x : Fin 1, fullRoot (741 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrllrrrrr (x : ℕ) (hl : 740 ≤ x) (hh : x < 742) :
    fullRoot x = true := by
  by_cases cut : x < 741
  ·
    have hh := packedRootChecksrlrllrrrrrl (⟨x - 740, by omega⟩ : Fin 1)
    rwa [show 740 + (x - 740) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrllrrrrrr (⟨x - 741, by omega⟩ : Fin 1)
    rwa [show 741 + (x - 741) = x by omega] at hh

theorem packedRootChecksrlrllrrrr (x : ℕ) (hl : 739 ≤ x) (hh : x < 742) :
    fullRoot x = true := by
  by_cases cut : x < 740
  ·
    have hh := packedRootChecksrlrllrrrrl (⟨x - 739, by omega⟩ : Fin 1)
    rwa [show 739 + (x - 739) = x by omega] at hh
  ·
    exact packedRootChecksrlrllrrrrr x (by omega) hh

theorem packedRootChecksrlrllrrr (x : ℕ) (hl : 737 ≤ x) (hh : x < 742) :
    fullRoot x = true := by
  by_cases cut : x < 739
  ·
    exact packedRootChecksrlrllrrrl x hl cut
  ·
    exact packedRootChecksrlrllrrrr x (by omega) hh

theorem packedRootChecksrlrllrr (x : ℕ) (hl : 733 ≤ x) (hh : x < 742) :
    fullRoot x = true := by
  by_cases cut : x < 737
  ·
    exact packedRootChecksrlrllrrl x hl cut
  ·
    exact packedRootChecksrlrllrrr x (by omega) hh

theorem packedRootChecksrlrllr (x : ℕ) (hl : 724 ≤ x) (hh : x < 742) :
    fullRoot x = true := by
  by_cases cut : x < 733
  ·
    exact packedRootChecksrlrllrl x hl cut
  ·
    exact packedRootChecksrlrllrr x (by omega) hh

theorem packedRootChecksrlrll (x : ℕ) (hl : 707 ≤ x) (hh : x < 742) :
    fullRoot x = true := by
  by_cases cut : x < 724
  ·
    exact packedRootChecksrlrlll x hl cut
  ·
    exact packedRootChecksrlrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrlllll : ∀ x : Fin 1, fullRoot (742 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot742

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrllllr : ∀ x : Fin 1, fullRoot (743 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot743

theorem packedRootChecksrlrlrllll (x : ℕ) (hl : 742 ≤ x) (hh : x < 744) :
    fullRoot x = true := by
  by_cases cut : x < 743
  ·
    have hh := packedRootChecksrlrlrlllll (⟨x - 742, by omega⟩ : Fin 1)
    rwa [show 742 + (x - 742) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrlrllllr (⟨x - 743, by omega⟩ : Fin 1)
    rwa [show 743 + (x - 743) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrlllrl : ∀ x : Fin 1, fullRoot (744 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot744

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrlllrr : ∀ x : Fin 1, fullRoot (745 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrlrlllr (x : ℕ) (hl : 744 ≤ x) (hh : x < 746) :
    fullRoot x = true := by
  by_cases cut : x < 745
  ·
    have hh := packedRootChecksrlrlrlllrl (⟨x - 744, by omega⟩ : Fin 1)
    rwa [show 744 + (x - 744) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrlrlllrr (⟨x - 745, by omega⟩ : Fin 1)
    rwa [show 745 + (x - 745) = x by omega] at hh

theorem packedRootChecksrlrlrlll (x : ℕ) (hl : 742 ≤ x) (hh : x < 746) :
    fullRoot x = true := by
  by_cases cut : x < 744
  ·
    exact packedRootChecksrlrlrllll x hl cut
  ·
    exact packedRootChecksrlrlrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrllrll : ∀ x : Fin 1, fullRoot (746 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot746

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrllrlr : ∀ x : Fin 1, fullRoot (747 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrlrllrl (x : ℕ) (hl : 746 ≤ x) (hh : x < 748) :
    fullRoot x = true := by
  by_cases cut : x < 747
  ·
    have hh := packedRootChecksrlrlrllrll (⟨x - 746, by omega⟩ : Fin 1)
    rwa [show 746 + (x - 746) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrlrllrlr (⟨x - 747, by omega⟩ : Fin 1)
    rwa [show 747 + (x - 747) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrllrrl : ∀ x : Fin 1, fullRoot (748 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot748

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrllrrrl : ∀ x : Fin 1, fullRoot (749 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot749

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrllrrrr : ∀ x : Fin 1, fullRoot (750 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrlrllrrr (x : ℕ) (hl : 749 ≤ x) (hh : x < 751) :
    fullRoot x = true := by
  by_cases cut : x < 750
  ·
    have hh := packedRootChecksrlrlrllrrrl (⟨x - 749, by omega⟩ : Fin 1)
    rwa [show 749 + (x - 749) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrlrllrrrr (⟨x - 750, by omega⟩ : Fin 1)
    rwa [show 750 + (x - 750) = x by omega] at hh

theorem packedRootChecksrlrlrllrr (x : ℕ) (hl : 748 ≤ x) (hh : x < 751) :
    fullRoot x = true := by
  by_cases cut : x < 749
  ·
    have hh := packedRootChecksrlrlrllrrl (⟨x - 748, by omega⟩ : Fin 1)
    rwa [show 748 + (x - 748) = x by omega] at hh
  ·
    exact packedRootChecksrlrlrllrrr x (by omega) hh

theorem packedRootChecksrlrlrllr (x : ℕ) (hl : 746 ≤ x) (hh : x < 751) :
    fullRoot x = true := by
  by_cases cut : x < 748
  ·
    exact packedRootChecksrlrlrllrl x hl cut
  ·
    exact packedRootChecksrlrlrllrr x (by omega) hh

theorem packedRootChecksrlrlrll (x : ℕ) (hl : 742 ≤ x) (hh : x < 751) :
    fullRoot x = true := by
  by_cases cut : x < 746
  ·
    exact packedRootChecksrlrlrlll x hl cut
  ·
    exact packedRootChecksrlrlrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrlrlll : ∀ x : Fin 1, fullRoot (751 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot751

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrlrllr : ∀ x : Fin 1, fullRoot (752 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot752

theorem packedRootChecksrlrlrlrll (x : ℕ) (hl : 751 ≤ x) (hh : x < 753) :
    fullRoot x = true := by
  by_cases cut : x < 752
  ·
    have hh := packedRootChecksrlrlrlrlll (⟨x - 751, by omega⟩ : Fin 1)
    rwa [show 751 + (x - 751) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrlrlrllr (⟨x - 752, by omega⟩ : Fin 1)
    rwa [show 752 + (x - 752) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrlrlrl : ∀ x : Fin 1, fullRoot (753 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrlrlrr : ∀ x : Fin 1, fullRoot (754 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrlrlrlr (x : ℕ) (hl : 753 ≤ x) (hh : x < 755) :
    fullRoot x = true := by
  by_cases cut : x < 754
  ·
    have hh := packedRootChecksrlrlrlrlrl (⟨x - 753, by omega⟩ : Fin 1)
    rwa [show 753 + (x - 753) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrlrlrlrr (⟨x - 754, by omega⟩ : Fin 1)
    rwa [show 754 + (x - 754) = x by omega] at hh

theorem packedRootChecksrlrlrlrl (x : ℕ) (hl : 751 ≤ x) (hh : x < 755) :
    fullRoot x = true := by
  by_cases cut : x < 753
  ·
    exact packedRootChecksrlrlrlrll x hl cut
  ·
    exact packedRootChecksrlrlrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrlrrll : ∀ x : Fin 1, fullRoot (755 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot755

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrlrrlr : ∀ x : Fin 1, fullRoot (756 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot756

theorem packedRootChecksrlrlrlrrl (x : ℕ) (hl : 755 ≤ x) (hh : x < 757) :
    fullRoot x = true := by
  by_cases cut : x < 756
  ·
    have hh := packedRootChecksrlrlrlrrll (⟨x - 755, by omega⟩ : Fin 1)
    rwa [show 755 + (x - 755) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrlrlrrlr (⟨x - 756, by omega⟩ : Fin 1)
    rwa [show 756 + (x - 756) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrlrrrl : ∀ x : Fin 1, fullRoot (757 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrlrrrrl : ∀ x : Fin 1, fullRoot (758 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot758

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrlrrrrr : ∀ x : Fin 1, fullRoot (759 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrlrlrrrr (x : ℕ) (hl : 758 ≤ x) (hh : x < 760) :
    fullRoot x = true := by
  by_cases cut : x < 759
  ·
    have hh := packedRootChecksrlrlrlrrrrl (⟨x - 758, by omega⟩ : Fin 1)
    rwa [show 758 + (x - 758) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrlrlrrrrr (⟨x - 759, by omega⟩ : Fin 1)
    rwa [show 759 + (x - 759) = x by omega] at hh

theorem packedRootChecksrlrlrlrrr (x : ℕ) (hl : 757 ≤ x) (hh : x < 760) :
    fullRoot x = true := by
  by_cases cut : x < 758
  ·
    have hh := packedRootChecksrlrlrlrrrl (⟨x - 757, by omega⟩ : Fin 1)
    rwa [show 757 + (x - 757) = x by omega] at hh
  ·
    exact packedRootChecksrlrlrlrrrr x (by omega) hh

theorem packedRootChecksrlrlrlrr (x : ℕ) (hl : 755 ≤ x) (hh : x < 760) :
    fullRoot x = true := by
  by_cases cut : x < 757
  ·
    exact packedRootChecksrlrlrlrrl x hl cut
  ·
    exact packedRootChecksrlrlrlrrr x (by omega) hh

theorem packedRootChecksrlrlrlr (x : ℕ) (hl : 751 ≤ x) (hh : x < 760) :
    fullRoot x = true := by
  by_cases cut : x < 755
  ·
    exact packedRootChecksrlrlrlrl x hl cut
  ·
    exact packedRootChecksrlrlrlrr x (by omega) hh

theorem packedRootChecksrlrlrl (x : ℕ) (hl : 742 ≤ x) (hh : x < 760) :
    fullRoot x = true := by
  by_cases cut : x < 751
  ·
    exact packedRootChecksrlrlrll x hl cut
  ·
    exact packedRootChecksrlrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrrllll : ∀ x : Fin 1, fullRoot (760 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot760

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrrlllr : ∀ x : Fin 1, fullRoot (761 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrlrrlll (x : ℕ) (hl : 760 ≤ x) (hh : x < 762) :
    fullRoot x = true := by
  by_cases cut : x < 761
  ·
    have hh := packedRootChecksrlrlrrllll (⟨x - 760, by omega⟩ : Fin 1)
    rwa [show 760 + (x - 760) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrlrrlllr (⟨x - 761, by omega⟩ : Fin 1)
    rwa [show 761 + (x - 761) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrrllrl : ∀ x : Fin 1, fullRoot (762 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrrllrr : ∀ x : Fin 1, fullRoot (763 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot763

theorem packedRootChecksrlrlrrllr (x : ℕ) (hl : 762 ≤ x) (hh : x < 764) :
    fullRoot x = true := by
  by_cases cut : x < 763
  ·
    have hh := packedRootChecksrlrlrrllrl (⟨x - 762, by omega⟩ : Fin 1)
    rwa [show 762 + (x - 762) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrlrrllrr (⟨x - 763, by omega⟩ : Fin 1)
    rwa [show 763 + (x - 763) = x by omega] at hh

theorem packedRootChecksrlrlrrll (x : ℕ) (hl : 760 ≤ x) (hh : x < 764) :
    fullRoot x = true := by
  by_cases cut : x < 762
  ·
    exact packedRootChecksrlrlrrlll x hl cut
  ·
    exact packedRootChecksrlrlrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrrlrll : ∀ x : Fin 1, fullRoot (764 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot764

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrrlrlr : ∀ x : Fin 1, fullRoot (765 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot765

theorem packedRootChecksrlrlrrlrl (x : ℕ) (hl : 764 ≤ x) (hh : x < 766) :
    fullRoot x = true := by
  by_cases cut : x < 765
  ·
    have hh := packedRootChecksrlrlrrlrll (⟨x - 764, by omega⟩ : Fin 1)
    rwa [show 764 + (x - 764) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrlrrlrlr (⟨x - 765, by omega⟩ : Fin 1)
    rwa [show 765 + (x - 765) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrrlrrl : ∀ x : Fin 1, fullRoot (766 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot766

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrrlrrrl : ∀ x : Fin 1, fullRoot (767 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrrlrrrr : ∀ x : Fin 1, fullRoot (768 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot768

theorem packedRootChecksrlrlrrlrrr (x : ℕ) (hl : 767 ≤ x) (hh : x < 769) :
    fullRoot x = true := by
  by_cases cut : x < 768
  ·
    have hh := packedRootChecksrlrlrrlrrrl (⟨x - 767, by omega⟩ : Fin 1)
    rwa [show 767 + (x - 767) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrlrrlrrrr (⟨x - 768, by omega⟩ : Fin 1)
    rwa [show 768 + (x - 768) = x by omega] at hh

theorem packedRootChecksrlrlrrlrr (x : ℕ) (hl : 766 ≤ x) (hh : x < 769) :
    fullRoot x = true := by
  by_cases cut : x < 767
  ·
    have hh := packedRootChecksrlrlrrlrrl (⟨x - 766, by omega⟩ : Fin 1)
    rwa [show 766 + (x - 766) = x by omega] at hh
  ·
    exact packedRootChecksrlrlrrlrrr x (by omega) hh

theorem packedRootChecksrlrlrrlr (x : ℕ) (hl : 764 ≤ x) (hh : x < 769) :
    fullRoot x = true := by
  by_cases cut : x < 766
  ·
    exact packedRootChecksrlrlrrlrl x hl cut
  ·
    exact packedRootChecksrlrlrrlrr x (by omega) hh

theorem packedRootChecksrlrlrrl (x : ℕ) (hl : 760 ≤ x) (hh : x < 769) :
    fullRoot x = true := by
  by_cases cut : x < 764
  ·
    exact packedRootChecksrlrlrrll x hl cut
  ·
    exact packedRootChecksrlrlrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrrrlll : ∀ x : Fin 1, fullRoot (769 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrrrllr : ∀ x : Fin 1, fullRoot (770 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot770

theorem packedRootChecksrlrlrrrll (x : ℕ) (hl : 769 ≤ x) (hh : x < 771) :
    fullRoot x = true := by
  by_cases cut : x < 770
  ·
    have hh := packedRootChecksrlrlrrrlll (⟨x - 769, by omega⟩ : Fin 1)
    rwa [show 769 + (x - 769) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrlrrrllr (⟨x - 770, by omega⟩ : Fin 1)
    rwa [show 770 + (x - 770) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrrrlrl : ∀ x : Fin 1, fullRoot (771 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrrrlrr : ∀ x : Fin 1, fullRoot (772 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrlrrrlr (x : ℕ) (hl : 771 ≤ x) (hh : x < 773) :
    fullRoot x = true := by
  by_cases cut : x < 772
  ·
    have hh := packedRootChecksrlrlrrrlrl (⟨x - 771, by omega⟩ : Fin 1)
    rwa [show 771 + (x - 771) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrlrrrlrr (⟨x - 772, by omega⟩ : Fin 1)
    rwa [show 772 + (x - 772) = x by omega] at hh

theorem packedRootChecksrlrlrrrl (x : ℕ) (hl : 769 ≤ x) (hh : x < 773) :
    fullRoot x = true := by
  by_cases cut : x < 771
  ·
    exact packedRootChecksrlrlrrrll x hl cut
  ·
    exact packedRootChecksrlrlrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrrrrll : ∀ x : Fin 1, fullRoot (773 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrrrrlr : ∀ x : Fin 1, fullRoot (774 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrlrrrrl (x : ℕ) (hl : 773 ≤ x) (hh : x < 775) :
    fullRoot x = true := by
  by_cases cut : x < 774
  ·
    have hh := packedRootChecksrlrlrrrrll (⟨x - 773, by omega⟩ : Fin 1)
    rwa [show 773 + (x - 773) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrlrrrrlr (⟨x - 774, by omega⟩ : Fin 1)
    rwa [show 774 + (x - 774) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrrrrrl : ∀ x : Fin 1, fullRoot (775 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot775

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrrrrrrl : ∀ x : Fin 1, fullRoot (776 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrlrrrrrrr : ∀ x : Fin 1, fullRoot (777 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrlrrrrrr (x : ℕ) (hl : 776 ≤ x) (hh : x < 778) :
    fullRoot x = true := by
  by_cases cut : x < 777
  ·
    have hh := packedRootChecksrlrlrrrrrrl (⟨x - 776, by omega⟩ : Fin 1)
    rwa [show 776 + (x - 776) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrlrrrrrrr (⟨x - 777, by omega⟩ : Fin 1)
    rwa [show 777 + (x - 777) = x by omega] at hh

theorem packedRootChecksrlrlrrrrr (x : ℕ) (hl : 775 ≤ x) (hh : x < 778) :
    fullRoot x = true := by
  by_cases cut : x < 776
  ·
    have hh := packedRootChecksrlrlrrrrrl (⟨x - 775, by omega⟩ : Fin 1)
    rwa [show 775 + (x - 775) = x by omega] at hh
  ·
    exact packedRootChecksrlrlrrrrrr x (by omega) hh

theorem packedRootChecksrlrlrrrr (x : ℕ) (hl : 773 ≤ x) (hh : x < 778) :
    fullRoot x = true := by
  by_cases cut : x < 775
  ·
    exact packedRootChecksrlrlrrrrl x hl cut
  ·
    exact packedRootChecksrlrlrrrrr x (by omega) hh

theorem packedRootChecksrlrlrrr (x : ℕ) (hl : 769 ≤ x) (hh : x < 778) :
    fullRoot x = true := by
  by_cases cut : x < 773
  ·
    exact packedRootChecksrlrlrrrl x hl cut
  ·
    exact packedRootChecksrlrlrrrr x (by omega) hh

theorem packedRootChecksrlrlrr (x : ℕ) (hl : 760 ≤ x) (hh : x < 778) :
    fullRoot x = true := by
  by_cases cut : x < 769
  ·
    exact packedRootChecksrlrlrrl x hl cut
  ·
    exact packedRootChecksrlrlrrr x (by omega) hh

theorem packedRootChecksrlrlr (x : ℕ) (hl : 742 ≤ x) (hh : x < 778) :
    fullRoot x = true := by
  by_cases cut : x < 760
  ·
    exact packedRootChecksrlrlrl x hl cut
  ·
    exact packedRootChecksrlrlrr x (by omega) hh

theorem packedRootChecksrlrl (x : ℕ) (hl : 707 ≤ x) (hh : x < 778) :
    fullRoot x = true := by
  by_cases cut : x < 742
  ·
    exact packedRootChecksrlrll x hl cut
  ·
    exact packedRootChecksrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrllllll : ∀ x : Fin 1, fullRoot (778 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot778

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrlllllr : ∀ x : Fin 1, fullRoot (779 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot779

theorem packedRootChecksrlrrlllll (x : ℕ) (hl : 778 ≤ x) (hh : x < 780) :
    fullRoot x = true := by
  by_cases cut : x < 779
  ·
    have hh := packedRootChecksrlrrllllll (⟨x - 778, by omega⟩ : Fin 1)
    rwa [show 778 + (x - 778) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrlllllr (⟨x - 779, by omega⟩ : Fin 1)
    rwa [show 779 + (x - 779) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrllllrl : ∀ x : Fin 1, fullRoot (780 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot780

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrllllrr : ∀ x : Fin 1, fullRoot (781 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot781

theorem packedRootChecksrlrrllllr (x : ℕ) (hl : 780 ≤ x) (hh : x < 782) :
    fullRoot x = true := by
  by_cases cut : x < 781
  ·
    have hh := packedRootChecksrlrrllllrl (⟨x - 780, by omega⟩ : Fin 1)
    rwa [show 780 + (x - 780) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrllllrr (⟨x - 781, by omega⟩ : Fin 1)
    rwa [show 781 + (x - 781) = x by omega] at hh

theorem packedRootChecksrlrrllll (x : ℕ) (hl : 778 ≤ x) (hh : x < 782) :
    fullRoot x = true := by
  by_cases cut : x < 780
  ·
    exact packedRootChecksrlrrlllll x hl cut
  ·
    exact packedRootChecksrlrrllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrlllrll : ∀ x : Fin 1, fullRoot (782 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot782

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrlllrlr : ∀ x : Fin 1, fullRoot (783 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrrlllrl (x : ℕ) (hl : 782 ≤ x) (hh : x < 784) :
    fullRoot x = true := by
  by_cases cut : x < 783
  ·
    have hh := packedRootChecksrlrrlllrll (⟨x - 782, by omega⟩ : Fin 1)
    rwa [show 782 + (x - 782) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrlllrlr (⟨x - 783, by omega⟩ : Fin 1)
    rwa [show 783 + (x - 783) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrlllrrl : ∀ x : Fin 1, fullRoot (784 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot784

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrlllrrr : ∀ x : Fin 1, fullRoot (785 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrrlllrr (x : ℕ) (hl : 784 ≤ x) (hh : x < 786) :
    fullRoot x = true := by
  by_cases cut : x < 785
  ·
    have hh := packedRootChecksrlrrlllrrl (⟨x - 784, by omega⟩ : Fin 1)
    rwa [show 784 + (x - 784) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrlllrrr (⟨x - 785, by omega⟩ : Fin 1)
    rwa [show 785 + (x - 785) = x by omega] at hh

theorem packedRootChecksrlrrlllr (x : ℕ) (hl : 782 ≤ x) (hh : x < 786) :
    fullRoot x = true := by
  by_cases cut : x < 784
  ·
    exact packedRootChecksrlrrlllrl x hl cut
  ·
    exact packedRootChecksrlrrlllrr x (by omega) hh

theorem packedRootChecksrlrrlll (x : ℕ) (hl : 778 ≤ x) (hh : x < 786) :
    fullRoot x = true := by
  by_cases cut : x < 782
  ·
    exact packedRootChecksrlrrllll x hl cut
  ·
    exact packedRootChecksrlrrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrllrlll : ∀ x : Fin 1, fullRoot (786 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot786

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrllrllr : ∀ x : Fin 1, fullRoot (787 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot787

theorem packedRootChecksrlrrllrll (x : ℕ) (hl : 786 ≤ x) (hh : x < 788) :
    fullRoot x = true := by
  by_cases cut : x < 787
  ·
    have hh := packedRootChecksrlrrllrlll (⟨x - 786, by omega⟩ : Fin 1)
    rwa [show 786 + (x - 786) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrllrllr (⟨x - 787, by omega⟩ : Fin 1)
    rwa [show 787 + (x - 787) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrllrlrl : ∀ x : Fin 1, fullRoot (788 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot788

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrllrlrr : ∀ x : Fin 1, fullRoot (789 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot789

theorem packedRootChecksrlrrllrlr (x : ℕ) (hl : 788 ≤ x) (hh : x < 790) :
    fullRoot x = true := by
  by_cases cut : x < 789
  ·
    have hh := packedRootChecksrlrrllrlrl (⟨x - 788, by omega⟩ : Fin 1)
    rwa [show 788 + (x - 788) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrllrlrr (⟨x - 789, by omega⟩ : Fin 1)
    rwa [show 789 + (x - 789) = x by omega] at hh

theorem packedRootChecksrlrrllrl (x : ℕ) (hl : 786 ≤ x) (hh : x < 790) :
    fullRoot x = true := by
  by_cases cut : x < 788
  ·
    exact packedRootChecksrlrrllrll x hl cut
  ·
    exact packedRootChecksrlrrllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrllrrll : ∀ x : Fin 1, fullRoot (790 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot790

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrllrrlr : ∀ x : Fin 1, fullRoot (791 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot791

theorem packedRootChecksrlrrllrrl (x : ℕ) (hl : 790 ≤ x) (hh : x < 792) :
    fullRoot x = true := by
  by_cases cut : x < 791
  ·
    have hh := packedRootChecksrlrrllrrll (⟨x - 790, by omega⟩ : Fin 1)
    rwa [show 790 + (x - 790) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrllrrlr (⟨x - 791, by omega⟩ : Fin 1)
    rwa [show 791 + (x - 791) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrllrrrl : ∀ x : Fin 1, fullRoot (792 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrllrrrrl : ∀ x : Fin 1, fullRoot (793 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot793

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrllrrrrr : ∀ x : Fin 1, fullRoot (794 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot794

theorem packedRootChecksrlrrllrrrr (x : ℕ) (hl : 793 ≤ x) (hh : x < 795) :
    fullRoot x = true := by
  by_cases cut : x < 794
  ·
    have hh := packedRootChecksrlrrllrrrrl (⟨x - 793, by omega⟩ : Fin 1)
    rwa [show 793 + (x - 793) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrllrrrrr (⟨x - 794, by omega⟩ : Fin 1)
    rwa [show 794 + (x - 794) = x by omega] at hh

theorem packedRootChecksrlrrllrrr (x : ℕ) (hl : 792 ≤ x) (hh : x < 795) :
    fullRoot x = true := by
  by_cases cut : x < 793
  ·
    have hh := packedRootChecksrlrrllrrrl (⟨x - 792, by omega⟩ : Fin 1)
    rwa [show 792 + (x - 792) = x by omega] at hh
  ·
    exact packedRootChecksrlrrllrrrr x (by omega) hh

theorem packedRootChecksrlrrllrr (x : ℕ) (hl : 790 ≤ x) (hh : x < 795) :
    fullRoot x = true := by
  by_cases cut : x < 792
  ·
    exact packedRootChecksrlrrllrrl x hl cut
  ·
    exact packedRootChecksrlrrllrrr x (by omega) hh

theorem packedRootChecksrlrrllr (x : ℕ) (hl : 786 ≤ x) (hh : x < 795) :
    fullRoot x = true := by
  by_cases cut : x < 790
  ·
    exact packedRootChecksrlrrllrl x hl cut
  ·
    exact packedRootChecksrlrrllrr x (by omega) hh

theorem packedRootChecksrlrrll (x : ℕ) (hl : 778 ≤ x) (hh : x < 795) :
    fullRoot x = true := by
  by_cases cut : x < 786
  ·
    exact packedRootChecksrlrrlll x hl cut
  ·
    exact packedRootChecksrlrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrlrllll : ∀ x : Fin 1, fullRoot (795 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrlrlllr : ∀ x : Fin 1, fullRoot (796 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot796

theorem packedRootChecksrlrrlrlll (x : ℕ) (hl : 795 ≤ x) (hh : x < 797) :
    fullRoot x = true := by
  by_cases cut : x < 796
  ·
    have hh := packedRootChecksrlrrlrllll (⟨x - 795, by omega⟩ : Fin 1)
    rwa [show 795 + (x - 795) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrlrlllr (⟨x - 796, by omega⟩ : Fin 1)
    rwa [show 796 + (x - 796) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrlrllrl : ∀ x : Fin 1, fullRoot (797 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrlrllrr : ∀ x : Fin 1, fullRoot (798 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrrlrllr (x : ℕ) (hl : 797 ≤ x) (hh : x < 799) :
    fullRoot x = true := by
  by_cases cut : x < 798
  ·
    have hh := packedRootChecksrlrrlrllrl (⟨x - 797, by omega⟩ : Fin 1)
    rwa [show 797 + (x - 797) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrlrllrr (⟨x - 798, by omega⟩ : Fin 1)
    rwa [show 798 + (x - 798) = x by omega] at hh

theorem packedRootChecksrlrrlrll (x : ℕ) (hl : 795 ≤ x) (hh : x < 799) :
    fullRoot x = true := by
  by_cases cut : x < 797
  ·
    exact packedRootChecksrlrrlrlll x hl cut
  ·
    exact packedRootChecksrlrrlrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrlrlrll : ∀ x : Fin 1, fullRoot (799 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot799

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrlrlrlr : ∀ x : Fin 1, fullRoot (800 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot800

theorem packedRootChecksrlrrlrlrl (x : ℕ) (hl : 799 ≤ x) (hh : x < 801) :
    fullRoot x = true := by
  by_cases cut : x < 800
  ·
    have hh := packedRootChecksrlrrlrlrll (⟨x - 799, by omega⟩ : Fin 1)
    rwa [show 799 + (x - 799) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrlrlrlr (⟨x - 800, by omega⟩ : Fin 1)
    rwa [show 800 + (x - 800) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrlrlrrl : ∀ x : Fin 1, fullRoot (801 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrlrlrrrl : ∀ x : Fin 1, fullRoot (802 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrlrlrrrr : ∀ x : Fin 1, fullRoot (803 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot803

theorem packedRootChecksrlrrlrlrrr (x : ℕ) (hl : 802 ≤ x) (hh : x < 804) :
    fullRoot x = true := by
  by_cases cut : x < 803
  ·
    have hh := packedRootChecksrlrrlrlrrrl (⟨x - 802, by omega⟩ : Fin 1)
    rwa [show 802 + (x - 802) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrlrlrrrr (⟨x - 803, by omega⟩ : Fin 1)
    rwa [show 803 + (x - 803) = x by omega] at hh

theorem packedRootChecksrlrrlrlrr (x : ℕ) (hl : 801 ≤ x) (hh : x < 804) :
    fullRoot x = true := by
  by_cases cut : x < 802
  ·
    have hh := packedRootChecksrlrrlrlrrl (⟨x - 801, by omega⟩ : Fin 1)
    rwa [show 801 + (x - 801) = x by omega] at hh
  ·
    exact packedRootChecksrlrrlrlrrr x (by omega) hh

theorem packedRootChecksrlrrlrlr (x : ℕ) (hl : 799 ≤ x) (hh : x < 804) :
    fullRoot x = true := by
  by_cases cut : x < 801
  ·
    exact packedRootChecksrlrrlrlrl x hl cut
  ·
    exact packedRootChecksrlrrlrlrr x (by omega) hh

theorem packedRootChecksrlrrlrl (x : ℕ) (hl : 795 ≤ x) (hh : x < 804) :
    fullRoot x = true := by
  by_cases cut : x < 799
  ·
    exact packedRootChecksrlrrlrll x hl cut
  ·
    exact packedRootChecksrlrrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrlrrlll : ∀ x : Fin 1, fullRoot (804 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot804

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrlrrllr : ∀ x : Fin 1, fullRoot (805 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrrlrrll (x : ℕ) (hl : 804 ≤ x) (hh : x < 806) :
    fullRoot x = true := by
  by_cases cut : x < 805
  ·
    have hh := packedRootChecksrlrrlrrlll (⟨x - 804, by omega⟩ : Fin 1)
    rwa [show 804 + (x - 804) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrlrrllr (⟨x - 805, by omega⟩ : Fin 1)
    rwa [show 805 + (x - 805) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrlrrlrl : ∀ x : Fin 1, fullRoot (806 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot806

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrlrrlrr : ∀ x : Fin 1, fullRoot (807 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot807

theorem packedRootChecksrlrrlrrlr (x : ℕ) (hl : 806 ≤ x) (hh : x < 808) :
    fullRoot x = true := by
  by_cases cut : x < 807
  ·
    have hh := packedRootChecksrlrrlrrlrl (⟨x - 806, by omega⟩ : Fin 1)
    rwa [show 806 + (x - 806) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrlrrlrr (⟨x - 807, by omega⟩ : Fin 1)
    rwa [show 807 + (x - 807) = x by omega] at hh

theorem packedRootChecksrlrrlrrl (x : ℕ) (hl : 804 ≤ x) (hh : x < 808) :
    fullRoot x = true := by
  by_cases cut : x < 806
  ·
    exact packedRootChecksrlrrlrrll x hl cut
  ·
    exact packedRootChecksrlrrlrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrlrrrll : ∀ x : Fin 1, fullRoot (808 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot808

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrlrrrlr : ∀ x : Fin 1, fullRoot (809 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrrlrrrl (x : ℕ) (hl : 808 ≤ x) (hh : x < 810) :
    fullRoot x = true := by
  by_cases cut : x < 809
  ·
    have hh := packedRootChecksrlrrlrrrll (⟨x - 808, by omega⟩ : Fin 1)
    rwa [show 808 + (x - 808) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrlrrrlr (⟨x - 809, by omega⟩ : Fin 1)
    rwa [show 809 + (x - 809) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrlrrrrl : ∀ x : Fin 1, fullRoot (810 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot810

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrlrrrrrl : ∀ x : Fin 1, fullRoot (811 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot811

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrlrrrrrr : ∀ x : Fin 1, fullRoot (812 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot812

theorem packedRootChecksrlrrlrrrrr (x : ℕ) (hl : 811 ≤ x) (hh : x < 813) :
    fullRoot x = true := by
  by_cases cut : x < 812
  ·
    have hh := packedRootChecksrlrrlrrrrrl (⟨x - 811, by omega⟩ : Fin 1)
    rwa [show 811 + (x - 811) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrlrrrrrr (⟨x - 812, by omega⟩ : Fin 1)
    rwa [show 812 + (x - 812) = x by omega] at hh

theorem packedRootChecksrlrrlrrrr (x : ℕ) (hl : 810 ≤ x) (hh : x < 813) :
    fullRoot x = true := by
  by_cases cut : x < 811
  ·
    have hh := packedRootChecksrlrrlrrrrl (⟨x - 810, by omega⟩ : Fin 1)
    rwa [show 810 + (x - 810) = x by omega] at hh
  ·
    exact packedRootChecksrlrrlrrrrr x (by omega) hh

theorem packedRootChecksrlrrlrrr (x : ℕ) (hl : 808 ≤ x) (hh : x < 813) :
    fullRoot x = true := by
  by_cases cut : x < 810
  ·
    exact packedRootChecksrlrrlrrrl x hl cut
  ·
    exact packedRootChecksrlrrlrrrr x (by omega) hh

theorem packedRootChecksrlrrlrr (x : ℕ) (hl : 804 ≤ x) (hh : x < 813) :
    fullRoot x = true := by
  by_cases cut : x < 808
  ·
    exact packedRootChecksrlrrlrrl x hl cut
  ·
    exact packedRootChecksrlrrlrrr x (by omega) hh

theorem packedRootChecksrlrrlr (x : ℕ) (hl : 795 ≤ x) (hh : x < 813) :
    fullRoot x = true := by
  by_cases cut : x < 804
  ·
    exact packedRootChecksrlrrlrl x hl cut
  ·
    exact packedRootChecksrlrrlrr x (by omega) hh

theorem packedRootChecksrlrrl (x : ℕ) (hl : 778 ≤ x) (hh : x < 813) :
    fullRoot x = true := by
  by_cases cut : x < 795
  ·
    exact packedRootChecksrlrrll x hl cut
  ·
    exact packedRootChecksrlrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrlllll : ∀ x : Fin 1, fullRoot (813 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrllllr : ∀ x : Fin 1, fullRoot (814 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot814

theorem packedRootChecksrlrrrllll (x : ℕ) (hl : 813 ≤ x) (hh : x < 815) :
    fullRoot x = true := by
  by_cases cut : x < 814
  ·
    have hh := packedRootChecksrlrrrlllll (⟨x - 813, by omega⟩ : Fin 1)
    rwa [show 813 + (x - 813) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrrllllr (⟨x - 814, by omega⟩ : Fin 1)
    rwa [show 814 + (x - 814) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrlllrl : ∀ x : Fin 1, fullRoot (815 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrlllrr : ∀ x : Fin 1, fullRoot (816 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot816

theorem packedRootChecksrlrrrlllr (x : ℕ) (hl : 815 ≤ x) (hh : x < 817) :
    fullRoot x = true := by
  by_cases cut : x < 816
  ·
    have hh := packedRootChecksrlrrrlllrl (⟨x - 815, by omega⟩ : Fin 1)
    rwa [show 815 + (x - 815) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrrlllrr (⟨x - 816, by omega⟩ : Fin 1)
    rwa [show 816 + (x - 816) = x by omega] at hh

theorem packedRootChecksrlrrrlll (x : ℕ) (hl : 813 ≤ x) (hh : x < 817) :
    fullRoot x = true := by
  by_cases cut : x < 815
  ·
    exact packedRootChecksrlrrrllll x hl cut
  ·
    exact packedRootChecksrlrrrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrllrll : ∀ x : Fin 1, fullRoot (817 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot817

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrllrlr : ∀ x : Fin 1, fullRoot (818 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrrrllrl (x : ℕ) (hl : 817 ≤ x) (hh : x < 819) :
    fullRoot x = true := by
  by_cases cut : x < 818
  ·
    have hh := packedRootChecksrlrrrllrll (⟨x - 817, by omega⟩ : Fin 1)
    rwa [show 817 + (x - 817) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrrllrlr (⟨x - 818, by omega⟩ : Fin 1)
    rwa [show 818 + (x - 818) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrllrrl : ∀ x : Fin 1, fullRoot (819 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrllrrrl : ∀ x : Fin 1, fullRoot (820 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot820

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrllrrrr : ∀ x : Fin 1, fullRoot (821 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot821

theorem packedRootChecksrlrrrllrrr (x : ℕ) (hl : 820 ≤ x) (hh : x < 822) :
    fullRoot x = true := by
  by_cases cut : x < 821
  ·
    have hh := packedRootChecksrlrrrllrrrl (⟨x - 820, by omega⟩ : Fin 1)
    rwa [show 820 + (x - 820) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrrllrrrr (⟨x - 821, by omega⟩ : Fin 1)
    rwa [show 821 + (x - 821) = x by omega] at hh

theorem packedRootChecksrlrrrllrr (x : ℕ) (hl : 819 ≤ x) (hh : x < 822) :
    fullRoot x = true := by
  by_cases cut : x < 820
  ·
    have hh := packedRootChecksrlrrrllrrl (⟨x - 819, by omega⟩ : Fin 1)
    rwa [show 819 + (x - 819) = x by omega] at hh
  ·
    exact packedRootChecksrlrrrllrrr x (by omega) hh

theorem packedRootChecksrlrrrllr (x : ℕ) (hl : 817 ≤ x) (hh : x < 822) :
    fullRoot x = true := by
  by_cases cut : x < 819
  ·
    exact packedRootChecksrlrrrllrl x hl cut
  ·
    exact packedRootChecksrlrrrllrr x (by omega) hh

theorem packedRootChecksrlrrrll (x : ℕ) (hl : 813 ≤ x) (hh : x < 822) :
    fullRoot x = true := by
  by_cases cut : x < 817
  ·
    exact packedRootChecksrlrrrlll x hl cut
  ·
    exact packedRootChecksrlrrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrlrlll : ∀ x : Fin 1, fullRoot (822 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrlrllr : ∀ x : Fin 1, fullRoot (823 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot823

theorem packedRootChecksrlrrrlrll (x : ℕ) (hl : 822 ≤ x) (hh : x < 824) :
    fullRoot x = true := by
  by_cases cut : x < 823
  ·
    have hh := packedRootChecksrlrrrlrlll (⟨x - 822, by omega⟩ : Fin 1)
    rwa [show 822 + (x - 822) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrrlrllr (⟨x - 823, by omega⟩ : Fin 1)
    rwa [show 823 + (x - 823) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrlrlrl : ∀ x : Fin 1, fullRoot (824 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrlrlrr : ∀ x : Fin 1, fullRoot (825 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot825

theorem packedRootChecksrlrrrlrlr (x : ℕ) (hl : 824 ≤ x) (hh : x < 826) :
    fullRoot x = true := by
  by_cases cut : x < 825
  ·
    have hh := packedRootChecksrlrrrlrlrl (⟨x - 824, by omega⟩ : Fin 1)
    rwa [show 824 + (x - 824) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrrlrlrr (⟨x - 825, by omega⟩ : Fin 1)
    rwa [show 825 + (x - 825) = x by omega] at hh

end JR13
