import Conjectures.TriangleLogSaving.Jr13.G286Jr13AdjacencyChecksPart00

namespace JR13
open Finset

theorem adjacencyChecksrlrlllr (x : ℕ) (hl : 713 ≤ x) (hh : x < 722) :
    columnAdjOK x = true := by
  by_cases cut : x < 717
  ·
    have hh := adjacencyChecksrlrlllrl (⟨x - 713, by omega⟩ : Fin 4)
    rwa [show 713 + (x - 713) = x by omega] at hh
  ·
    have hh := adjacencyChecksrlrlllrr (⟨x - 717, by omega⟩ : Fin 5)
    rwa [show 717 + (x - 717) = x by omega] at hh

theorem adjacencyChecksrlrlll (x : ℕ) (hl : 705 ≤ x) (hh : x < 722) :
    columnAdjOK x = true := by
  by_cases cut : x < 713
  ·
    have hh := adjacencyChecksrlrllll (⟨x - 705, by omega⟩ : Fin 8)
    rwa [show 705 + (x - 705) = x by omega] at hh
  ·
    exact adjacencyChecksrlrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrllrll : ∀ x : Fin 4, columnAdjOK (722 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrllrlr : ∀ x : Fin 5, columnAdjOK (726 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrlrllrl (x : ℕ) (hl : 722 ≤ x) (hh : x < 731) :
    columnAdjOK x = true := by
  by_cases cut : x < 726
  ·
    have hh := adjacencyChecksrlrllrll (⟨x - 722, by omega⟩ : Fin 4)
    rwa [show 722 + (x - 722) = x by omega] at hh
  ·
    have hh := adjacencyChecksrlrllrlr (⟨x - 726, by omega⟩ : Fin 5)
    rwa [show 726 + (x - 726) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrllrrl : ∀ x : Fin 4, columnAdjOK (731 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrllrrr : ∀ x : Fin 5, columnAdjOK (735 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrlrllrr (x : ℕ) (hl : 731 ≤ x) (hh : x < 740) :
    columnAdjOK x = true := by
  by_cases cut : x < 735
  ·
    have hh := adjacencyChecksrlrllrrl (⟨x - 731, by omega⟩ : Fin 4)
    rwa [show 731 + (x - 731) = x by omega] at hh
  ·
    have hh := adjacencyChecksrlrllrrr (⟨x - 735, by omega⟩ : Fin 5)
    rwa [show 735 + (x - 735) = x by omega] at hh

theorem adjacencyChecksrlrllr (x : ℕ) (hl : 722 ≤ x) (hh : x < 740) :
    columnAdjOK x = true := by
  by_cases cut : x < 731
  ·
    exact adjacencyChecksrlrllrl x hl cut
  ·
    exact adjacencyChecksrlrllrr x (by omega) hh

theorem adjacencyChecksrlrll (x : ℕ) (hl : 705 ≤ x) (hh : x < 740) :
    columnAdjOK x = true := by
  by_cases cut : x < 722
  ·
    exact adjacencyChecksrlrlll x hl cut
  ·
    exact adjacencyChecksrlrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrlrll : ∀ x : Fin 8, columnAdjOK (740 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrlrlrl : ∀ x : Fin 4, columnAdjOK (748 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrlrlrr : ∀ x : Fin 5, columnAdjOK (752 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrlrlrlr (x : ℕ) (hl : 748 ≤ x) (hh : x < 757) :
    columnAdjOK x = true := by
  by_cases cut : x < 752
  ·
    have hh := adjacencyChecksrlrlrlrl (⟨x - 748, by omega⟩ : Fin 4)
    rwa [show 748 + (x - 748) = x by omega] at hh
  ·
    have hh := adjacencyChecksrlrlrlrr (⟨x - 752, by omega⟩ : Fin 5)
    rwa [show 752 + (x - 752) = x by omega] at hh

theorem adjacencyChecksrlrlrl (x : ℕ) (hl : 740 ≤ x) (hh : x < 757) :
    columnAdjOK x = true := by
  by_cases cut : x < 748
  ·
    have hh := adjacencyChecksrlrlrll (⟨x - 740, by omega⟩ : Fin 8)
    rwa [show 740 + (x - 740) = x by omega] at hh
  ·
    exact adjacencyChecksrlrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrlrrll : ∀ x : Fin 4, columnAdjOK (757 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrlrrlr : ∀ x : Fin 5, columnAdjOK (761 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrlrlrrl (x : ℕ) (hl : 757 ≤ x) (hh : x < 766) :
    columnAdjOK x = true := by
  by_cases cut : x < 761
  ·
    have hh := adjacencyChecksrlrlrrll (⟨x - 757, by omega⟩ : Fin 4)
    rwa [show 757 + (x - 757) = x by omega] at hh
  ·
    have hh := adjacencyChecksrlrlrrlr (⟨x - 761, by omega⟩ : Fin 5)
    rwa [show 761 + (x - 761) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrlrrrl : ∀ x : Fin 4, columnAdjOK (766 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrlrrrr : ∀ x : Fin 5, columnAdjOK (770 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrlrlrrr (x : ℕ) (hl : 766 ≤ x) (hh : x < 775) :
    columnAdjOK x = true := by
  by_cases cut : x < 770
  ·
    have hh := adjacencyChecksrlrlrrrl (⟨x - 766, by omega⟩ : Fin 4)
    rwa [show 766 + (x - 766) = x by omega] at hh
  ·
    have hh := adjacencyChecksrlrlrrrr (⟨x - 770, by omega⟩ : Fin 5)
    rwa [show 770 + (x - 770) = x by omega] at hh

theorem adjacencyChecksrlrlrr (x : ℕ) (hl : 757 ≤ x) (hh : x < 775) :
    columnAdjOK x = true := by
  by_cases cut : x < 766
  ·
    exact adjacencyChecksrlrlrrl x hl cut
  ·
    exact adjacencyChecksrlrlrrr x (by omega) hh

theorem adjacencyChecksrlrlr (x : ℕ) (hl : 740 ≤ x) (hh : x < 775) :
    columnAdjOK x = true := by
  by_cases cut : x < 757
  ·
    exact adjacencyChecksrlrlrl x hl cut
  ·
    exact adjacencyChecksrlrlrr x (by omega) hh

theorem adjacencyChecksrlrl (x : ℕ) (hl : 705 ≤ x) (hh : x < 775) :
    columnAdjOK x = true := by
  by_cases cut : x < 740
  ·
    exact adjacencyChecksrlrll x hl cut
  ·
    exact adjacencyChecksrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrrlll : ∀ x : Fin 8, columnAdjOK (775 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrrllrl : ∀ x : Fin 4, columnAdjOK (783 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrrllrr : ∀ x : Fin 5, columnAdjOK (787 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrlrrllr (x : ℕ) (hl : 783 ≤ x) (hh : x < 792) :
    columnAdjOK x = true := by
  by_cases cut : x < 787
  ·
    have hh := adjacencyChecksrlrrllrl (⟨x - 783, by omega⟩ : Fin 4)
    rwa [show 783 + (x - 783) = x by omega] at hh
  ·
    have hh := adjacencyChecksrlrrllrr (⟨x - 787, by omega⟩ : Fin 5)
    rwa [show 787 + (x - 787) = x by omega] at hh

theorem adjacencyChecksrlrrll (x : ℕ) (hl : 775 ≤ x) (hh : x < 792) :
    columnAdjOK x = true := by
  by_cases cut : x < 783
  ·
    have hh := adjacencyChecksrlrrlll (⟨x - 775, by omega⟩ : Fin 8)
    rwa [show 775 + (x - 775) = x by omega] at hh
  ·
    exact adjacencyChecksrlrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrrlrll : ∀ x : Fin 4, columnAdjOK (792 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrrlrlr : ∀ x : Fin 5, columnAdjOK (796 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrlrrlrl (x : ℕ) (hl : 792 ≤ x) (hh : x < 801) :
    columnAdjOK x = true := by
  by_cases cut : x < 796
  ·
    have hh := adjacencyChecksrlrrlrll (⟨x - 792, by omega⟩ : Fin 4)
    rwa [show 792 + (x - 792) = x by omega] at hh
  ·
    have hh := adjacencyChecksrlrrlrlr (⟨x - 796, by omega⟩ : Fin 5)
    rwa [show 796 + (x - 796) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrrlrrl : ∀ x : Fin 4, columnAdjOK (801 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrrlrrr : ∀ x : Fin 5, columnAdjOK (805 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrlrrlrr (x : ℕ) (hl : 801 ≤ x) (hh : x < 810) :
    columnAdjOK x = true := by
  by_cases cut : x < 805
  ·
    have hh := adjacencyChecksrlrrlrrl (⟨x - 801, by omega⟩ : Fin 4)
    rwa [show 801 + (x - 801) = x by omega] at hh
  ·
    have hh := adjacencyChecksrlrrlrrr (⟨x - 805, by omega⟩ : Fin 5)
    rwa [show 805 + (x - 805) = x by omega] at hh

theorem adjacencyChecksrlrrlr (x : ℕ) (hl : 792 ≤ x) (hh : x < 810) :
    columnAdjOK x = true := by
  by_cases cut : x < 801
  ·
    exact adjacencyChecksrlrrlrl x hl cut
  ·
    exact adjacencyChecksrlrrlrr x (by omega) hh

theorem adjacencyChecksrlrrl (x : ℕ) (hl : 775 ≤ x) (hh : x < 810) :
    columnAdjOK x = true := by
  by_cases cut : x < 792
  ·
    exact adjacencyChecksrlrrll x hl cut
  ·
    exact adjacencyChecksrlrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrrrlll : ∀ x : Fin 4, columnAdjOK (810 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrrrllr : ∀ x : Fin 5, columnAdjOK (814 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrlrrrll (x : ℕ) (hl : 810 ≤ x) (hh : x < 819) :
    columnAdjOK x = true := by
  by_cases cut : x < 814
  ·
    have hh := adjacencyChecksrlrrrlll (⟨x - 810, by omega⟩ : Fin 4)
    rwa [show 810 + (x - 810) = x by omega] at hh
  ·
    have hh := adjacencyChecksrlrrrllr (⟨x - 814, by omega⟩ : Fin 5)
    rwa [show 814 + (x - 814) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrrrlrl : ∀ x : Fin 4, columnAdjOK (819 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrrrlrr : ∀ x : Fin 5, columnAdjOK (823 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrlrrrlr (x : ℕ) (hl : 819 ≤ x) (hh : x < 828) :
    columnAdjOK x = true := by
  by_cases cut : x < 823
  ·
    have hh := adjacencyChecksrlrrrlrl (⟨x - 819, by omega⟩ : Fin 4)
    rwa [show 819 + (x - 819) = x by omega] at hh
  ·
    have hh := adjacencyChecksrlrrrlrr (⟨x - 823, by omega⟩ : Fin 5)
    rwa [show 823 + (x - 823) = x by omega] at hh

theorem adjacencyChecksrlrrrl (x : ℕ) (hl : 810 ≤ x) (hh : x < 828) :
    columnAdjOK x = true := by
  by_cases cut : x < 819
  ·
    exact adjacencyChecksrlrrrll x hl cut
  ·
    exact adjacencyChecksrlrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrrrrll : ∀ x : Fin 4, columnAdjOK (828 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrrrrlr : ∀ x : Fin 5, columnAdjOK (832 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrlrrrrl (x : ℕ) (hl : 828 ≤ x) (hh : x < 837) :
    columnAdjOK x = true := by
  by_cases cut : x < 832
  ·
    have hh := adjacencyChecksrlrrrrll (⟨x - 828, by omega⟩ : Fin 4)
    rwa [show 828 + (x - 828) = x by omega] at hh
  ·
    have hh := adjacencyChecksrlrrrrlr (⟨x - 832, by omega⟩ : Fin 5)
    rwa [show 832 + (x - 832) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrrrrrl : ∀ x : Fin 4, columnAdjOK (837 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrlrrrrrr : ∀ x : Fin 5, columnAdjOK (841 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrlrrrrr (x : ℕ) (hl : 837 ≤ x) (hh : x < 846) :
    columnAdjOK x = true := by
  by_cases cut : x < 841
  ·
    have hh := adjacencyChecksrlrrrrrl (⟨x - 837, by omega⟩ : Fin 4)
    rwa [show 837 + (x - 837) = x by omega] at hh
  ·
    have hh := adjacencyChecksrlrrrrrr (⟨x - 841, by omega⟩ : Fin 5)
    rwa [show 841 + (x - 841) = x by omega] at hh

theorem adjacencyChecksrlrrrr (x : ℕ) (hl : 828 ≤ x) (hh : x < 846) :
    columnAdjOK x = true := by
  by_cases cut : x < 837
  ·
    exact adjacencyChecksrlrrrrl x hl cut
  ·
    exact adjacencyChecksrlrrrrr x (by omega) hh

theorem adjacencyChecksrlrrr (x : ℕ) (hl : 810 ≤ x) (hh : x < 846) :
    columnAdjOK x = true := by
  by_cases cut : x < 828
  ·
    exact adjacencyChecksrlrrrl x hl cut
  ·
    exact adjacencyChecksrlrrrr x (by omega) hh

theorem adjacencyChecksrlrr (x : ℕ) (hl : 775 ≤ x) (hh : x < 846) :
    columnAdjOK x = true := by
  by_cases cut : x < 810
  ·
    exact adjacencyChecksrlrrl x hl cut
  ·
    exact adjacencyChecksrlrrr x (by omega) hh

theorem adjacencyChecksrlr (x : ℕ) (hl : 705 ≤ x) (hh : x < 846) :
    columnAdjOK x = true := by
  by_cases cut : x < 775
  ·
    exact adjacencyChecksrlrl x hl cut
  ·
    exact adjacencyChecksrlrr x (by omega) hh

theorem adjacencyChecksrl (x : ℕ) (hl : 564 ≤ x) (hh : x < 846) :
    columnAdjOK x = true := by
  by_cases cut : x < 705
  ·
    exact adjacencyChecksrll x hl cut
  ·
    exact adjacencyChecksrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrlllll : ∀ x : Fin 8, columnAdjOK (846 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrllllrl : ∀ x : Fin 4, columnAdjOK (854 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrllllrr : ∀ x : Fin 5, columnAdjOK (858 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrllllr (x : ℕ) (hl : 854 ≤ x) (hh : x < 863) :
    columnAdjOK x = true := by
  by_cases cut : x < 858
  ·
    have hh := adjacencyChecksrrllllrl (⟨x - 854, by omega⟩ : Fin 4)
    rwa [show 854 + (x - 854) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrllllrr (⟨x - 858, by omega⟩ : Fin 5)
    rwa [show 858 + (x - 858) = x by omega] at hh

theorem adjacencyChecksrrllll (x : ℕ) (hl : 846 ≤ x) (hh : x < 863) :
    columnAdjOK x = true := by
  by_cases cut : x < 854
  ·
    have hh := adjacencyChecksrrlllll (⟨x - 846, by omega⟩ : Fin 8)
    rwa [show 846 + (x - 846) = x by omega] at hh
  ·
    exact adjacencyChecksrrllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrlllrll : ∀ x : Fin 4, columnAdjOK (863 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrlllrlr : ∀ x : Fin 5, columnAdjOK (867 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrlllrl (x : ℕ) (hl : 863 ≤ x) (hh : x < 872) :
    columnAdjOK x = true := by
  by_cases cut : x < 867
  ·
    have hh := adjacencyChecksrrlllrll (⟨x - 863, by omega⟩ : Fin 4)
    rwa [show 863 + (x - 863) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrlllrlr (⟨x - 867, by omega⟩ : Fin 5)
    rwa [show 867 + (x - 867) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrlllrrl : ∀ x : Fin 4, columnAdjOK (872 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrlllrrr : ∀ x : Fin 5, columnAdjOK (876 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrlllrr (x : ℕ) (hl : 872 ≤ x) (hh : x < 881) :
    columnAdjOK x = true := by
  by_cases cut : x < 876
  ·
    have hh := adjacencyChecksrrlllrrl (⟨x - 872, by omega⟩ : Fin 4)
    rwa [show 872 + (x - 872) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrlllrrr (⟨x - 876, by omega⟩ : Fin 5)
    rwa [show 876 + (x - 876) = x by omega] at hh

theorem adjacencyChecksrrlllr (x : ℕ) (hl : 863 ≤ x) (hh : x < 881) :
    columnAdjOK x = true := by
  by_cases cut : x < 872
  ·
    exact adjacencyChecksrrlllrl x hl cut
  ·
    exact adjacencyChecksrrlllrr x (by omega) hh

theorem adjacencyChecksrrlll (x : ℕ) (hl : 846 ≤ x) (hh : x < 881) :
    columnAdjOK x = true := by
  by_cases cut : x < 863
  ·
    exact adjacencyChecksrrllll x hl cut
  ·
    exact adjacencyChecksrrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrllrll : ∀ x : Fin 8, columnAdjOK (881 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrllrlrl : ∀ x : Fin 4, columnAdjOK (889 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrllrlrr : ∀ x : Fin 5, columnAdjOK (893 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrllrlr (x : ℕ) (hl : 889 ≤ x) (hh : x < 898) :
    columnAdjOK x = true := by
  by_cases cut : x < 893
  ·
    have hh := adjacencyChecksrrllrlrl (⟨x - 889, by omega⟩ : Fin 4)
    rwa [show 889 + (x - 889) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrllrlrr (⟨x - 893, by omega⟩ : Fin 5)
    rwa [show 893 + (x - 893) = x by omega] at hh

theorem adjacencyChecksrrllrl (x : ℕ) (hl : 881 ≤ x) (hh : x < 898) :
    columnAdjOK x = true := by
  by_cases cut : x < 889
  ·
    have hh := adjacencyChecksrrllrll (⟨x - 881, by omega⟩ : Fin 8)
    rwa [show 881 + (x - 881) = x by omega] at hh
  ·
    exact adjacencyChecksrrllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrllrrll : ∀ x : Fin 4, columnAdjOK (898 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrllrrlr : ∀ x : Fin 5, columnAdjOK (902 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrllrrl (x : ℕ) (hl : 898 ≤ x) (hh : x < 907) :
    columnAdjOK x = true := by
  by_cases cut : x < 902
  ·
    have hh := adjacencyChecksrrllrrll (⟨x - 898, by omega⟩ : Fin 4)
    rwa [show 898 + (x - 898) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrllrrlr (⟨x - 902, by omega⟩ : Fin 5)
    rwa [show 902 + (x - 902) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrllrrrl : ∀ x : Fin 4, columnAdjOK (907 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrllrrrr : ∀ x : Fin 5, columnAdjOK (911 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrllrrr (x : ℕ) (hl : 907 ≤ x) (hh : x < 916) :
    columnAdjOK x = true := by
  by_cases cut : x < 911
  ·
    have hh := adjacencyChecksrrllrrrl (⟨x - 907, by omega⟩ : Fin 4)
    rwa [show 907 + (x - 907) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrllrrrr (⟨x - 911, by omega⟩ : Fin 5)
    rwa [show 911 + (x - 911) = x by omega] at hh

theorem adjacencyChecksrrllrr (x : ℕ) (hl : 898 ≤ x) (hh : x < 916) :
    columnAdjOK x = true := by
  by_cases cut : x < 907
  ·
    exact adjacencyChecksrrllrrl x hl cut
  ·
    exact adjacencyChecksrrllrrr x (by omega) hh

theorem adjacencyChecksrrllr (x : ℕ) (hl : 881 ≤ x) (hh : x < 916) :
    columnAdjOK x = true := by
  by_cases cut : x < 898
  ·
    exact adjacencyChecksrrllrl x hl cut
  ·
    exact adjacencyChecksrrllrr x (by omega) hh

theorem adjacencyChecksrrll (x : ℕ) (hl : 846 ≤ x) (hh : x < 916) :
    columnAdjOK x = true := by
  by_cases cut : x < 881
  ·
    exact adjacencyChecksrrlll x hl cut
  ·
    exact adjacencyChecksrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrlrlll : ∀ x : Fin 8, columnAdjOK (916 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrlrllrl : ∀ x : Fin 4, columnAdjOK (924 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrlrllrr : ∀ x : Fin 5, columnAdjOK (928 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrlrllr (x : ℕ) (hl : 924 ≤ x) (hh : x < 933) :
    columnAdjOK x = true := by
  by_cases cut : x < 928
  ·
    have hh := adjacencyChecksrrlrllrl (⟨x - 924, by omega⟩ : Fin 4)
    rwa [show 924 + (x - 924) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrlrllrr (⟨x - 928, by omega⟩ : Fin 5)
    rwa [show 928 + (x - 928) = x by omega] at hh

theorem adjacencyChecksrrlrll (x : ℕ) (hl : 916 ≤ x) (hh : x < 933) :
    columnAdjOK x = true := by
  by_cases cut : x < 924
  ·
    have hh := adjacencyChecksrrlrlll (⟨x - 916, by omega⟩ : Fin 8)
    rwa [show 916 + (x - 916) = x by omega] at hh
  ·
    exact adjacencyChecksrrlrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrlrlrll : ∀ x : Fin 4, columnAdjOK (933 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrlrlrlr : ∀ x : Fin 5, columnAdjOK (937 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrlrlrl (x : ℕ) (hl : 933 ≤ x) (hh : x < 942) :
    columnAdjOK x = true := by
  by_cases cut : x < 937
  ·
    have hh := adjacencyChecksrrlrlrll (⟨x - 933, by omega⟩ : Fin 4)
    rwa [show 933 + (x - 933) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrlrlrlr (⟨x - 937, by omega⟩ : Fin 5)
    rwa [show 937 + (x - 937) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrlrlrrl : ∀ x : Fin 4, columnAdjOK (942 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrlrlrrr : ∀ x : Fin 5, columnAdjOK (946 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrlrlrr (x : ℕ) (hl : 942 ≤ x) (hh : x < 951) :
    columnAdjOK x = true := by
  by_cases cut : x < 946
  ·
    have hh := adjacencyChecksrrlrlrrl (⟨x - 942, by omega⟩ : Fin 4)
    rwa [show 942 + (x - 942) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrlrlrrr (⟨x - 946, by omega⟩ : Fin 5)
    rwa [show 946 + (x - 946) = x by omega] at hh

theorem adjacencyChecksrrlrlr (x : ℕ) (hl : 933 ≤ x) (hh : x < 951) :
    columnAdjOK x = true := by
  by_cases cut : x < 942
  ·
    exact adjacencyChecksrrlrlrl x hl cut
  ·
    exact adjacencyChecksrrlrlrr x (by omega) hh

theorem adjacencyChecksrrlrl (x : ℕ) (hl : 916 ≤ x) (hh : x < 951) :
    columnAdjOK x = true := by
  by_cases cut : x < 933
  ·
    exact adjacencyChecksrrlrll x hl cut
  ·
    exact adjacencyChecksrrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrlrrlll : ∀ x : Fin 4, columnAdjOK (951 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrlrrllr : ∀ x : Fin 5, columnAdjOK (955 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrlrrll (x : ℕ) (hl : 951 ≤ x) (hh : x < 960) :
    columnAdjOK x = true := by
  by_cases cut : x < 955
  ·
    have hh := adjacencyChecksrrlrrlll (⟨x - 951, by omega⟩ : Fin 4)
    rwa [show 951 + (x - 951) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrlrrllr (⟨x - 955, by omega⟩ : Fin 5)
    rwa [show 955 + (x - 955) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrlrrlrl : ∀ x : Fin 4, columnAdjOK (960 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrlrrlrr : ∀ x : Fin 5, columnAdjOK (964 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrlrrlr (x : ℕ) (hl : 960 ≤ x) (hh : x < 969) :
    columnAdjOK x = true := by
  by_cases cut : x < 964
  ·
    have hh := adjacencyChecksrrlrrlrl (⟨x - 960, by omega⟩ : Fin 4)
    rwa [show 960 + (x - 960) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrlrrlrr (⟨x - 964, by omega⟩ : Fin 5)
    rwa [show 964 + (x - 964) = x by omega] at hh

theorem adjacencyChecksrrlrrl (x : ℕ) (hl : 951 ≤ x) (hh : x < 969) :
    columnAdjOK x = true := by
  by_cases cut : x < 960
  ·
    exact adjacencyChecksrrlrrll x hl cut
  ·
    exact adjacencyChecksrrlrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrlrrrll : ∀ x : Fin 4, columnAdjOK (969 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrlrrrlr : ∀ x : Fin 5, columnAdjOK (973 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrlrrrl (x : ℕ) (hl : 969 ≤ x) (hh : x < 978) :
    columnAdjOK x = true := by
  by_cases cut : x < 973
  ·
    have hh := adjacencyChecksrrlrrrll (⟨x - 969, by omega⟩ : Fin 4)
    rwa [show 969 + (x - 969) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrlrrrlr (⟨x - 973, by omega⟩ : Fin 5)
    rwa [show 973 + (x - 973) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrlrrrrl : ∀ x : Fin 4, columnAdjOK (978 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrlrrrrr : ∀ x : Fin 5, columnAdjOK (982 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrlrrrr (x : ℕ) (hl : 978 ≤ x) (hh : x < 987) :
    columnAdjOK x = true := by
  by_cases cut : x < 982
  ·
    have hh := adjacencyChecksrrlrrrrl (⟨x - 978, by omega⟩ : Fin 4)
    rwa [show 978 + (x - 978) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrlrrrrr (⟨x - 982, by omega⟩ : Fin 5)
    rwa [show 982 + (x - 982) = x by omega] at hh

theorem adjacencyChecksrrlrrr (x : ℕ) (hl : 969 ≤ x) (hh : x < 987) :
    columnAdjOK x = true := by
  by_cases cut : x < 978
  ·
    exact adjacencyChecksrrlrrrl x hl cut
  ·
    exact adjacencyChecksrrlrrrr x (by omega) hh

theorem adjacencyChecksrrlrr (x : ℕ) (hl : 951 ≤ x) (hh : x < 987) :
    columnAdjOK x = true := by
  by_cases cut : x < 969
  ·
    exact adjacencyChecksrrlrrl x hl cut
  ·
    exact adjacencyChecksrrlrrr x (by omega) hh

theorem adjacencyChecksrrlr (x : ℕ) (hl : 916 ≤ x) (hh : x < 987) :
    columnAdjOK x = true := by
  by_cases cut : x < 951
  ·
    exact adjacencyChecksrrlrl x hl cut
  ·
    exact adjacencyChecksrrlrr x (by omega) hh

theorem adjacencyChecksrrl (x : ℕ) (hl : 846 ≤ x) (hh : x < 987) :
    columnAdjOK x = true := by
  by_cases cut : x < 916
  ·
    exact adjacencyChecksrrll x hl cut
  ·
    exact adjacencyChecksrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrllll : ∀ x : Fin 8, columnAdjOK (987 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrlllrl : ∀ x : Fin 4, columnAdjOK (995 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrlllrr : ∀ x : Fin 5, columnAdjOK (999 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrrlllr (x : ℕ) (hl : 995 ≤ x) (hh : x < 1004) :
    columnAdjOK x = true := by
  by_cases cut : x < 999
  ·
    have hh := adjacencyChecksrrrlllrl (⟨x - 995, by omega⟩ : Fin 4)
    rwa [show 995 + (x - 995) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrrlllrr (⟨x - 999, by omega⟩ : Fin 5)
    rwa [show 999 + (x - 999) = x by omega] at hh

theorem adjacencyChecksrrrlll (x : ℕ) (hl : 987 ≤ x) (hh : x < 1004) :
    columnAdjOK x = true := by
  by_cases cut : x < 995
  ·
    have hh := adjacencyChecksrrrllll (⟨x - 987, by omega⟩ : Fin 8)
    rwa [show 987 + (x - 987) = x by omega] at hh
  ·
    exact adjacencyChecksrrrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrllrll : ∀ x : Fin 4, columnAdjOK (1004 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrllrlr : ∀ x : Fin 5, columnAdjOK (1008 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrrllrl (x : ℕ) (hl : 1004 ≤ x) (hh : x < 1013) :
    columnAdjOK x = true := by
  by_cases cut : x < 1008
  ·
    have hh := adjacencyChecksrrrllrll (⟨x - 1004, by omega⟩ : Fin 4)
    rwa [show 1004 + (x - 1004) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrrllrlr (⟨x - 1008, by omega⟩ : Fin 5)
    rwa [show 1008 + (x - 1008) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrllrrl : ∀ x : Fin 4, columnAdjOK (1013 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrllrrr : ∀ x : Fin 5, columnAdjOK (1017 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrrllrr (x : ℕ) (hl : 1013 ≤ x) (hh : x < 1022) :
    columnAdjOK x = true := by
  by_cases cut : x < 1017
  ·
    have hh := adjacencyChecksrrrllrrl (⟨x - 1013, by omega⟩ : Fin 4)
    rwa [show 1013 + (x - 1013) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrrllrrr (⟨x - 1017, by omega⟩ : Fin 5)
    rwa [show 1017 + (x - 1017) = x by omega] at hh

theorem adjacencyChecksrrrllr (x : ℕ) (hl : 1004 ≤ x) (hh : x < 1022) :
    columnAdjOK x = true := by
  by_cases cut : x < 1013
  ·
    exact adjacencyChecksrrrllrl x hl cut
  ·
    exact adjacencyChecksrrrllrr x (by omega) hh

theorem adjacencyChecksrrrll (x : ℕ) (hl : 987 ≤ x) (hh : x < 1022) :
    columnAdjOK x = true := by
  by_cases cut : x < 1004
  ·
    exact adjacencyChecksrrrlll x hl cut
  ·
    exact adjacencyChecksrrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrlrlll : ∀ x : Fin 4, columnAdjOK (1022 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrlrllr : ∀ x : Fin 5, columnAdjOK (1026 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrrlrll (x : ℕ) (hl : 1022 ≤ x) (hh : x < 1031) :
    columnAdjOK x = true := by
  by_cases cut : x < 1026
  ·
    have hh := adjacencyChecksrrrlrlll (⟨x - 1022, by omega⟩ : Fin 4)
    rwa [show 1022 + (x - 1022) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrrlrllr (⟨x - 1026, by omega⟩ : Fin 5)
    rwa [show 1026 + (x - 1026) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrlrlrl : ∀ x : Fin 4, columnAdjOK (1031 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrlrlrr : ∀ x : Fin 5, columnAdjOK (1035 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrrlrlr (x : ℕ) (hl : 1031 ≤ x) (hh : x < 1040) :
    columnAdjOK x = true := by
  by_cases cut : x < 1035
  ·
    have hh := adjacencyChecksrrrlrlrl (⟨x - 1031, by omega⟩ : Fin 4)
    rwa [show 1031 + (x - 1031) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrrlrlrr (⟨x - 1035, by omega⟩ : Fin 5)
    rwa [show 1035 + (x - 1035) = x by omega] at hh

theorem adjacencyChecksrrrlrl (x : ℕ) (hl : 1022 ≤ x) (hh : x < 1040) :
    columnAdjOK x = true := by
  by_cases cut : x < 1031
  ·
    exact adjacencyChecksrrrlrll x hl cut
  ·
    exact adjacencyChecksrrrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrlrrll : ∀ x : Fin 4, columnAdjOK (1040 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrlrrlr : ∀ x : Fin 5, columnAdjOK (1044 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrrlrrl (x : ℕ) (hl : 1040 ≤ x) (hh : x < 1049) :
    columnAdjOK x = true := by
  by_cases cut : x < 1044
  ·
    have hh := adjacencyChecksrrrlrrll (⟨x - 1040, by omega⟩ : Fin 4)
    rwa [show 1040 + (x - 1040) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrrlrrlr (⟨x - 1044, by omega⟩ : Fin 5)
    rwa [show 1044 + (x - 1044) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrlrrrl : ∀ x : Fin 4, columnAdjOK (1049 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrlrrrr : ∀ x : Fin 5, columnAdjOK (1053 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrrlrrr (x : ℕ) (hl : 1049 ≤ x) (hh : x < 1058) :
    columnAdjOK x = true := by
  by_cases cut : x < 1053
  ·
    have hh := adjacencyChecksrrrlrrrl (⟨x - 1049, by omega⟩ : Fin 4)
    rwa [show 1049 + (x - 1049) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrrlrrrr (⟨x - 1053, by omega⟩ : Fin 5)
    rwa [show 1053 + (x - 1053) = x by omega] at hh

theorem adjacencyChecksrrrlrr (x : ℕ) (hl : 1040 ≤ x) (hh : x < 1058) :
    columnAdjOK x = true := by
  by_cases cut : x < 1049
  ·
    exact adjacencyChecksrrrlrrl x hl cut
  ·
    exact adjacencyChecksrrrlrrr x (by omega) hh

theorem adjacencyChecksrrrlr (x : ℕ) (hl : 1022 ≤ x) (hh : x < 1058) :
    columnAdjOK x = true := by
  by_cases cut : x < 1040
  ·
    exact adjacencyChecksrrrlrl x hl cut
  ·
    exact adjacencyChecksrrrlrr x (by omega) hh

theorem adjacencyChecksrrrl (x : ℕ) (hl : 987 ≤ x) (hh : x < 1058) :
    columnAdjOK x = true := by
  by_cases cut : x < 1022
  ·
    exact adjacencyChecksrrrll x hl cut
  ·
    exact adjacencyChecksrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrrlll : ∀ x : Fin 8, columnAdjOK (1058 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrrllrl : ∀ x : Fin 4, columnAdjOK (1066 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrrllrr : ∀ x : Fin 5, columnAdjOK (1070 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrrrllr (x : ℕ) (hl : 1066 ≤ x) (hh : x < 1075) :
    columnAdjOK x = true := by
  by_cases cut : x < 1070
  ·
    have hh := adjacencyChecksrrrrllrl (⟨x - 1066, by omega⟩ : Fin 4)
    rwa [show 1066 + (x - 1066) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrrrllrr (⟨x - 1070, by omega⟩ : Fin 5)
    rwa [show 1070 + (x - 1070) = x by omega] at hh

theorem adjacencyChecksrrrrll (x : ℕ) (hl : 1058 ≤ x) (hh : x < 1075) :
    columnAdjOK x = true := by
  by_cases cut : x < 1066
  ·
    have hh := adjacencyChecksrrrrlll (⟨x - 1058, by omega⟩ : Fin 8)
    rwa [show 1058 + (x - 1058) = x by omega] at hh
  ·
    exact adjacencyChecksrrrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrrlrll : ∀ x : Fin 4, columnAdjOK (1075 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrrlrlr : ∀ x : Fin 5, columnAdjOK (1079 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrrrlrl (x : ℕ) (hl : 1075 ≤ x) (hh : x < 1084) :
    columnAdjOK x = true := by
  by_cases cut : x < 1079
  ·
    have hh := adjacencyChecksrrrrlrll (⟨x - 1075, by omega⟩ : Fin 4)
    rwa [show 1075 + (x - 1075) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrrrlrlr (⟨x - 1079, by omega⟩ : Fin 5)
    rwa [show 1079 + (x - 1079) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrrlrrl : ∀ x : Fin 4, columnAdjOK (1084 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrrlrrr : ∀ x : Fin 5, columnAdjOK (1088 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrrrlrr (x : ℕ) (hl : 1084 ≤ x) (hh : x < 1093) :
    columnAdjOK x = true := by
  by_cases cut : x < 1088
  ·
    have hh := adjacencyChecksrrrrlrrl (⟨x - 1084, by omega⟩ : Fin 4)
    rwa [show 1084 + (x - 1084) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrrrlrrr (⟨x - 1088, by omega⟩ : Fin 5)
    rwa [show 1088 + (x - 1088) = x by omega] at hh

theorem adjacencyChecksrrrrlr (x : ℕ) (hl : 1075 ≤ x) (hh : x < 1093) :
    columnAdjOK x = true := by
  by_cases cut : x < 1084
  ·
    exact adjacencyChecksrrrrlrl x hl cut
  ·
    exact adjacencyChecksrrrrlrr x (by omega) hh

theorem adjacencyChecksrrrrl (x : ℕ) (hl : 1058 ≤ x) (hh : x < 1093) :
    columnAdjOK x = true := by
  by_cases cut : x < 1075
  ·
    exact adjacencyChecksrrrrll x hl cut
  ·
    exact adjacencyChecksrrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrrrlll : ∀ x : Fin 4, columnAdjOK (1093 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrrrllr : ∀ x : Fin 5, columnAdjOK (1097 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrrrrll (x : ℕ) (hl : 1093 ≤ x) (hh : x < 1102) :
    columnAdjOK x = true := by
  by_cases cut : x < 1097
  ·
    have hh := adjacencyChecksrrrrrlll (⟨x - 1093, by omega⟩ : Fin 4)
    rwa [show 1093 + (x - 1093) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrrrrllr (⟨x - 1097, by omega⟩ : Fin 5)
    rwa [show 1097 + (x - 1097) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrrrlrl : ∀ x : Fin 4, columnAdjOK (1102 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrrrlrr : ∀ x : Fin 5, columnAdjOK (1106 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrrrrlr (x : ℕ) (hl : 1102 ≤ x) (hh : x < 1111) :
    columnAdjOK x = true := by
  by_cases cut : x < 1106
  ·
    have hh := adjacencyChecksrrrrrlrl (⟨x - 1102, by omega⟩ : Fin 4)
    rwa [show 1102 + (x - 1102) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrrrrlrr (⟨x - 1106, by omega⟩ : Fin 5)
    rwa [show 1106 + (x - 1106) = x by omega] at hh

theorem adjacencyChecksrrrrrl (x : ℕ) (hl : 1093 ≤ x) (hh : x < 1111) :
    columnAdjOK x = true := by
  by_cases cut : x < 1102
  ·
    exact adjacencyChecksrrrrrll x hl cut
  ·
    exact adjacencyChecksrrrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrrrrll : ∀ x : Fin 4, columnAdjOK (1111 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrrrrlr : ∀ x : Fin 5, columnAdjOK (1115 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrrrrrl (x : ℕ) (hl : 1111 ≤ x) (hh : x < 1120) :
    columnAdjOK x = true := by
  by_cases cut : x < 1115
  ·
    have hh := adjacencyChecksrrrrrrll (⟨x - 1111, by omega⟩ : Fin 4)
    rwa [show 1111 + (x - 1111) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrrrrrlr (⟨x - 1115, by omega⟩ : Fin 5)
    rwa [show 1115 + (x - 1115) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrrrrrl : ∀ x : Fin 4, columnAdjOK (1120 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem adjacencyChecksrrrrrrrr : ∀ x : Fin 5, columnAdjOK (1124 + x.val) = true := by
  decide +kernel

theorem adjacencyChecksrrrrrrr (x : ℕ) (hl : 1120 ≤ x) (hh : x < 1129) :
    columnAdjOK x = true := by
  by_cases cut : x < 1124
  ·
    have hh := adjacencyChecksrrrrrrrl (⟨x - 1120, by omega⟩ : Fin 4)
    rwa [show 1120 + (x - 1120) = x by omega] at hh
  ·
    have hh := adjacencyChecksrrrrrrrr (⟨x - 1124, by omega⟩ : Fin 5)
    rwa [show 1124 + (x - 1124) = x by omega] at hh

theorem adjacencyChecksrrrrrr (x : ℕ) (hl : 1111 ≤ x) (hh : x < 1129) :
    columnAdjOK x = true := by
  by_cases cut : x < 1120
  ·
    exact adjacencyChecksrrrrrrl x hl cut
  ·
    exact adjacencyChecksrrrrrrr x (by omega) hh

theorem adjacencyChecksrrrrr (x : ℕ) (hl : 1093 ≤ x) (hh : x < 1129) :
    columnAdjOK x = true := by
  by_cases cut : x < 1111
  ·
    exact adjacencyChecksrrrrrl x hl cut
  ·
    exact adjacencyChecksrrrrrr x (by omega) hh

theorem adjacencyChecksrrrr (x : ℕ) (hl : 1058 ≤ x) (hh : x < 1129) :
    columnAdjOK x = true := by
  by_cases cut : x < 1093
  ·
    exact adjacencyChecksrrrrl x hl cut
  ·
    exact adjacencyChecksrrrrr x (by omega) hh

theorem adjacencyChecksrrr (x : ℕ) (hl : 987 ≤ x) (hh : x < 1129) :
    columnAdjOK x = true := by
  by_cases cut : x < 1058
  ·
    exact adjacencyChecksrrrl x hl cut
  ·
    exact adjacencyChecksrrrr x (by omega) hh

theorem adjacencyChecksrr (x : ℕ) (hl : 846 ≤ x) (hh : x < 1129) :
    columnAdjOK x = true := by
  by_cases cut : x < 987
  ·
    exact adjacencyChecksrrl x hl cut
  ·
    exact adjacencyChecksrrr x (by omega) hh

theorem adjacencyChecksr (x : ℕ) (hl : 564 ≤ x) (hh : x < 1129) :
    columnAdjOK x = true := by
  by_cases cut : x < 846
  ·
    exact adjacencyChecksrl x hl cut
  ·
    exact adjacencyChecksrr x (by omega) hh

theorem adjacencyChecks (x : ℕ) (hl : 0 ≤ x) (hh : x < 1129) :
    columnAdjOK x = true := by
  by_cases cut : x < 564
  ·
    exact adjacencyChecksl x hl cut
  ·
    exact adjacencyChecksr x (by omega) hh

theorem certifiedAdjacency (x : Fin 1129) : columnAdjOK x.val = true :=
  adjacencyChecks x.val (Nat.zero_le _) x.isLt

end JR13
