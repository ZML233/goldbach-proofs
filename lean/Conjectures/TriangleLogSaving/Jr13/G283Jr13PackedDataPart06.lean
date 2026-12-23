import Conjectures.TriangleLogSaving.Jr13.G283Jr13PackedDataPart05

namespace JR13
open Finset

theorem packedRootChecksrlrrrlrl (x : ℕ) (hl : 822 ≤ x) (hh : x < 826) :
    fullRoot x = true := by
  by_cases cut : x < 824
  ·
    exact packedRootChecksrlrrrlrll x hl cut
  ·
    exact packedRootChecksrlrrrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrlrrll : ∀ x : Fin 1, fullRoot (826 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot826

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrlrrlr : ∀ x : Fin 1, fullRoot (827 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrrrlrrl (x : ℕ) (hl : 826 ≤ x) (hh : x < 828) :
    fullRoot x = true := by
  by_cases cut : x < 827
  ·
    have hh := packedRootChecksrlrrrlrrll (⟨x - 826, by omega⟩ : Fin 1)
    rwa [show 826 + (x - 826) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrrlrrlr (⟨x - 827, by omega⟩ : Fin 1)
    rwa [show 827 + (x - 827) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrlrrrl : ∀ x : Fin 1, fullRoot (828 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrlrrrrl : ∀ x : Fin 1, fullRoot (829 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot829

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrlrrrrr : ∀ x : Fin 1, fullRoot (830 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrrrlrrrr (x : ℕ) (hl : 829 ≤ x) (hh : x < 831) :
    fullRoot x = true := by
  by_cases cut : x < 830
  ·
    have hh := packedRootChecksrlrrrlrrrrl (⟨x - 829, by omega⟩ : Fin 1)
    rwa [show 829 + (x - 829) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrrlrrrrr (⟨x - 830, by omega⟩ : Fin 1)
    rwa [show 830 + (x - 830) = x by omega] at hh

theorem packedRootChecksrlrrrlrrr (x : ℕ) (hl : 828 ≤ x) (hh : x < 831) :
    fullRoot x = true := by
  by_cases cut : x < 829
  ·
    have hh := packedRootChecksrlrrrlrrrl (⟨x - 828, by omega⟩ : Fin 1)
    rwa [show 828 + (x - 828) = x by omega] at hh
  ·
    exact packedRootChecksrlrrrlrrrr x (by omega) hh

theorem packedRootChecksrlrrrlrr (x : ℕ) (hl : 826 ≤ x) (hh : x < 831) :
    fullRoot x = true := by
  by_cases cut : x < 828
  ·
    exact packedRootChecksrlrrrlrrl x hl cut
  ·
    exact packedRootChecksrlrrrlrrr x (by omega) hh

theorem packedRootChecksrlrrrlr (x : ℕ) (hl : 822 ≤ x) (hh : x < 831) :
    fullRoot x = true := by
  by_cases cut : x < 826
  ·
    exact packedRootChecksrlrrrlrl x hl cut
  ·
    exact packedRootChecksrlrrrlrr x (by omega) hh

theorem packedRootChecksrlrrrl (x : ℕ) (hl : 813 ≤ x) (hh : x < 831) :
    fullRoot x = true := by
  by_cases cut : x < 822
  ·
    exact packedRootChecksrlrrrll x hl cut
  ·
    exact packedRootChecksrlrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrrllll : ∀ x : Fin 1, fullRoot (831 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot831

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrrlllr : ∀ x : Fin 1, fullRoot (832 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot832

theorem packedRootChecksrlrrrrlll (x : ℕ) (hl : 831 ≤ x) (hh : x < 833) :
    fullRoot x = true := by
  by_cases cut : x < 832
  ·
    have hh := packedRootChecksrlrrrrllll (⟨x - 831, by omega⟩ : Fin 1)
    rwa [show 831 + (x - 831) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrrrlllr (⟨x - 832, by omega⟩ : Fin 1)
    rwa [show 832 + (x - 832) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrrllrl : ∀ x : Fin 1, fullRoot (833 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot833

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrrllrr : ∀ x : Fin 1, fullRoot (834 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrrrrllr (x : ℕ) (hl : 833 ≤ x) (hh : x < 835) :
    fullRoot x = true := by
  by_cases cut : x < 834
  ·
    have hh := packedRootChecksrlrrrrllrl (⟨x - 833, by omega⟩ : Fin 1)
    rwa [show 833 + (x - 833) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrrrllrr (⟨x - 834, by omega⟩ : Fin 1)
    rwa [show 834 + (x - 834) = x by omega] at hh

theorem packedRootChecksrlrrrrll (x : ℕ) (hl : 831 ≤ x) (hh : x < 835) :
    fullRoot x = true := by
  by_cases cut : x < 833
  ·
    exact packedRootChecksrlrrrrlll x hl cut
  ·
    exact packedRootChecksrlrrrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrrlrll : ∀ x : Fin 1, fullRoot (835 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot835

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrrlrlr : ∀ x : Fin 1, fullRoot (836 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrrrrlrl (x : ℕ) (hl : 835 ≤ x) (hh : x < 837) :
    fullRoot x = true := by
  by_cases cut : x < 836
  ·
    have hh := packedRootChecksrlrrrrlrll (⟨x - 835, by omega⟩ : Fin 1)
    rwa [show 835 + (x - 835) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrrrlrlr (⟨x - 836, by omega⟩ : Fin 1)
    rwa [show 836 + (x - 836) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrrlrrl : ∀ x : Fin 1, fullRoot (837 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot837

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrrlrrrl : ∀ x : Fin 1, fullRoot (838 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot838

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrrlrrrr : ∀ x : Fin 1, fullRoot (839 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrrrrlrrr (x : ℕ) (hl : 838 ≤ x) (hh : x < 840) :
    fullRoot x = true := by
  by_cases cut : x < 839
  ·
    have hh := packedRootChecksrlrrrrlrrrl (⟨x - 838, by omega⟩ : Fin 1)
    rwa [show 838 + (x - 838) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrrrlrrrr (⟨x - 839, by omega⟩ : Fin 1)
    rwa [show 839 + (x - 839) = x by omega] at hh

theorem packedRootChecksrlrrrrlrr (x : ℕ) (hl : 837 ≤ x) (hh : x < 840) :
    fullRoot x = true := by
  by_cases cut : x < 838
  ·
    have hh := packedRootChecksrlrrrrlrrl (⟨x - 837, by omega⟩ : Fin 1)
    rwa [show 837 + (x - 837) = x by omega] at hh
  ·
    exact packedRootChecksrlrrrrlrrr x (by omega) hh

theorem packedRootChecksrlrrrrlr (x : ℕ) (hl : 835 ≤ x) (hh : x < 840) :
    fullRoot x = true := by
  by_cases cut : x < 837
  ·
    exact packedRootChecksrlrrrrlrl x hl cut
  ·
    exact packedRootChecksrlrrrrlrr x (by omega) hh

theorem packedRootChecksrlrrrrl (x : ℕ) (hl : 831 ≤ x) (hh : x < 840) :
    fullRoot x = true := by
  by_cases cut : x < 835
  ·
    exact packedRootChecksrlrrrrll x hl cut
  ·
    exact packedRootChecksrlrrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrrrlll : ∀ x : Fin 1, fullRoot (840 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot840

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrrrllr : ∀ x : Fin 1, fullRoot (841 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrrrrrll (x : ℕ) (hl : 840 ≤ x) (hh : x < 842) :
    fullRoot x = true := by
  by_cases cut : x < 841
  ·
    have hh := packedRootChecksrlrrrrrlll (⟨x - 840, by omega⟩ : Fin 1)
    rwa [show 840 + (x - 840) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrrrrllr (⟨x - 841, by omega⟩ : Fin 1)
    rwa [show 841 + (x - 841) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrrrlrl : ∀ x : Fin 1, fullRoot (842 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrrrlrr : ∀ x : Fin 1, fullRoot (843 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot843

theorem packedRootChecksrlrrrrrlr (x : ℕ) (hl : 842 ≤ x) (hh : x < 844) :
    fullRoot x = true := by
  by_cases cut : x < 843
  ·
    have hh := packedRootChecksrlrrrrrlrl (⟨x - 842, by omega⟩ : Fin 1)
    rwa [show 842 + (x - 842) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrrrrlrr (⟨x - 843, by omega⟩ : Fin 1)
    rwa [show 843 + (x - 843) = x by omega] at hh

theorem packedRootChecksrlrrrrrl (x : ℕ) (hl : 840 ≤ x) (hh : x < 844) :
    fullRoot x = true := by
  by_cases cut : x < 842
  ·
    exact packedRootChecksrlrrrrrll x hl cut
  ·
    exact packedRootChecksrlrrrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrrrrll : ∀ x : Fin 1, fullRoot (844 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot844

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrrrrlr : ∀ x : Fin 1, fullRoot (845 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrrrrrrl (x : ℕ) (hl : 844 ≤ x) (hh : x < 846) :
    fullRoot x = true := by
  by_cases cut : x < 845
  ·
    have hh := packedRootChecksrlrrrrrrll (⟨x - 844, by omega⟩ : Fin 1)
    rwa [show 844 + (x - 844) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrrrrrlr (⟨x - 845, by omega⟩ : Fin 1)
    rwa [show 845 + (x - 845) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrrrrrl : ∀ x : Fin 1, fullRoot (846 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrrrrrrl : ∀ x : Fin 1, fullRoot (847 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrlrrrrrrrrr : ∀ x : Fin 1, fullRoot (848 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrlrrrrrrrr (x : ℕ) (hl : 847 ≤ x) (hh : x < 849) :
    fullRoot x = true := by
  by_cases cut : x < 848
  ·
    have hh := packedRootChecksrlrrrrrrrrl (⟨x - 847, by omega⟩ : Fin 1)
    rwa [show 847 + (x - 847) = x by omega] at hh
  ·
    have hh := packedRootChecksrlrrrrrrrrr (⟨x - 848, by omega⟩ : Fin 1)
    rwa [show 848 + (x - 848) = x by omega] at hh

theorem packedRootChecksrlrrrrrrr (x : ℕ) (hl : 846 ≤ x) (hh : x < 849) :
    fullRoot x = true := by
  by_cases cut : x < 847
  ·
    have hh := packedRootChecksrlrrrrrrrl (⟨x - 846, by omega⟩ : Fin 1)
    rwa [show 846 + (x - 846) = x by omega] at hh
  ·
    exact packedRootChecksrlrrrrrrrr x (by omega) hh

theorem packedRootChecksrlrrrrrr (x : ℕ) (hl : 844 ≤ x) (hh : x < 849) :
    fullRoot x = true := by
  by_cases cut : x < 846
  ·
    exact packedRootChecksrlrrrrrrl x hl cut
  ·
    exact packedRootChecksrlrrrrrrr x (by omega) hh

theorem packedRootChecksrlrrrrr (x : ℕ) (hl : 840 ≤ x) (hh : x < 849) :
    fullRoot x = true := by
  by_cases cut : x < 844
  ·
    exact packedRootChecksrlrrrrrl x hl cut
  ·
    exact packedRootChecksrlrrrrrr x (by omega) hh

theorem packedRootChecksrlrrrr (x : ℕ) (hl : 831 ≤ x) (hh : x < 849) :
    fullRoot x = true := by
  by_cases cut : x < 840
  ·
    exact packedRootChecksrlrrrrl x hl cut
  ·
    exact packedRootChecksrlrrrrr x (by omega) hh

theorem packedRootChecksrlrrr (x : ℕ) (hl : 813 ≤ x) (hh : x < 849) :
    fullRoot x = true := by
  by_cases cut : x < 831
  ·
    exact packedRootChecksrlrrrl x hl cut
  ·
    exact packedRootChecksrlrrrr x (by omega) hh

theorem packedRootChecksrlrr (x : ℕ) (hl : 778 ≤ x) (hh : x < 849) :
    fullRoot x = true := by
  by_cases cut : x < 813
  ·
    exact packedRootChecksrlrrl x hl cut
  ·
    exact packedRootChecksrlrrr x (by omega) hh

theorem packedRootChecksrlr (x : ℕ) (hl : 707 ≤ x) (hh : x < 849) :
    fullRoot x = true := by
  by_cases cut : x < 778
  ·
    exact packedRootChecksrlrl x hl cut
  ·
    exact packedRootChecksrlrr x (by omega) hh

theorem packedRootChecksrl (x : ℕ) (hl : 566 ≤ x) (hh : x < 849) :
    fullRoot x = true := by
  by_cases cut : x < 707
  ·
    exact packedRootChecksrll x hl cut
  ·
    exact packedRootChecksrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllllllll : ∀ x : Fin 1, fullRoot (849 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlllllllr : ∀ x : Fin 1, fullRoot (850 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlllllll (x : ℕ) (hl : 849 ≤ x) (hh : x < 851) :
    fullRoot x = true := by
  by_cases cut : x < 850
  ·
    have hh := packedRootChecksrrllllllll (⟨x - 849, by omega⟩ : Fin 1)
    rwa [show 849 + (x - 849) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlllllllr (⟨x - 850, by omega⟩ : Fin 1)
    rwa [show 850 + (x - 850) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllllllrl : ∀ x : Fin 1, fullRoot (851 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot851

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllllllrr : ∀ x : Fin 1, fullRoot (852 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrllllllr (x : ℕ) (hl : 851 ≤ x) (hh : x < 853) :
    fullRoot x = true := by
  by_cases cut : x < 852
  ·
    have hh := packedRootChecksrrllllllrl (⟨x - 851, by omega⟩ : Fin 1)
    rwa [show 851 + (x - 851) = x by omega] at hh
  ·
    have hh := packedRootChecksrrllllllrr (⟨x - 852, by omega⟩ : Fin 1)
    rwa [show 852 + (x - 852) = x by omega] at hh

theorem packedRootChecksrrllllll (x : ℕ) (hl : 849 ≤ x) (hh : x < 853) :
    fullRoot x = true := by
  by_cases cut : x < 851
  ·
    exact packedRootChecksrrlllllll x hl cut
  ·
    exact packedRootChecksrrllllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlllllrll : ∀ x : Fin 1, fullRoot (853 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot853

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlllllrlr : ∀ x : Fin 1, fullRoot (854 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlllllrl (x : ℕ) (hl : 853 ≤ x) (hh : x < 855) :
    fullRoot x = true := by
  by_cases cut : x < 854
  ·
    have hh := packedRootChecksrrlllllrll (⟨x - 853, by omega⟩ : Fin 1)
    rwa [show 853 + (x - 853) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlllllrlr (⟨x - 854, by omega⟩ : Fin 1)
    rwa [show 854 + (x - 854) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlllllrrl : ∀ x : Fin 1, fullRoot (855 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlllllrrr : ∀ x : Fin 1, fullRoot (856 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot856

theorem packedRootChecksrrlllllrr (x : ℕ) (hl : 855 ≤ x) (hh : x < 857) :
    fullRoot x = true := by
  by_cases cut : x < 856
  ·
    have hh := packedRootChecksrrlllllrrl (⟨x - 855, by omega⟩ : Fin 1)
    rwa [show 855 + (x - 855) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlllllrrr (⟨x - 856, by omega⟩ : Fin 1)
    rwa [show 856 + (x - 856) = x by omega] at hh

theorem packedRootChecksrrlllllr (x : ℕ) (hl : 853 ≤ x) (hh : x < 857) :
    fullRoot x = true := by
  by_cases cut : x < 855
  ·
    exact packedRootChecksrrlllllrl x hl cut
  ·
    exact packedRootChecksrrlllllrr x (by omega) hh

theorem packedRootChecksrrlllll (x : ℕ) (hl : 849 ≤ x) (hh : x < 857) :
    fullRoot x = true := by
  by_cases cut : x < 853
  ·
    exact packedRootChecksrrllllll x hl cut
  ·
    exact packedRootChecksrrlllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllllrlll : ∀ x : Fin 1, fullRoot (857 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllllrllr : ∀ x : Fin 1, fullRoot (858 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrllllrll (x : ℕ) (hl : 857 ≤ x) (hh : x < 859) :
    fullRoot x = true := by
  by_cases cut : x < 858
  ·
    have hh := packedRootChecksrrllllrlll (⟨x - 857, by omega⟩ : Fin 1)
    rwa [show 857 + (x - 857) = x by omega] at hh
  ·
    have hh := packedRootChecksrrllllrllr (⟨x - 858, by omega⟩ : Fin 1)
    rwa [show 858 + (x - 858) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllllrlrl : ∀ x : Fin 1, fullRoot (859 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllllrlrr : ∀ x : Fin 1, fullRoot (860 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrllllrlr (x : ℕ) (hl : 859 ≤ x) (hh : x < 861) :
    fullRoot x = true := by
  by_cases cut : x < 860
  ·
    have hh := packedRootChecksrrllllrlrl (⟨x - 859, by omega⟩ : Fin 1)
    rwa [show 859 + (x - 859) = x by omega] at hh
  ·
    have hh := packedRootChecksrrllllrlrr (⟨x - 860, by omega⟩ : Fin 1)
    rwa [show 860 + (x - 860) = x by omega] at hh

theorem packedRootChecksrrllllrl (x : ℕ) (hl : 857 ≤ x) (hh : x < 861) :
    fullRoot x = true := by
  by_cases cut : x < 859
  ·
    exact packedRootChecksrrllllrll x hl cut
  ·
    exact packedRootChecksrrllllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllllrrll : ∀ x : Fin 1, fullRoot (861 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot861

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllllrrlr : ∀ x : Fin 1, fullRoot (862 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrllllrrl (x : ℕ) (hl : 861 ≤ x) (hh : x < 863) :
    fullRoot x = true := by
  by_cases cut : x < 862
  ·
    have hh := packedRootChecksrrllllrrll (⟨x - 861, by omega⟩ : Fin 1)
    rwa [show 861 + (x - 861) = x by omega] at hh
  ·
    have hh := packedRootChecksrrllllrrlr (⟨x - 862, by omega⟩ : Fin 1)
    rwa [show 862 + (x - 862) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllllrrrl : ∀ x : Fin 1, fullRoot (863 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllllrrrrl : ∀ x : Fin 1, fullRoot (864 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot864

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllllrrrrr : ∀ x : Fin 1, fullRoot (865 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot865

theorem packedRootChecksrrllllrrrr (x : ℕ) (hl : 864 ≤ x) (hh : x < 866) :
    fullRoot x = true := by
  by_cases cut : x < 865
  ·
    have hh := packedRootChecksrrllllrrrrl (⟨x - 864, by omega⟩ : Fin 1)
    rwa [show 864 + (x - 864) = x by omega] at hh
  ·
    have hh := packedRootChecksrrllllrrrrr (⟨x - 865, by omega⟩ : Fin 1)
    rwa [show 865 + (x - 865) = x by omega] at hh

theorem packedRootChecksrrllllrrr (x : ℕ) (hl : 863 ≤ x) (hh : x < 866) :
    fullRoot x = true := by
  by_cases cut : x < 864
  ·
    have hh := packedRootChecksrrllllrrrl (⟨x - 863, by omega⟩ : Fin 1)
    rwa [show 863 + (x - 863) = x by omega] at hh
  ·
    exact packedRootChecksrrllllrrrr x (by omega) hh

theorem packedRootChecksrrllllrr (x : ℕ) (hl : 861 ≤ x) (hh : x < 866) :
    fullRoot x = true := by
  by_cases cut : x < 863
  ·
    exact packedRootChecksrrllllrrl x hl cut
  ·
    exact packedRootChecksrrllllrrr x (by omega) hh

theorem packedRootChecksrrllllr (x : ℕ) (hl : 857 ≤ x) (hh : x < 866) :
    fullRoot x = true := by
  by_cases cut : x < 861
  ·
    exact packedRootChecksrrllllrl x hl cut
  ·
    exact packedRootChecksrrllllrr x (by omega) hh

theorem packedRootChecksrrllll (x : ℕ) (hl : 849 ≤ x) (hh : x < 866) :
    fullRoot x = true := by
  by_cases cut : x < 857
  ·
    exact packedRootChecksrrlllll x hl cut
  ·
    exact packedRootChecksrrllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlllrllll : ∀ x : Fin 1, fullRoot (866 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlllrlllr : ∀ x : Fin 1, fullRoot (867 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlllrlll (x : ℕ) (hl : 866 ≤ x) (hh : x < 868) :
    fullRoot x = true := by
  by_cases cut : x < 867
  ·
    have hh := packedRootChecksrrlllrllll (⟨x - 866, by omega⟩ : Fin 1)
    rwa [show 866 + (x - 866) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlllrlllr (⟨x - 867, by omega⟩ : Fin 1)
    rwa [show 867 + (x - 867) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlllrllrl : ∀ x : Fin 1, fullRoot (868 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot868

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlllrllrr : ∀ x : Fin 1, fullRoot (869 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlllrllr (x : ℕ) (hl : 868 ≤ x) (hh : x < 870) :
    fullRoot x = true := by
  by_cases cut : x < 869
  ·
    have hh := packedRootChecksrrlllrllrl (⟨x - 868, by omega⟩ : Fin 1)
    rwa [show 868 + (x - 868) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlllrllrr (⟨x - 869, by omega⟩ : Fin 1)
    rwa [show 869 + (x - 869) = x by omega] at hh

theorem packedRootChecksrrlllrll (x : ℕ) (hl : 866 ≤ x) (hh : x < 870) :
    fullRoot x = true := by
  by_cases cut : x < 868
  ·
    exact packedRootChecksrrlllrlll x hl cut
  ·
    exact packedRootChecksrrlllrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlllrlrll : ∀ x : Fin 1, fullRoot (870 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot870

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlllrlrlr : ∀ x : Fin 1, fullRoot (871 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlllrlrl (x : ℕ) (hl : 870 ≤ x) (hh : x < 872) :
    fullRoot x = true := by
  by_cases cut : x < 871
  ·
    have hh := packedRootChecksrrlllrlrll (⟨x - 870, by omega⟩ : Fin 1)
    rwa [show 870 + (x - 870) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlllrlrlr (⟨x - 871, by omega⟩ : Fin 1)
    rwa [show 871 + (x - 871) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlllrlrrl : ∀ x : Fin 1, fullRoot (872 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlllrlrrrl : ∀ x : Fin 1, fullRoot (873 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlllrlrrrr : ∀ x : Fin 1, fullRoot (874 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlllrlrrr (x : ℕ) (hl : 873 ≤ x) (hh : x < 875) :
    fullRoot x = true := by
  by_cases cut : x < 874
  ·
    have hh := packedRootChecksrrlllrlrrrl (⟨x - 873, by omega⟩ : Fin 1)
    rwa [show 873 + (x - 873) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlllrlrrrr (⟨x - 874, by omega⟩ : Fin 1)
    rwa [show 874 + (x - 874) = x by omega] at hh

theorem packedRootChecksrrlllrlrr (x : ℕ) (hl : 872 ≤ x) (hh : x < 875) :
    fullRoot x = true := by
  by_cases cut : x < 873
  ·
    have hh := packedRootChecksrrlllrlrrl (⟨x - 872, by omega⟩ : Fin 1)
    rwa [show 872 + (x - 872) = x by omega] at hh
  ·
    exact packedRootChecksrrlllrlrrr x (by omega) hh

theorem packedRootChecksrrlllrlr (x : ℕ) (hl : 870 ≤ x) (hh : x < 875) :
    fullRoot x = true := by
  by_cases cut : x < 872
  ·
    exact packedRootChecksrrlllrlrl x hl cut
  ·
    exact packedRootChecksrrlllrlrr x (by omega) hh

theorem packedRootChecksrrlllrl (x : ℕ) (hl : 866 ≤ x) (hh : x < 875) :
    fullRoot x = true := by
  by_cases cut : x < 870
  ·
    exact packedRootChecksrrlllrll x hl cut
  ·
    exact packedRootChecksrrlllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlllrrlll : ∀ x : Fin 1, fullRoot (875 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlllrrllr : ∀ x : Fin 1, fullRoot (876 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlllrrll (x : ℕ) (hl : 875 ≤ x) (hh : x < 877) :
    fullRoot x = true := by
  by_cases cut : x < 876
  ·
    have hh := packedRootChecksrrlllrrlll (⟨x - 875, by omega⟩ : Fin 1)
    rwa [show 875 + (x - 875) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlllrrllr (⟨x - 876, by omega⟩ : Fin 1)
    rwa [show 876 + (x - 876) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlllrrlrl : ∀ x : Fin 1, fullRoot (877 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlllrrlrr : ∀ x : Fin 1, fullRoot (878 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot878

theorem packedRootChecksrrlllrrlr (x : ℕ) (hl : 877 ≤ x) (hh : x < 879) :
    fullRoot x = true := by
  by_cases cut : x < 878
  ·
    have hh := packedRootChecksrrlllrrlrl (⟨x - 877, by omega⟩ : Fin 1)
    rwa [show 877 + (x - 877) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlllrrlrr (⟨x - 878, by omega⟩ : Fin 1)
    rwa [show 878 + (x - 878) = x by omega] at hh

theorem packedRootChecksrrlllrrl (x : ℕ) (hl : 875 ≤ x) (hh : x < 879) :
    fullRoot x = true := by
  by_cases cut : x < 877
  ·
    exact packedRootChecksrrlllrrll x hl cut
  ·
    exact packedRootChecksrrlllrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlllrrrll : ∀ x : Fin 1, fullRoot (879 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlllrrrlr : ∀ x : Fin 1, fullRoot (880 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot880

theorem packedRootChecksrrlllrrrl (x : ℕ) (hl : 879 ≤ x) (hh : x < 881) :
    fullRoot x = true := by
  by_cases cut : x < 880
  ·
    have hh := packedRootChecksrrlllrrrll (⟨x - 879, by omega⟩ : Fin 1)
    rwa [show 879 + (x - 879) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlllrrrlr (⟨x - 880, by omega⟩ : Fin 1)
    rwa [show 880 + (x - 880) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlllrrrrl : ∀ x : Fin 1, fullRoot (881 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlllrrrrrl : ∀ x : Fin 1, fullRoot (882 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlllrrrrrr : ∀ x : Fin 1, fullRoot (883 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlllrrrrr (x : ℕ) (hl : 882 ≤ x) (hh : x < 884) :
    fullRoot x = true := by
  by_cases cut : x < 883
  ·
    have hh := packedRootChecksrrlllrrrrrl (⟨x - 882, by omega⟩ : Fin 1)
    rwa [show 882 + (x - 882) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlllrrrrrr (⟨x - 883, by omega⟩ : Fin 1)
    rwa [show 883 + (x - 883) = x by omega] at hh

theorem packedRootChecksrrlllrrrr (x : ℕ) (hl : 881 ≤ x) (hh : x < 884) :
    fullRoot x = true := by
  by_cases cut : x < 882
  ·
    have hh := packedRootChecksrrlllrrrrl (⟨x - 881, by omega⟩ : Fin 1)
    rwa [show 881 + (x - 881) = x by omega] at hh
  ·
    exact packedRootChecksrrlllrrrrr x (by omega) hh

theorem packedRootChecksrrlllrrr (x : ℕ) (hl : 879 ≤ x) (hh : x < 884) :
    fullRoot x = true := by
  by_cases cut : x < 881
  ·
    exact packedRootChecksrrlllrrrl x hl cut
  ·
    exact packedRootChecksrrlllrrrr x (by omega) hh

theorem packedRootChecksrrlllrr (x : ℕ) (hl : 875 ≤ x) (hh : x < 884) :
    fullRoot x = true := by
  by_cases cut : x < 879
  ·
    exact packedRootChecksrrlllrrl x hl cut
  ·
    exact packedRootChecksrrlllrrr x (by omega) hh

theorem packedRootChecksrrlllr (x : ℕ) (hl : 866 ≤ x) (hh : x < 884) :
    fullRoot x = true := by
  by_cases cut : x < 875
  ·
    exact packedRootChecksrrlllrl x hl cut
  ·
    exact packedRootChecksrrlllrr x (by omega) hh

theorem packedRootChecksrrlll (x : ℕ) (hl : 849 ≤ x) (hh : x < 884) :
    fullRoot x = true := by
  by_cases cut : x < 866
  ·
    exact packedRootChecksrrllll x hl cut
  ·
    exact packedRootChecksrrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrlllll : ∀ x : Fin 1, fullRoot (884 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrllllr : ∀ x : Fin 1, fullRoot (885 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrllrllll (x : ℕ) (hl : 884 ≤ x) (hh : x < 886) :
    fullRoot x = true := by
  by_cases cut : x < 885
  ·
    have hh := packedRootChecksrrllrlllll (⟨x - 884, by omega⟩ : Fin 1)
    rwa [show 884 + (x - 884) = x by omega] at hh
  ·
    have hh := packedRootChecksrrllrllllr (⟨x - 885, by omega⟩ : Fin 1)
    rwa [show 885 + (x - 885) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrlllrl : ∀ x : Fin 1, fullRoot (886 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot886

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrlllrr : ∀ x : Fin 1, fullRoot (887 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrllrlllr (x : ℕ) (hl : 886 ≤ x) (hh : x < 888) :
    fullRoot x = true := by
  by_cases cut : x < 887
  ·
    have hh := packedRootChecksrrllrlllrl (⟨x - 886, by omega⟩ : Fin 1)
    rwa [show 886 + (x - 886) = x by omega] at hh
  ·
    have hh := packedRootChecksrrllrlllrr (⟨x - 887, by omega⟩ : Fin 1)
    rwa [show 887 + (x - 887) = x by omega] at hh

theorem packedRootChecksrrllrlll (x : ℕ) (hl : 884 ≤ x) (hh : x < 888) :
    fullRoot x = true := by
  by_cases cut : x < 886
  ·
    exact packedRootChecksrrllrllll x hl cut
  ·
    exact packedRootChecksrrllrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrllrll : ∀ x : Fin 1, fullRoot (888 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrllrlr : ∀ x : Fin 1, fullRoot (889 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot889

theorem packedRootChecksrrllrllrl (x : ℕ) (hl : 888 ≤ x) (hh : x < 890) :
    fullRoot x = true := by
  by_cases cut : x < 889
  ·
    have hh := packedRootChecksrrllrllrll (⟨x - 888, by omega⟩ : Fin 1)
    rwa [show 888 + (x - 888) = x by omega] at hh
  ·
    have hh := packedRootChecksrrllrllrlr (⟨x - 889, by omega⟩ : Fin 1)
    rwa [show 889 + (x - 889) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrllrrl : ∀ x : Fin 1, fullRoot (890 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrllrrrl : ∀ x : Fin 1, fullRoot (891 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrllrrrr : ∀ x : Fin 1, fullRoot (892 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot892

theorem packedRootChecksrrllrllrrr (x : ℕ) (hl : 891 ≤ x) (hh : x < 893) :
    fullRoot x = true := by
  by_cases cut : x < 892
  ·
    have hh := packedRootChecksrrllrllrrrl (⟨x - 891, by omega⟩ : Fin 1)
    rwa [show 891 + (x - 891) = x by omega] at hh
  ·
    have hh := packedRootChecksrrllrllrrrr (⟨x - 892, by omega⟩ : Fin 1)
    rwa [show 892 + (x - 892) = x by omega] at hh

theorem packedRootChecksrrllrllrr (x : ℕ) (hl : 890 ≤ x) (hh : x < 893) :
    fullRoot x = true := by
  by_cases cut : x < 891
  ·
    have hh := packedRootChecksrrllrllrrl (⟨x - 890, by omega⟩ : Fin 1)
    rwa [show 890 + (x - 890) = x by omega] at hh
  ·
    exact packedRootChecksrrllrllrrr x (by omega) hh

theorem packedRootChecksrrllrllr (x : ℕ) (hl : 888 ≤ x) (hh : x < 893) :
    fullRoot x = true := by
  by_cases cut : x < 890
  ·
    exact packedRootChecksrrllrllrl x hl cut
  ·
    exact packedRootChecksrrllrllrr x (by omega) hh

theorem packedRootChecksrrllrll (x : ℕ) (hl : 884 ≤ x) (hh : x < 893) :
    fullRoot x = true := by
  by_cases cut : x < 888
  ·
    exact packedRootChecksrrllrlll x hl cut
  ·
    exact packedRootChecksrrllrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrlrlll : ∀ x : Fin 1, fullRoot (893 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrlrllr : ∀ x : Fin 1, fullRoot (894 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrllrlrll (x : ℕ) (hl : 893 ≤ x) (hh : x < 895) :
    fullRoot x = true := by
  by_cases cut : x < 894
  ·
    have hh := packedRootChecksrrllrlrlll (⟨x - 893, by omega⟩ : Fin 1)
    rwa [show 893 + (x - 893) = x by omega] at hh
  ·
    have hh := packedRootChecksrrllrlrllr (⟨x - 894, by omega⟩ : Fin 1)
    rwa [show 894 + (x - 894) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrlrlrl : ∀ x : Fin 1, fullRoot (895 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot895

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrlrlrr : ∀ x : Fin 1, fullRoot (896 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrllrlrlr (x : ℕ) (hl : 895 ≤ x) (hh : x < 897) :
    fullRoot x = true := by
  by_cases cut : x < 896
  ·
    have hh := packedRootChecksrrllrlrlrl (⟨x - 895, by omega⟩ : Fin 1)
    rwa [show 895 + (x - 895) = x by omega] at hh
  ·
    have hh := packedRootChecksrrllrlrlrr (⟨x - 896, by omega⟩ : Fin 1)
    rwa [show 896 + (x - 896) = x by omega] at hh

theorem packedRootChecksrrllrlrl (x : ℕ) (hl : 893 ≤ x) (hh : x < 897) :
    fullRoot x = true := by
  by_cases cut : x < 895
  ·
    exact packedRootChecksrrllrlrll x hl cut
  ·
    exact packedRootChecksrrllrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrlrrll : ∀ x : Fin 1, fullRoot (897 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrlrrlr : ∀ x : Fin 1, fullRoot (898 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrllrlrrl (x : ℕ) (hl : 897 ≤ x) (hh : x < 899) :
    fullRoot x = true := by
  by_cases cut : x < 898
  ·
    have hh := packedRootChecksrrllrlrrll (⟨x - 897, by omega⟩ : Fin 1)
    rwa [show 897 + (x - 897) = x by omega] at hh
  ·
    have hh := packedRootChecksrrllrlrrlr (⟨x - 898, by omega⟩ : Fin 1)
    rwa [show 898 + (x - 898) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrlrrrl : ∀ x : Fin 1, fullRoot (899 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrlrrrrl : ∀ x : Fin 1, fullRoot (900 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrlrrrrr : ∀ x : Fin 1, fullRoot (901 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrllrlrrrr (x : ℕ) (hl : 900 ≤ x) (hh : x < 902) :
    fullRoot x = true := by
  by_cases cut : x < 901
  ·
    have hh := packedRootChecksrrllrlrrrrl (⟨x - 900, by omega⟩ : Fin 1)
    rwa [show 900 + (x - 900) = x by omega] at hh
  ·
    have hh := packedRootChecksrrllrlrrrrr (⟨x - 901, by omega⟩ : Fin 1)
    rwa [show 901 + (x - 901) = x by omega] at hh

theorem packedRootChecksrrllrlrrr (x : ℕ) (hl : 899 ≤ x) (hh : x < 902) :
    fullRoot x = true := by
  by_cases cut : x < 900
  ·
    have hh := packedRootChecksrrllrlrrrl (⟨x - 899, by omega⟩ : Fin 1)
    rwa [show 899 + (x - 899) = x by omega] at hh
  ·
    exact packedRootChecksrrllrlrrrr x (by omega) hh

theorem packedRootChecksrrllrlrr (x : ℕ) (hl : 897 ≤ x) (hh : x < 902) :
    fullRoot x = true := by
  by_cases cut : x < 899
  ·
    exact packedRootChecksrrllrlrrl x hl cut
  ·
    exact packedRootChecksrrllrlrrr x (by omega) hh

theorem packedRootChecksrrllrlr (x : ℕ) (hl : 893 ≤ x) (hh : x < 902) :
    fullRoot x = true := by
  by_cases cut : x < 897
  ·
    exact packedRootChecksrrllrlrl x hl cut
  ·
    exact packedRootChecksrrllrlrr x (by omega) hh

theorem packedRootChecksrrllrl (x : ℕ) (hl : 884 ≤ x) (hh : x < 902) :
    fullRoot x = true := by
  by_cases cut : x < 893
  ·
    exact packedRootChecksrrllrll x hl cut
  ·
    exact packedRootChecksrrllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrrllll : ∀ x : Fin 1, fullRoot (902 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrrlllr : ∀ x : Fin 1, fullRoot (903 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrllrrlll (x : ℕ) (hl : 902 ≤ x) (hh : x < 904) :
    fullRoot x = true := by
  by_cases cut : x < 903
  ·
    have hh := packedRootChecksrrllrrllll (⟨x - 902, by omega⟩ : Fin 1)
    rwa [show 902 + (x - 902) = x by omega] at hh
  ·
    have hh := packedRootChecksrrllrrlllr (⟨x - 903, by omega⟩ : Fin 1)
    rwa [show 903 + (x - 903) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrrllrl : ∀ x : Fin 1, fullRoot (904 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrrllrr : ∀ x : Fin 1, fullRoot (905 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrllrrllr (x : ℕ) (hl : 904 ≤ x) (hh : x < 906) :
    fullRoot x = true := by
  by_cases cut : x < 905
  ·
    have hh := packedRootChecksrrllrrllrl (⟨x - 904, by omega⟩ : Fin 1)
    rwa [show 904 + (x - 904) = x by omega] at hh
  ·
    have hh := packedRootChecksrrllrrllrr (⟨x - 905, by omega⟩ : Fin 1)
    rwa [show 905 + (x - 905) = x by omega] at hh

theorem packedRootChecksrrllrrll (x : ℕ) (hl : 902 ≤ x) (hh : x < 906) :
    fullRoot x = true := by
  by_cases cut : x < 904
  ·
    exact packedRootChecksrrllrrlll x hl cut
  ·
    exact packedRootChecksrrllrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrrlrll : ∀ x : Fin 1, fullRoot (906 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrrlrlr : ∀ x : Fin 1, fullRoot (907 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrllrrlrl (x : ℕ) (hl : 906 ≤ x) (hh : x < 908) :
    fullRoot x = true := by
  by_cases cut : x < 907
  ·
    have hh := packedRootChecksrrllrrlrll (⟨x - 906, by omega⟩ : Fin 1)
    rwa [show 906 + (x - 906) = x by omega] at hh
  ·
    have hh := packedRootChecksrrllrrlrlr (⟨x - 907, by omega⟩ : Fin 1)
    rwa [show 907 + (x - 907) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrrlrrl : ∀ x : Fin 1, fullRoot (908 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrrlrrrl : ∀ x : Fin 1, fullRoot (909 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrrlrrrr : ∀ x : Fin 1, fullRoot (910 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrllrrlrrr (x : ℕ) (hl : 909 ≤ x) (hh : x < 911) :
    fullRoot x = true := by
  by_cases cut : x < 910
  ·
    have hh := packedRootChecksrrllrrlrrrl (⟨x - 909, by omega⟩ : Fin 1)
    rwa [show 909 + (x - 909) = x by omega] at hh
  ·
    have hh := packedRootChecksrrllrrlrrrr (⟨x - 910, by omega⟩ : Fin 1)
    rwa [show 910 + (x - 910) = x by omega] at hh

theorem packedRootChecksrrllrrlrr (x : ℕ) (hl : 908 ≤ x) (hh : x < 911) :
    fullRoot x = true := by
  by_cases cut : x < 909
  ·
    have hh := packedRootChecksrrllrrlrrl (⟨x - 908, by omega⟩ : Fin 1)
    rwa [show 908 + (x - 908) = x by omega] at hh
  ·
    exact packedRootChecksrrllrrlrrr x (by omega) hh

theorem packedRootChecksrrllrrlr (x : ℕ) (hl : 906 ≤ x) (hh : x < 911) :
    fullRoot x = true := by
  by_cases cut : x < 908
  ·
    exact packedRootChecksrrllrrlrl x hl cut
  ·
    exact packedRootChecksrrllrrlrr x (by omega) hh

theorem packedRootChecksrrllrrl (x : ℕ) (hl : 902 ≤ x) (hh : x < 911) :
    fullRoot x = true := by
  by_cases cut : x < 906
  ·
    exact packedRootChecksrrllrrll x hl cut
  ·
    exact packedRootChecksrrllrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrrrlll : ∀ x : Fin 1, fullRoot (911 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrrrllr : ∀ x : Fin 1, fullRoot (912 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrllrrrll (x : ℕ) (hl : 911 ≤ x) (hh : x < 913) :
    fullRoot x = true := by
  by_cases cut : x < 912
  ·
    have hh := packedRootChecksrrllrrrlll (⟨x - 911, by omega⟩ : Fin 1)
    rwa [show 911 + (x - 911) = x by omega] at hh
  ·
    have hh := packedRootChecksrrllrrrllr (⟨x - 912, by omega⟩ : Fin 1)
    rwa [show 912 + (x - 912) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrrrlrl : ∀ x : Fin 1, fullRoot (913 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrrrlrr : ∀ x : Fin 1, fullRoot (914 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot914

theorem packedRootChecksrrllrrrlr (x : ℕ) (hl : 913 ≤ x) (hh : x < 915) :
    fullRoot x = true := by
  by_cases cut : x < 914
  ·
    have hh := packedRootChecksrrllrrrlrl (⟨x - 913, by omega⟩ : Fin 1)
    rwa [show 913 + (x - 913) = x by omega] at hh
  ·
    have hh := packedRootChecksrrllrrrlrr (⟨x - 914, by omega⟩ : Fin 1)
    rwa [show 914 + (x - 914) = x by omega] at hh

theorem packedRootChecksrrllrrrl (x : ℕ) (hl : 911 ≤ x) (hh : x < 915) :
    fullRoot x = true := by
  by_cases cut : x < 913
  ·
    exact packedRootChecksrrllrrrll x hl cut
  ·
    exact packedRootChecksrrllrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrrrrll : ∀ x : Fin 1, fullRoot (915 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrrrrlr : ∀ x : Fin 1, fullRoot (916 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrllrrrrl (x : ℕ) (hl : 915 ≤ x) (hh : x < 917) :
    fullRoot x = true := by
  by_cases cut : x < 916
  ·
    have hh := packedRootChecksrrllrrrrll (⟨x - 915, by omega⟩ : Fin 1)
    rwa [show 915 + (x - 915) = x by omega] at hh
  ·
    have hh := packedRootChecksrrllrrrrlr (⟨x - 916, by omega⟩ : Fin 1)
    rwa [show 916 + (x - 916) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrrrrrl : ∀ x : Fin 1, fullRoot (917 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrrrrrrl : ∀ x : Fin 1, fullRoot (918 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrllrrrrrrr : ∀ x : Fin 1, fullRoot (919 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot919

theorem packedRootChecksrrllrrrrrr (x : ℕ) (hl : 918 ≤ x) (hh : x < 920) :
    fullRoot x = true := by
  by_cases cut : x < 919
  ·
    have hh := packedRootChecksrrllrrrrrrl (⟨x - 918, by omega⟩ : Fin 1)
    rwa [show 918 + (x - 918) = x by omega] at hh
  ·
    have hh := packedRootChecksrrllrrrrrrr (⟨x - 919, by omega⟩ : Fin 1)
    rwa [show 919 + (x - 919) = x by omega] at hh

theorem packedRootChecksrrllrrrrr (x : ℕ) (hl : 917 ≤ x) (hh : x < 920) :
    fullRoot x = true := by
  by_cases cut : x < 918
  ·
    have hh := packedRootChecksrrllrrrrrl (⟨x - 917, by omega⟩ : Fin 1)
    rwa [show 917 + (x - 917) = x by omega] at hh
  ·
    exact packedRootChecksrrllrrrrrr x (by omega) hh

theorem packedRootChecksrrllrrrr (x : ℕ) (hl : 915 ≤ x) (hh : x < 920) :
    fullRoot x = true := by
  by_cases cut : x < 917
  ·
    exact packedRootChecksrrllrrrrl x hl cut
  ·
    exact packedRootChecksrrllrrrrr x (by omega) hh

theorem packedRootChecksrrllrrr (x : ℕ) (hl : 911 ≤ x) (hh : x < 920) :
    fullRoot x = true := by
  by_cases cut : x < 915
  ·
    exact packedRootChecksrrllrrrl x hl cut
  ·
    exact packedRootChecksrrllrrrr x (by omega) hh

theorem packedRootChecksrrllrr (x : ℕ) (hl : 902 ≤ x) (hh : x < 920) :
    fullRoot x = true := by
  by_cases cut : x < 911
  ·
    exact packedRootChecksrrllrrl x hl cut
  ·
    exact packedRootChecksrrllrrr x (by omega) hh

theorem packedRootChecksrrllr (x : ℕ) (hl : 884 ≤ x) (hh : x < 920) :
    fullRoot x = true := by
  by_cases cut : x < 902
  ·
    exact packedRootChecksrrllrl x hl cut
  ·
    exact packedRootChecksrrllrr x (by omega) hh

theorem packedRootChecksrrll (x : ℕ) (hl : 849 ≤ x) (hh : x < 920) :
    fullRoot x = true := by
  by_cases cut : x < 884
  ·
    exact packedRootChecksrrlll x hl cut
  ·
    exact packedRootChecksrrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrllllll : ∀ x : Fin 1, fullRoot (920 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrlllllr : ∀ x : Fin 1, fullRoot (921 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrlllll (x : ℕ) (hl : 920 ≤ x) (hh : x < 922) :
    fullRoot x = true := by
  by_cases cut : x < 921
  ·
    have hh := packedRootChecksrrlrllllll (⟨x - 920, by omega⟩ : Fin 1)
    rwa [show 920 + (x - 920) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrlllllr (⟨x - 921, by omega⟩ : Fin 1)
    rwa [show 921 + (x - 921) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrllllrl : ∀ x : Fin 1, fullRoot (922 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrllllrr : ∀ x : Fin 1, fullRoot (923 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrllllr (x : ℕ) (hl : 922 ≤ x) (hh : x < 924) :
    fullRoot x = true := by
  by_cases cut : x < 923
  ·
    have hh := packedRootChecksrrlrllllrl (⟨x - 922, by omega⟩ : Fin 1)
    rwa [show 922 + (x - 922) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrllllrr (⟨x - 923, by omega⟩ : Fin 1)
    rwa [show 923 + (x - 923) = x by omega] at hh

theorem packedRootChecksrrlrllll (x : ℕ) (hl : 920 ≤ x) (hh : x < 924) :
    fullRoot x = true := by
  by_cases cut : x < 922
  ·
    exact packedRootChecksrrlrlllll x hl cut
  ·
    exact packedRootChecksrrlrllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrlllrll : ∀ x : Fin 1, fullRoot (924 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrlllrlr : ∀ x : Fin 1, fullRoot (925 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot925

theorem packedRootChecksrrlrlllrl (x : ℕ) (hl : 924 ≤ x) (hh : x < 926) :
    fullRoot x = true := by
  by_cases cut : x < 925
  ·
    have hh := packedRootChecksrrlrlllrll (⟨x - 924, by omega⟩ : Fin 1)
    rwa [show 924 + (x - 924) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrlllrlr (⟨x - 925, by omega⟩ : Fin 1)
    rwa [show 925 + (x - 925) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrlllrrl : ∀ x : Fin 1, fullRoot (926 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrlllrrr : ∀ x : Fin 1, fullRoot (927 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrlllrr (x : ℕ) (hl : 926 ≤ x) (hh : x < 928) :
    fullRoot x = true := by
  by_cases cut : x < 927
  ·
    have hh := packedRootChecksrrlrlllrrl (⟨x - 926, by omega⟩ : Fin 1)
    rwa [show 926 + (x - 926) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrlllrrr (⟨x - 927, by omega⟩ : Fin 1)
    rwa [show 927 + (x - 927) = x by omega] at hh

theorem packedRootChecksrrlrlllr (x : ℕ) (hl : 924 ≤ x) (hh : x < 928) :
    fullRoot x = true := by
  by_cases cut : x < 926
  ·
    exact packedRootChecksrrlrlllrl x hl cut
  ·
    exact packedRootChecksrrlrlllrr x (by omega) hh

theorem packedRootChecksrrlrlll (x : ℕ) (hl : 920 ≤ x) (hh : x < 928) :
    fullRoot x = true := by
  by_cases cut : x < 924
  ·
    exact packedRootChecksrrlrllll x hl cut
  ·
    exact packedRootChecksrrlrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrllrlll : ∀ x : Fin 1, fullRoot (928 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrllrllr : ∀ x : Fin 1, fullRoot (929 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrllrll (x : ℕ) (hl : 928 ≤ x) (hh : x < 930) :
    fullRoot x = true := by
  by_cases cut : x < 929
  ·
    have hh := packedRootChecksrrlrllrlll (⟨x - 928, by omega⟩ : Fin 1)
    rwa [show 928 + (x - 928) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrllrllr (⟨x - 929, by omega⟩ : Fin 1)
    rwa [show 929 + (x - 929) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrllrlrl : ∀ x : Fin 1, fullRoot (930 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrllrlrr : ∀ x : Fin 1, fullRoot (931 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrllrlr (x : ℕ) (hl : 930 ≤ x) (hh : x < 932) :
    fullRoot x = true := by
  by_cases cut : x < 931
  ·
    have hh := packedRootChecksrrlrllrlrl (⟨x - 930, by omega⟩ : Fin 1)
    rwa [show 930 + (x - 930) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrllrlrr (⟨x - 931, by omega⟩ : Fin 1)
    rwa [show 931 + (x - 931) = x by omega] at hh

theorem packedRootChecksrrlrllrl (x : ℕ) (hl : 928 ≤ x) (hh : x < 932) :
    fullRoot x = true := by
  by_cases cut : x < 930
  ·
    exact packedRootChecksrrlrllrll x hl cut
  ·
    exact packedRootChecksrrlrllrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrllrrll : ∀ x : Fin 1, fullRoot (932 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrllrrlr : ∀ x : Fin 1, fullRoot (933 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrllrrl (x : ℕ) (hl : 932 ≤ x) (hh : x < 934) :
    fullRoot x = true := by
  by_cases cut : x < 933
  ·
    have hh := packedRootChecksrrlrllrrll (⟨x - 932, by omega⟩ : Fin 1)
    rwa [show 932 + (x - 932) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrllrrlr (⟨x - 933, by omega⟩ : Fin 1)
    rwa [show 933 + (x - 933) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrllrrrl : ∀ x : Fin 1, fullRoot (934 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrllrrrrl : ∀ x : Fin 1, fullRoot (935 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrllrrrrr : ∀ x : Fin 1, fullRoot (936 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrllrrrr (x : ℕ) (hl : 935 ≤ x) (hh : x < 937) :
    fullRoot x = true := by
  by_cases cut : x < 936
  ·
    have hh := packedRootChecksrrlrllrrrrl (⟨x - 935, by omega⟩ : Fin 1)
    rwa [show 935 + (x - 935) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrllrrrrr (⟨x - 936, by omega⟩ : Fin 1)
    rwa [show 936 + (x - 936) = x by omega] at hh

theorem packedRootChecksrrlrllrrr (x : ℕ) (hl : 934 ≤ x) (hh : x < 937) :
    fullRoot x = true := by
  by_cases cut : x < 935
  ·
    have hh := packedRootChecksrrlrllrrrl (⟨x - 934, by omega⟩ : Fin 1)
    rwa [show 934 + (x - 934) = x by omega] at hh
  ·
    exact packedRootChecksrrlrllrrrr x (by omega) hh

theorem packedRootChecksrrlrllrr (x : ℕ) (hl : 932 ≤ x) (hh : x < 937) :
    fullRoot x = true := by
  by_cases cut : x < 934
  ·
    exact packedRootChecksrrlrllrrl x hl cut
  ·
    exact packedRootChecksrrlrllrrr x (by omega) hh

theorem packedRootChecksrrlrllr (x : ℕ) (hl : 928 ≤ x) (hh : x < 937) :
    fullRoot x = true := by
  by_cases cut : x < 932
  ·
    exact packedRootChecksrrlrllrl x hl cut
  ·
    exact packedRootChecksrrlrllrr x (by omega) hh

theorem packedRootChecksrrlrll (x : ℕ) (hl : 920 ≤ x) (hh : x < 937) :
    fullRoot x = true := by
  by_cases cut : x < 928
  ·
    exact packedRootChecksrrlrlll x hl cut
  ·
    exact packedRootChecksrrlrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrlrllll : ∀ x : Fin 1, fullRoot (937 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrlrlllr : ∀ x : Fin 1, fullRoot (938 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrlrlll (x : ℕ) (hl : 937 ≤ x) (hh : x < 939) :
    fullRoot x = true := by
  by_cases cut : x < 938
  ·
    have hh := packedRootChecksrrlrlrllll (⟨x - 937, by omega⟩ : Fin 1)
    rwa [show 937 + (x - 937) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrlrlllr (⟨x - 938, by omega⟩ : Fin 1)
    rwa [show 938 + (x - 938) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrlrllrl : ∀ x : Fin 1, fullRoot (939 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrlrllrr : ∀ x : Fin 1, fullRoot (940 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrlrllr (x : ℕ) (hl : 939 ≤ x) (hh : x < 941) :
    fullRoot x = true := by
  by_cases cut : x < 940
  ·
    have hh := packedRootChecksrrlrlrllrl (⟨x - 939, by omega⟩ : Fin 1)
    rwa [show 939 + (x - 939) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrlrllrr (⟨x - 940, by omega⟩ : Fin 1)
    rwa [show 940 + (x - 940) = x by omega] at hh

theorem packedRootChecksrrlrlrll (x : ℕ) (hl : 937 ≤ x) (hh : x < 941) :
    fullRoot x = true := by
  by_cases cut : x < 939
  ·
    exact packedRootChecksrrlrlrlll x hl cut
  ·
    exact packedRootChecksrrlrlrllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrlrlrll : ∀ x : Fin 1, fullRoot (941 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot941

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrlrlrlr : ∀ x : Fin 1, fullRoot (942 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrlrlrl (x : ℕ) (hl : 941 ≤ x) (hh : x < 943) :
    fullRoot x = true := by
  by_cases cut : x < 942
  ·
    have hh := packedRootChecksrrlrlrlrll (⟨x - 941, by omega⟩ : Fin 1)
    rwa [show 941 + (x - 941) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrlrlrlr (⟨x - 942, by omega⟩ : Fin 1)
    rwa [show 942 + (x - 942) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrlrlrrl : ∀ x : Fin 1, fullRoot (943 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrlrlrrrl : ∀ x : Fin 1, fullRoot (944 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrlrlrrrr : ∀ x : Fin 1, fullRoot (945 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot945

theorem packedRootChecksrrlrlrlrrr (x : ℕ) (hl : 944 ≤ x) (hh : x < 946) :
    fullRoot x = true := by
  by_cases cut : x < 945
  ·
    have hh := packedRootChecksrrlrlrlrrrl (⟨x - 944, by omega⟩ : Fin 1)
    rwa [show 944 + (x - 944) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrlrlrrrr (⟨x - 945, by omega⟩ : Fin 1)
    rwa [show 945 + (x - 945) = x by omega] at hh

theorem packedRootChecksrrlrlrlrr (x : ℕ) (hl : 943 ≤ x) (hh : x < 946) :
    fullRoot x = true := by
  by_cases cut : x < 944
  ·
    have hh := packedRootChecksrrlrlrlrrl (⟨x - 943, by omega⟩ : Fin 1)
    rwa [show 943 + (x - 943) = x by omega] at hh
  ·
    exact packedRootChecksrrlrlrlrrr x (by omega) hh

theorem packedRootChecksrrlrlrlr (x : ℕ) (hl : 941 ≤ x) (hh : x < 946) :
    fullRoot x = true := by
  by_cases cut : x < 943
  ·
    exact packedRootChecksrrlrlrlrl x hl cut
  ·
    exact packedRootChecksrrlrlrlrr x (by omega) hh

theorem packedRootChecksrrlrlrl (x : ℕ) (hl : 937 ≤ x) (hh : x < 946) :
    fullRoot x = true := by
  by_cases cut : x < 941
  ·
    exact packedRootChecksrrlrlrll x hl cut
  ·
    exact packedRootChecksrrlrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrlrrlll : ∀ x : Fin 1, fullRoot (946 + x.val) = true := by
  intro x
  have hx : x.val = 0 := by omega
  simpa only [fullRoot,hx,Nat.add_zero] using heavyRoot946

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrlrrllr : ∀ x : Fin 1, fullRoot (947 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrlrrll (x : ℕ) (hl : 946 ≤ x) (hh : x < 948) :
    fullRoot x = true := by
  by_cases cut : x < 947
  ·
    have hh := packedRootChecksrrlrlrrlll (⟨x - 946, by omega⟩ : Fin 1)
    rwa [show 946 + (x - 946) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrlrrllr (⟨x - 947, by omega⟩ : Fin 1)
    rwa [show 947 + (x - 947) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrlrrlrl : ∀ x : Fin 1, fullRoot (948 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrlrrlrr : ∀ x : Fin 1, fullRoot (949 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrlrrlr (x : ℕ) (hl : 948 ≤ x) (hh : x < 950) :
    fullRoot x = true := by
  by_cases cut : x < 949
  ·
    have hh := packedRootChecksrrlrlrrlrl (⟨x - 948, by omega⟩ : Fin 1)
    rwa [show 948 + (x - 948) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrlrrlrr (⟨x - 949, by omega⟩ : Fin 1)
    rwa [show 949 + (x - 949) = x by omega] at hh

theorem packedRootChecksrrlrlrrl (x : ℕ) (hl : 946 ≤ x) (hh : x < 950) :
    fullRoot x = true := by
  by_cases cut : x < 948
  ·
    exact packedRootChecksrrlrlrrll x hl cut
  ·
    exact packedRootChecksrrlrlrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrlrrrll : ∀ x : Fin 1, fullRoot (950 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrlrrrlr : ∀ x : Fin 1, fullRoot (951 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrlrrrl (x : ℕ) (hl : 950 ≤ x) (hh : x < 952) :
    fullRoot x = true := by
  by_cases cut : x < 951
  ·
    have hh := packedRootChecksrrlrlrrrll (⟨x - 950, by omega⟩ : Fin 1)
    rwa [show 950 + (x - 950) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrlrrrlr (⟨x - 951, by omega⟩ : Fin 1)
    rwa [show 951 + (x - 951) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrlrrrrl : ∀ x : Fin 1, fullRoot (952 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrlrrrrrl : ∀ x : Fin 1, fullRoot (953 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrlrrrrrr : ∀ x : Fin 1, fullRoot (954 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrlrrrrr (x : ℕ) (hl : 953 ≤ x) (hh : x < 955) :
    fullRoot x = true := by
  by_cases cut : x < 954
  ·
    have hh := packedRootChecksrrlrlrrrrrl (⟨x - 953, by omega⟩ : Fin 1)
    rwa [show 953 + (x - 953) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrlrrrrrr (⟨x - 954, by omega⟩ : Fin 1)
    rwa [show 954 + (x - 954) = x by omega] at hh

theorem packedRootChecksrrlrlrrrr (x : ℕ) (hl : 952 ≤ x) (hh : x < 955) :
    fullRoot x = true := by
  by_cases cut : x < 953
  ·
    have hh := packedRootChecksrrlrlrrrrl (⟨x - 952, by omega⟩ : Fin 1)
    rwa [show 952 + (x - 952) = x by omega] at hh
  ·
    exact packedRootChecksrrlrlrrrrr x (by omega) hh

theorem packedRootChecksrrlrlrrr (x : ℕ) (hl : 950 ≤ x) (hh : x < 955) :
    fullRoot x = true := by
  by_cases cut : x < 952
  ·
    exact packedRootChecksrrlrlrrrl x hl cut
  ·
    exact packedRootChecksrrlrlrrrr x (by omega) hh

theorem packedRootChecksrrlrlrr (x : ℕ) (hl : 946 ≤ x) (hh : x < 955) :
    fullRoot x = true := by
  by_cases cut : x < 950
  ·
    exact packedRootChecksrrlrlrrl x hl cut
  ·
    exact packedRootChecksrrlrlrrr x (by omega) hh

theorem packedRootChecksrrlrlr (x : ℕ) (hl : 937 ≤ x) (hh : x < 955) :
    fullRoot x = true := by
  by_cases cut : x < 946
  ·
    exact packedRootChecksrrlrlrl x hl cut
  ·
    exact packedRootChecksrrlrlrr x (by omega) hh

theorem packedRootChecksrrlrl (x : ℕ) (hl : 920 ≤ x) (hh : x < 955) :
    fullRoot x = true := by
  by_cases cut : x < 937
  ·
    exact packedRootChecksrrlrll x hl cut
  ·
    exact packedRootChecksrrlrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrlllll : ∀ x : Fin 1, fullRoot (955 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrllllr : ∀ x : Fin 1, fullRoot (956 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrrllll (x : ℕ) (hl : 955 ≤ x) (hh : x < 957) :
    fullRoot x = true := by
  by_cases cut : x < 956
  ·
    have hh := packedRootChecksrrlrrlllll (⟨x - 955, by omega⟩ : Fin 1)
    rwa [show 955 + (x - 955) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrrllllr (⟨x - 956, by omega⟩ : Fin 1)
    rwa [show 956 + (x - 956) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrlllrl : ∀ x : Fin 1, fullRoot (957 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrlllrr : ∀ x : Fin 1, fullRoot (958 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrrlllr (x : ℕ) (hl : 957 ≤ x) (hh : x < 959) :
    fullRoot x = true := by
  by_cases cut : x < 958
  ·
    have hh := packedRootChecksrrlrrlllrl (⟨x - 957, by omega⟩ : Fin 1)
    rwa [show 957 + (x - 957) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrrlllrr (⟨x - 958, by omega⟩ : Fin 1)
    rwa [show 958 + (x - 958) = x by omega] at hh

theorem packedRootChecksrrlrrlll (x : ℕ) (hl : 955 ≤ x) (hh : x < 959) :
    fullRoot x = true := by
  by_cases cut : x < 957
  ·
    exact packedRootChecksrrlrrllll x hl cut
  ·
    exact packedRootChecksrrlrrlllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrllrll : ∀ x : Fin 1, fullRoot (959 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrllrlr : ∀ x : Fin 1, fullRoot (960 + x.val) = true := by
  decide +kernel

theorem packedRootChecksrrlrrllrl (x : ℕ) (hl : 959 ≤ x) (hh : x < 961) :
    fullRoot x = true := by
  by_cases cut : x < 960
  ·
    have hh := packedRootChecksrrlrrllrll (⟨x - 959, by omega⟩ : Fin 1)
    rwa [show 959 + (x - 959) = x by omega] at hh
  ·
    have hh := packedRootChecksrrlrrllrlr (⟨x - 960, by omega⟩ : Fin 1)
    rwa [show 960 + (x - 960) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrllrrl : ∀ x : Fin 1, fullRoot (961 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrllrrrl : ∀ x : Fin 1, fullRoot (962 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem packedRootChecksrrlrrllrrrr : ∀ x : Fin 1, fullRoot (963 + x.val) = true := by
  decide +kernel

end JR13
