import Conjectures.TriangleLogSaving.Jr13.G286Jr13HeavyPacketDataPart03

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow787At124 : checkPacketWindow 787 0 1133 124 804 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow787At804 : checkPacketWindow 787 0 1133 804 1133 = true := by
  decide +kernel

theorem heavyRoot787 : checkPacketRoot 787 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 124
  · exact ⟨0,124,by omega,h0,heavyWindow787At0⟩
  by_cases h124 : b.val < 804
  · exact ⟨124,804,by omega,h124,heavyWindow787At124⟩
  exact ⟨804,1133,by omega,b.isLt,heavyWindow787At804⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow788At0 : checkPacketWindow 788 0 1133 0 792 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow788At792 : checkPacketWindow 788 0 1133 792 1133 = true := by
  decide +kernel

theorem heavyRoot788 : checkPacketRoot 788 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 792
  · exact ⟨0,792,by omega,h0,heavyWindow788At0⟩
  exact ⟨792,1133,by omega,b.isLt,heavyWindow788At792⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow789At0 : checkPacketWindow 789 0 1133 0 973 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow789At973 : checkPacketWindow 789 0 1133 973 1133 = true := by
  decide +kernel

theorem heavyRoot789 : checkPacketRoot 789 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 973
  · exact ⟨0,973,by omega,h0,heavyWindow789At0⟩
  exact ⟨973,1133,by omega,b.isLt,heavyWindow789At973⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow790At0 : checkPacketWindow 790 0 1133 0 815 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow790At815 : checkPacketWindow 790 0 1133 815 1133 = true := by
  decide +kernel

theorem heavyRoot790 : checkPacketRoot 790 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 815
  · exact ⟨0,815,by omega,h0,heavyWindow790At0⟩
  exact ⟨815,1133,by omega,b.isLt,heavyWindow790At815⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow791At0 : checkPacketWindow 791 0 1133 0 806 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow791At806 : checkPacketWindow 791 0 1133 806 1133 = true := by
  decide +kernel

theorem heavyRoot791 : checkPacketRoot 791 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 806
  · exact ⟨0,806,by omega,h0,heavyWindow791At0⟩
  exact ⟨806,1133,by omega,b.isLt,heavyWindow791At806⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow793At0 : checkPacketWindow 793 0 1133 0 50 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow793At50 : checkPacketWindow 793 0 1133 50 73 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow793At73 : checkPacketWindow 793 0 1133 73 116 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow793At116 : checkPacketWindow 793 0 1133 116 1133 = true := by
  decide +kernel

theorem heavyRoot793 : checkPacketRoot 793 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 50
  · exact ⟨0,50,by omega,h0,heavyWindow793At0⟩
  by_cases h50 : b.val < 73
  · exact ⟨50,73,by omega,h50,heavyWindow793At50⟩
  by_cases h73 : b.val < 116
  · exact ⟨73,116,by omega,h73,heavyWindow793At73⟩
  exact ⟨116,1133,by omega,b.isLt,heavyWindow793At116⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow794At0 : checkPacketWindow 794 0 1133 0 683 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow794At683 : checkPacketWindow 794 0 1133 683 1133 = true := by
  decide +kernel

theorem heavyRoot794 : checkPacketRoot 794 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 683
  · exact ⟨0,683,by omega,h0,heavyWindow794At0⟩
  exact ⟨683,1133,by omega,b.isLt,heavyWindow794At683⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow796At0 : checkPacketWindow 796 0 1133 0 844 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow796At844 : checkPacketWindow 796 0 1133 844 1133 = true := by
  decide +kernel

theorem heavyRoot796 : checkPacketRoot 796 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 844
  · exact ⟨0,844,by omega,h0,heavyWindow796At0⟩
  exact ⟨844,1133,by omega,b.isLt,heavyWindow796At844⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow799At0 : checkPacketWindow 799 0 1133 0 815 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow799At815 : checkPacketWindow 799 0 1133 815 1133 = true := by
  decide +kernel

theorem heavyRoot799 : checkPacketRoot 799 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 815
  · exact ⟨0,815,by omega,h0,heavyWindow799At0⟩
  exact ⟨815,1133,by omega,b.isLt,heavyWindow799At815⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow800At0 : checkPacketWindow 800 0 1133 0 824 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow800At824 : checkPacketWindow 800 0 1133 824 1133 = true := by
  decide +kernel

theorem heavyRoot800 : checkPacketRoot 800 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 824
  · exact ⟨0,824,by omega,h0,heavyWindow800At0⟩
  exact ⟨824,1133,by omega,b.isLt,heavyWindow800At824⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow803At0 : checkPacketWindow 803 0 1133 0 817 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow803At817 : checkPacketWindow 803 0 1133 817 1133 = true := by
  decide +kernel

theorem heavyRoot803 : checkPacketRoot 803 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 817
  · exact ⟨0,817,by omega,h0,heavyWindow803At0⟩
  exact ⟨817,1133,by omega,b.isLt,heavyWindow803At817⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow804At0 : checkPacketWindow 804 0 1133 0 1058 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow804At1058 : checkPacketWindow 804 0 1133 1058 1133 = true := by
  decide +kernel

theorem heavyRoot804 : checkPacketRoot 804 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 1058
  · exact ⟨0,1058,by omega,h0,heavyWindow804At0⟩
  exact ⟨1058,1133,by omega,b.isLt,heavyWindow804At1058⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow806At0 : checkPacketWindow 806 0 1133 0 1094 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow806At1094 : checkPacketWindow 806 0 1133 1094 1133 = true := by
  decide +kernel

theorem heavyRoot806 : checkPacketRoot 806 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 1094
  · exact ⟨0,1094,by omega,h0,heavyWindow806At0⟩
  exact ⟨1094,1133,by omega,b.isLt,heavyWindow806At1094⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow807At0 : checkPacketWindow 807 0 1133 0 699 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow807At699 : checkPacketWindow 807 0 1133 699 1133 = true := by
  decide +kernel

theorem heavyRoot807 : checkPacketRoot 807 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 699
  · exact ⟨0,699,by omega,h0,heavyWindow807At0⟩
  exact ⟨699,1133,by omega,b.isLt,heavyWindow807At699⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow808At0 : checkPacketWindow 808 0 1133 0 143 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow808At143 : checkPacketWindow 808 0 1133 143 1133 = true := by
  decide +kernel

theorem heavyRoot808 : checkPacketRoot 808 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 143
  · exact ⟨0,143,by omega,h0,heavyWindow808At0⟩
  exact ⟨143,1133,by omega,b.isLt,heavyWindow808At143⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow810At0 : checkPacketWindow 810 0 1133 0 857 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow810At857 : checkPacketWindow 810 0 1133 857 1133 = true := by
  decide +kernel

theorem heavyRoot810 : checkPacketRoot 810 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 857
  · exact ⟨0,857,by omega,h0,heavyWindow810At0⟩
  exact ⟨857,1133,by omega,b.isLt,heavyWindow810At857⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow811At0 : checkPacketWindow 811 0 1133 0 1068 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow811At1068 : checkPacketWindow 811 0 1133 1068 1133 = true := by
  decide +kernel

theorem heavyRoot811 : checkPacketRoot 811 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 1068
  · exact ⟨0,1068,by omega,h0,heavyWindow811At0⟩
  exact ⟨1068,1133,by omega,b.isLt,heavyWindow811At1068⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow812At0 : checkPacketWindow 812 0 1133 0 814 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow812At814 : checkPacketWindow 812 0 1133 814 1133 = true := by
  decide +kernel

theorem heavyRoot812 : checkPacketRoot 812 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 814
  · exact ⟨0,814,by omega,h0,heavyWindow812At0⟩
  exact ⟨814,1133,by omega,b.isLt,heavyWindow812At814⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow814At0 : checkPacketWindow 814 0 1133 0 316 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow814At316 : checkPacketWindow 814 0 1133 316 1133 = true := by
  decide +kernel

theorem heavyRoot814 : checkPacketRoot 814 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 316
  · exact ⟨0,316,by omega,h0,heavyWindow814At0⟩
  exact ⟨316,1133,by omega,b.isLt,heavyWindow814At316⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow816At0 : checkPacketWindow 816 0 1133 0 839 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow816At839 : checkPacketWindow 816 0 1133 839 1133 = true := by
  decide +kernel

theorem heavyRoot816 : checkPacketRoot 816 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 839
  · exact ⟨0,839,by omega,h0,heavyWindow816At0⟩
  exact ⟨839,1133,by omega,b.isLt,heavyWindow816At839⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow817At0 : checkPacketWindow 817 0 1133 0 123 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow817At123 : checkPacketWindow 817 0 1133 123 1074 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow817At1074 : checkPacketWindow 817 0 1133 1074 1133 = true := by
  decide +kernel

theorem heavyRoot817 : checkPacketRoot 817 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 123
  · exact ⟨0,123,by omega,h0,heavyWindow817At0⟩
  by_cases h123 : b.val < 1074
  · exact ⟨123,1074,by omega,h123,heavyWindow817At123⟩
  exact ⟨1074,1133,by omega,b.isLt,heavyWindow817At1074⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow820At0 : checkPacketWindow 820 0 1133 0 823 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow820At823 : checkPacketWindow 820 0 1133 823 1133 = true := by
  decide +kernel

theorem heavyRoot820 : checkPacketRoot 820 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 823
  · exact ⟨0,823,by omega,h0,heavyWindow820At0⟩
  exact ⟨823,1133,by omega,b.isLt,heavyWindow820At823⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow821At0 : checkPacketWindow 821 0 1133 0 1009 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow821At1009 : checkPacketWindow 821 0 1133 1009 1133 = true := by
  decide +kernel

theorem heavyRoot821 : checkPacketRoot 821 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 1009
  · exact ⟨0,1009,by omega,h0,heavyWindow821At0⟩
  exact ⟨1009,1133,by omega,b.isLt,heavyWindow821At1009⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow823At0 : checkPacketWindow 823 0 1133 0 827 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow823At827 : checkPacketWindow 823 0 1133 827 1133 = true := by
  decide +kernel

theorem heavyRoot823 : checkPacketRoot 823 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 827
  · exact ⟨0,827,by omega,h0,heavyWindow823At0⟩
  exact ⟨827,1133,by omega,b.isLt,heavyWindow823At827⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow825At0 : checkPacketWindow 825 0 1133 0 871 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow825At871 : checkPacketWindow 825 0 1133 871 1133 = true := by
  decide +kernel

theorem heavyRoot825 : checkPacketRoot 825 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 871
  · exact ⟨0,871,by omega,h0,heavyWindow825At0⟩
  exact ⟨871,1133,by omega,b.isLt,heavyWindow825At871⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow826At0 : checkPacketWindow 826 0 1133 0 137 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow826At137 : checkPacketWindow 826 0 1133 137 1013 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow826At1013 : checkPacketWindow 826 0 1133 1013 1133 = true := by
  decide +kernel

theorem heavyRoot826 : checkPacketRoot 826 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 137
  · exact ⟨0,137,by omega,h0,heavyWindow826At0⟩
  by_cases h137 : b.val < 1013
  · exact ⟨137,1013,by omega,h137,heavyWindow826At137⟩
  exact ⟨1013,1133,by omega,b.isLt,heavyWindow826At1013⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow829At0 : checkPacketWindow 829 0 1133 0 1087 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow829At1087 : checkPacketWindow 829 0 1133 1087 1133 = true := by
  decide +kernel

theorem heavyRoot829 : checkPacketRoot 829 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 1087
  · exact ⟨0,1087,by omega,h0,heavyWindow829At0⟩
  exact ⟨1087,1133,by omega,b.isLt,heavyWindow829At1087⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow831At0 : checkPacketWindow 831 0 1133 0 877 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow831At877 : checkPacketWindow 831 0 1133 877 1133 = true := by
  decide +kernel

theorem heavyRoot831 : checkPacketRoot 831 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 877
  · exact ⟨0,877,by omega,h0,heavyWindow831At0⟩
  exact ⟨877,1133,by omega,b.isLt,heavyWindow831At877⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow832At0 : checkPacketWindow 832 0 1133 0 963 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow832At963 : checkPacketWindow 832 0 1133 963 1133 = true := by
  decide +kernel

theorem heavyRoot832 : checkPacketRoot 832 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 963
  · exact ⟨0,963,by omega,h0,heavyWindow832At0⟩
  exact ⟨963,1133,by omega,b.isLt,heavyWindow832At963⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow833At0 : checkPacketWindow 833 0 1133 0 1088 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow833At1088 : checkPacketWindow 833 0 1133 1088 1133 = true := by
  decide +kernel

theorem heavyRoot833 : checkPacketRoot 833 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 1088
  · exact ⟨0,1088,by omega,h0,heavyWindow833At0⟩
  exact ⟨1088,1133,by omega,b.isLt,heavyWindow833At1088⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow835At0 : checkPacketWindow 835 0 1133 0 1091 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow835At1091 : checkPacketWindow 835 0 1133 1091 1133 = true := by
  decide +kernel

theorem heavyRoot835 : checkPacketRoot 835 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 1091
  · exact ⟨0,1091,by omega,h0,heavyWindow835At0⟩
  exact ⟨1091,1133,by omega,b.isLt,heavyWindow835At1091⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow837At0 : checkPacketWindow 837 0 1133 0 885 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow837At885 : checkPacketWindow 837 0 1133 885 1133 = true := by
  decide +kernel

theorem heavyRoot837 : checkPacketRoot 837 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 885
  · exact ⟨0,885,by omega,h0,heavyWindow837At0⟩
  exact ⟨885,1133,by omega,b.isLt,heavyWindow837At885⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow838At0 : checkPacketWindow 838 0 1133 0 348 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow838At348 : checkPacketWindow 838 0 1133 348 1133 = true := by
  decide +kernel

theorem heavyRoot838 : checkPacketRoot 838 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 348
  · exact ⟨0,348,by omega,h0,heavyWindow838At0⟩
  exact ⟨348,1133,by omega,b.isLt,heavyWindow838At348⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow840At0 : checkPacketWindow 840 0 1133 0 863 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow840At863 : checkPacketWindow 840 0 1133 863 1133 = true := by
  decide +kernel

theorem heavyRoot840 : checkPacketRoot 840 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 863
  · exact ⟨0,863,by omega,h0,heavyWindow840At0⟩
  exact ⟨863,1133,by omega,b.isLt,heavyWindow840At863⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow843At0 : checkPacketWindow 843 0 1133 0 1097 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow843At1097 : checkPacketWindow 843 0 1133 1097 1133 = true := by
  decide +kernel

theorem heavyRoot843 : checkPacketRoot 843 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 1097
  · exact ⟨0,1097,by omega,h0,heavyWindow843At0⟩
  exact ⟨1097,1133,by omega,b.isLt,heavyWindow843At1097⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow844At0 : checkPacketWindow 844 0 1133 0 868 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow844At868 : checkPacketWindow 844 0 1133 868 1133 = true := by
  decide +kernel

theorem heavyRoot844 : checkPacketRoot 844 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 868
  · exact ⟨0,868,by omega,h0,heavyWindow844At0⟩
  exact ⟨868,1133,by omega,b.isLt,heavyWindow844At868⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow851At0 : checkPacketWindow 851 0 1133 0 1107 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow851At1107 : checkPacketWindow 851 0 1133 1107 1133 = true := by
  decide +kernel

theorem heavyRoot851 : checkPacketRoot 851 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 1107
  · exact ⟨0,1107,by omega,h0,heavyWindow851At0⟩
  exact ⟨1107,1133,by omega,b.isLt,heavyWindow851At1107⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow853At0 : checkPacketWindow 853 0 1133 0 869 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow853At869 : checkPacketWindow 853 0 1133 869 1133 = true := by
  decide +kernel

theorem heavyRoot853 : checkPacketRoot 853 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 869
  · exact ⟨0,869,by omega,h0,heavyWindow853At0⟩
  exact ⟨869,1133,by omega,b.isLt,heavyWindow853At869⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow856At0 : checkPacketWindow 856 0 1133 0 989 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow856At989 : checkPacketWindow 856 0 1133 989 1133 = true := by
  decide +kernel

theorem heavyRoot856 : checkPacketRoot 856 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 989
  · exact ⟨0,989,by omega,h0,heavyWindow856At0⟩
  exact ⟨989,1133,by omega,b.isLt,heavyWindow856At989⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow861At0 : checkPacketWindow 861 0 1133 0 885 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow861At885 : checkPacketWindow 861 0 1133 885 1133 = true := by
  decide +kernel

theorem heavyRoot861 : checkPacketRoot 861 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 885
  · exact ⟨0,885,by omega,h0,heavyWindow861At0⟩
  exact ⟨885,1133,by omega,b.isLt,heavyWindow861At885⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow864At0 : checkPacketWindow 864 0 1133 0 865 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow864At865 : checkPacketWindow 864 0 1133 865 1133 = true := by
  decide +kernel

theorem heavyRoot864 : checkPacketRoot 864 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 865
  · exact ⟨0,865,by omega,h0,heavyWindow864At0⟩
  exact ⟨865,1133,by omega,b.isLt,heavyWindow864At865⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow865At0 : checkPacketWindow 865 0 1133 0 880 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow865At880 : checkPacketWindow 865 0 1133 880 1133 = true := by
  decide +kernel

theorem heavyRoot865 : checkPacketRoot 865 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 880
  · exact ⟨0,880,by omega,h0,heavyWindow865At0⟩
  exact ⟨880,1133,by omega,b.isLt,heavyWindow865At880⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow868At0 : checkPacketWindow 868 0 1133 0 894 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow868At894 : checkPacketWindow 868 0 1133 894 1133 = true := by
  decide +kernel

theorem heavyRoot868 : checkPacketRoot 868 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 894
  · exact ⟨0,894,by omega,h0,heavyWindow868At0⟩
  exact ⟨894,1133,by omega,b.isLt,heavyWindow868At894⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow870At0 : checkPacketWindow 870 0 1133 0 916 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow870At916 : checkPacketWindow 870 0 1133 916 1133 = true := by
  decide +kernel

theorem heavyRoot870 : checkPacketRoot 870 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 916
  · exact ⟨0,916,by omega,h0,heavyWindow870At0⟩
  exact ⟨916,1133,by omega,b.isLt,heavyWindow870At916⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow878At0 : checkPacketWindow 878 0 1133 0 1030 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow878At1030 : checkPacketWindow 878 0 1133 1030 1133 = true := by
  decide +kernel

theorem heavyRoot878 : checkPacketRoot 878 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 1030
  · exact ⟨0,1030,by omega,h0,heavyWindow878At0⟩
  exact ⟨1030,1133,by omega,b.isLt,heavyWindow878At1030⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow880At0 : checkPacketWindow 880 0 1133 0 404 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow880At404 : checkPacketWindow 880 0 1133 404 1133 = true := by
  decide +kernel

theorem heavyRoot880 : checkPacketRoot 880 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 404
  · exact ⟨0,404,by omega,h0,heavyWindow880At0⟩
  exact ⟨404,1133,by omega,b.isLt,heavyWindow880At404⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow886At0 : checkPacketWindow 886 0 1133 0 903 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow886At903 : checkPacketWindow 886 0 1133 903 1133 = true := by
  decide +kernel

theorem heavyRoot886 : checkPacketRoot 886 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 903
  · exact ⟨0,903,by omega,h0,heavyWindow886At0⟩
  exact ⟨903,1133,by omega,b.isLt,heavyWindow886At903⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow889At0 : checkPacketWindow 889 0 1133 0 892 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow889At892 : checkPacketWindow 889 0 1133 892 1133 = true := by
  decide +kernel

theorem heavyRoot889 : checkPacketRoot 889 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 892
  · exact ⟨0,892,by omega,h0,heavyWindow889At0⟩
  exact ⟨892,1133,by omega,b.isLt,heavyWindow889At892⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow892At0 : checkPacketWindow 892 0 1133 0 895 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow892At895 : checkPacketWindow 892 0 1133 895 1133 = true := by
  decide +kernel

theorem heavyRoot892 : checkPacketRoot 892 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 895
  · exact ⟨0,895,by omega,h0,heavyWindow892At0⟩
  exact ⟨895,1133,by omega,b.isLt,heavyWindow892At895⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow895At0 : checkPacketWindow 895 0 1133 0 911 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow895At911 : checkPacketWindow 895 0 1133 911 1133 = true := by
  decide +kernel

theorem heavyRoot895 : checkPacketRoot 895 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 911
  · exact ⟨0,911,by omega,h0,heavyWindow895At0⟩
  exact ⟨911,1133,by omega,b.isLt,heavyWindow895At911⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow914At0 : checkPacketWindow 914 0 1133 0 1046 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow914At1046 : checkPacketWindow 914 0 1133 1046 1133 = true := by
  decide +kernel

theorem heavyRoot914 : checkPacketRoot 914 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 1046
  · exact ⟨0,1046,by omega,h0,heavyWindow914At0⟩
  exact ⟨1046,1133,by omega,b.isLt,heavyWindow914At1046⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow919At0 : checkPacketWindow 919 0 1133 0 922 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow919At922 : checkPacketWindow 919 0 1133 922 1133 = true := by
  decide +kernel

theorem heavyRoot919 : checkPacketRoot 919 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 922
  · exact ⟨0,922,by omega,h0,heavyWindow919At0⟩
  exact ⟨922,1133,by omega,b.isLt,heavyWindow919At922⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow925At0 : checkPacketWindow 925 0 1133 0 950 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow925At950 : checkPacketWindow 925 0 1133 950 1133 = true := by
  decide +kernel

theorem heavyRoot925 : checkPacketRoot 925 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 950
  · exact ⟨0,950,by omega,h0,heavyWindow925At0⟩
  exact ⟨950,1133,by omega,b.isLt,heavyWindow925At950⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow941At0 : checkPacketWindow 941 0 1133 0 964 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow941At964 : checkPacketWindow 941 0 1133 964 1133 = true := by
  decide +kernel

theorem heavyRoot941 : checkPacketRoot 941 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 964
  · exact ⟨0,964,by omega,h0,heavyWindow941At0⟩
  exact ⟨964,1133,by omega,b.isLt,heavyWindow941At964⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow945At0 : checkPacketWindow 945 0 1133 0 969 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow945At969 : checkPacketWindow 945 0 1133 969 1133 = true := by
  decide +kernel

theorem heavyRoot945 : checkPacketRoot 945 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 969
  · exact ⟨0,969,by omega,h0,heavyWindow945At0⟩
  exact ⟨969,1133,by omega,b.isLt,heavyWindow945At969⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow946At0 : checkPacketWindow 946 0 1133 0 996 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow946At996 : checkPacketWindow 946 0 1133 996 1133 = true := by
  decide +kernel

theorem heavyRoot946 : checkPacketRoot 946 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 996
  · exact ⟨0,996,by omega,h0,heavyWindow946At0⟩
  exact ⟨996,1133,by omega,b.isLt,heavyWindow946At996⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow1052At0 : checkPacketWindow 1052 0 1133 0 1069 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow1052At1069 : checkPacketWindow 1052 0 1133 1069 1133 = true := by
  decide +kernel

theorem heavyRoot1052 : checkPacketRoot 1052 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 1069
  · exact ⟨0,1069,by omega,h0,heavyWindow1052At0⟩
  exact ⟨1069,1133,by omega,b.isLt,heavyWindow1052At1069⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow1125At0 : checkPacketWindow 1125 0 1133 0 117 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow1125At117 : checkPacketWindow 1125 0 1133 117 1126 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow1125At1126 : checkPacketWindow 1125 0 1133 1126 1127 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow1125At1127 : checkPacketWindow 1125 0 1133 1127 1133 = true := by
  decide +kernel

theorem heavyRoot1125 : checkPacketRoot 1125 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 117
  · exact ⟨0,117,by omega,h0,heavyWindow1125At0⟩
  by_cases h117 : b.val < 1126
  · exact ⟨117,1126,by omega,h117,heavyWindow1125At117⟩
  by_cases h1126 : b.val < 1127
  · exact ⟨1126,1127,by omega,h1126,heavyWindow1125At1126⟩
  exact ⟨1127,1133,by omega,b.isLt,heavyWindow1125At1127⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow1126At0 : checkPacketWindow 1126 0 1133 0 1052 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow1126At1052 : checkPacketWindow 1126 0 1133 1052 1133 = true := by
  decide +kernel

theorem heavyRoot1126 : checkPacketRoot 1126 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 1052
  · exact ⟨0,1052,by omega,h0,heavyWindow1126At0⟩
  exact ⟨1052,1133,by omega,b.isLt,heavyWindow1126At1052⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow1128At0 : checkPacketWindow 1128 0 1133 0 117 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow1128At117 : checkPacketWindow 1128 0 1133 117 793 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow1128At793 : checkPacketWindow 1128 0 1133 793 1052 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow1128At1052 : checkPacketWindow 1128 0 1133 1052 1127 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow1128At1127 : checkPacketWindow 1128 0 1133 1127 1133 = true := by
  decide +kernel

theorem heavyRoot1128 : checkPacketRoot 1128 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 117
  · exact ⟨0,117,by omega,h0,heavyWindow1128At0⟩
  by_cases h117 : b.val < 793
  · exact ⟨117,793,by omega,h117,heavyWindow1128At117⟩
  by_cases h793 : b.val < 1052
  · exact ⟨793,1052,by omega,h793,heavyWindow1128At793⟩
  by_cases h1052 : b.val < 1127
  · exact ⟨1052,1127,by omega,h1052,heavyWindow1128At1052⟩
  exact ⟨1127,1133,by omega,b.isLt,heavyWindow1128At1127⟩

end JR13
