import Conjectures.TriangleLogSaving.Jr13.G286Jr13HeavyPacketDataPart02

namespace JR13
open Finset

theorem heavyRoot86 : checkPacketRoot 86 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 116
  · exact ⟨0,116,by omega,h0,heavyWindow86At0⟩
  by_cases h116 : b.val < 1011
  · exact ⟨116,1011,by omega,h116,heavyWindow86At116⟩
  exact ⟨1011,1133,by omega,b.isLt,heavyWindow86At1011⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow87At0 : checkPacketWindow 87 0 1133 0 116 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow87At116 : checkPacketWindow 87 0 1133 116 990 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow87At990 : checkPacketWindow 87 0 1133 990 1133 = true := by
  decide +kernel

theorem heavyRoot87 : checkPacketRoot 87 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 116
  · exact ⟨0,116,by omega,h0,heavyWindow87At0⟩
  by_cases h116 : b.val < 990
  · exact ⟨116,990,by omega,h116,heavyWindow87At116⟩
  exact ⟨990,1133,by omega,b.isLt,heavyWindow87At990⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow88At0 : checkPacketWindow 88 0 1133 0 131 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow88At131 : checkPacketWindow 88 0 1133 131 1133 = true := by
  decide +kernel

theorem heavyRoot88 : checkPacketRoot 88 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 131
  · exact ⟨0,131,by omega,h0,heavyWindow88At0⟩
  exact ⟨131,1133,by omega,b.isLt,heavyWindow88At131⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow89At0 : checkPacketWindow 89 0 1133 0 132 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow89At132 : checkPacketWindow 89 0 1133 132 1133 = true := by
  decide +kernel

theorem heavyRoot89 : checkPacketRoot 89 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 132
  · exact ⟨0,132,by omega,h0,heavyWindow89At0⟩
  exact ⟨132,1133,by omega,b.isLt,heavyWindow89At132⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow90At0 : checkPacketWindow 90 0 1133 0 363 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow90At363 : checkPacketWindow 90 0 1133 363 1133 = true := by
  decide +kernel

theorem heavyRoot90 : checkPacketRoot 90 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 363
  · exact ⟨0,363,by omega,h0,heavyWindow90At0⟩
  exact ⟨363,1133,by omega,b.isLt,heavyWindow90At363⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow91At0 : checkPacketWindow 91 0 1133 0 367 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow91At367 : checkPacketWindow 91 0 1133 367 1133 = true := by
  decide +kernel

theorem heavyRoot91 : checkPacketRoot 91 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 367
  · exact ⟨0,367,by omega,h0,heavyWindow91At0⟩
  exact ⟨367,1133,by omega,b.isLt,heavyWindow91At367⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow92At0 : checkPacketWindow 92 0 1133 0 509 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow92At509 : checkPacketWindow 92 0 1133 509 1133 = true := by
  decide +kernel

theorem heavyRoot92 : checkPacketRoot 92 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 509
  · exact ⟨0,509,by omega,h0,heavyWindow92At0⟩
  exact ⟨509,1133,by omega,b.isLt,heavyWindow92At509⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow93At0 : checkPacketWindow 93 0 1133 0 375 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow93At375 : checkPacketWindow 93 0 1133 375 1133 = true := by
  decide +kernel

theorem heavyRoot93 : checkPacketRoot 93 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 375
  · exact ⟨0,375,by omega,h0,heavyWindow93At0⟩
  exact ⟨375,1133,by omega,b.isLt,heavyWindow93At375⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow94At0 : checkPacketWindow 94 0 1133 0 130 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow94At130 : checkPacketWindow 94 0 1133 130 1133 = true := by
  decide +kernel

theorem heavyRoot94 : checkPacketRoot 94 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 130
  · exact ⟨0,130,by omega,h0,heavyWindow94At0⟩
  exact ⟨130,1133,by omega,b.isLt,heavyWindow94At130⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow95At0 : checkPacketWindow 95 0 1133 0 138 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow95At138 : checkPacketWindow 95 0 1133 138 1133 = true := by
  decide +kernel

theorem heavyRoot95 : checkPacketRoot 95 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 138
  · exact ⟨0,138,by omega,h0,heavyWindow95At0⟩
  exact ⟨138,1133,by omega,b.isLt,heavyWindow95At138⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow96At0 : checkPacketWindow 96 0 1133 0 553 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow96At553 : checkPacketWindow 96 0 1133 553 1133 = true := by
  decide +kernel

theorem heavyRoot96 : checkPacketRoot 96 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 553
  · exact ⟨0,553,by omega,h0,heavyWindow96At0⟩
  exact ⟨553,1133,by omega,b.isLt,heavyWindow96At553⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow97At0 : checkPacketWindow 97 0 1133 0 998 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow97At998 : checkPacketWindow 97 0 1133 998 1133 = true := by
  decide +kernel

theorem heavyRoot97 : checkPacketRoot 97 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 998
  · exact ⟨0,998,by omega,h0,heavyWindow97At0⟩
  exact ⟨998,1133,by omega,b.isLt,heavyWindow97At998⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow98At0 : checkPacketWindow 98 0 1133 0 1013 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow98At1013 : checkPacketWindow 98 0 1133 1013 1133 = true := by
  decide +kernel

theorem heavyRoot98 : checkPacketRoot 98 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 1013
  · exact ⟨0,1013,by omega,h0,heavyWindow98At0⟩
  exact ⟨1013,1133,by omega,b.isLt,heavyWindow98At1013⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow100At0 : checkPacketWindow 100 0 1133 0 1029 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow100At1029 : checkPacketWindow 100 0 1133 1029 1133 = true := by
  decide +kernel

theorem heavyRoot100 : checkPacketRoot 100 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 1029
  · exact ⟨0,1029,by omega,h0,heavyWindow100At0⟩
  exact ⟨1029,1133,by omega,b.isLt,heavyWindow100At1029⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow101At0 : checkPacketWindow 101 0 1133 0 1031 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow101At1031 : checkPacketWindow 101 0 1133 1031 1133 = true := by
  decide +kernel

theorem heavyRoot101 : checkPacketRoot 101 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 1031
  · exact ⟨0,1031,by omega,h0,heavyWindow101At0⟩
  exact ⟨1031,1133,by omega,b.isLt,heavyWindow101At1031⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow102At0 : checkPacketWindow 102 0 1133 0 1059 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow102At1059 : checkPacketWindow 102 0 1133 1059 1133 = true := by
  decide +kernel

theorem heavyRoot102 : checkPacketRoot 102 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 1059
  · exact ⟨0,1059,by omega,h0,heavyWindow102At0⟩
  exact ⟨1059,1133,by omega,b.isLt,heavyWindow102At1059⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow103At0 : checkPacketWindow 103 0 1133 0 116 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow103At116 : checkPacketWindow 103 0 1133 116 125 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow103At125 : checkPacketWindow 103 0 1133 125 1028 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow103At1028 : checkPacketWindow 103 0 1133 1028 1052 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow103At1052 : checkPacketWindow 103 0 1133 1052 1061 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow103At1061 : checkPacketWindow 103 0 1133 1061 1133 = true := by
  decide +kernel

theorem heavyRoot103 : checkPacketRoot 103 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 116
  · exact ⟨0,116,by omega,h0,heavyWindow103At0⟩
  by_cases h116 : b.val < 125
  · exact ⟨116,125,by omega,h116,heavyWindow103At116⟩
  by_cases h125 : b.val < 1028
  · exact ⟨125,1028,by omega,h125,heavyWindow103At125⟩
  by_cases h1028 : b.val < 1052
  · exact ⟨1028,1052,by omega,h1028,heavyWindow103At1028⟩
  by_cases h1052 : b.val < 1061
  · exact ⟨1052,1061,by omega,h1052,heavyWindow103At1052⟩
  exact ⟨1061,1133,by omega,b.isLt,heavyWindow103At1061⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow116At0 : checkPacketWindow 116 0 1133 0 128 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow116At128 : checkPacketWindow 116 0 1133 128 1133 = true := by
  decide +kernel

theorem heavyRoot116 : checkPacketRoot 116 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 128
  · exact ⟨0,128,by omega,h0,heavyWindow116At0⟩
  exact ⟨128,1133,by omega,b.isLt,heavyWindow116At128⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow117At0 : checkPacketWindow 117 0 1133 0 1079 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow117At1079 : checkPacketWindow 117 0 1133 1079 1133 = true := by
  decide +kernel

theorem heavyRoot117 : checkPacketRoot 117 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 1079
  · exact ⟨0,1079,by omega,h0,heavyWindow117At0⟩
  exact ⟨1079,1133,by omega,b.isLt,heavyWindow117At1079⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow700At0 : checkPacketWindow 700 0 1133 0 96 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow700At96 : checkPacketWindow 700 0 1133 96 891 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow700At891 : checkPacketWindow 700 0 1133 891 1133 = true := by
  decide +kernel

theorem heavyRoot700 : checkPacketRoot 700 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 96
  · exact ⟨0,96,by omega,h0,heavyWindow700At0⟩
  by_cases h96 : b.val < 891
  · exact ⟨96,891,by omega,h96,heavyWindow700At96⟩
  exact ⟨891,1133,by omega,b.isLt,heavyWindow700At891⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow701At0 : checkPacketWindow 701 0 1133 0 716 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow701At716 : checkPacketWindow 701 0 1133 716 1133 = true := by
  decide +kernel

theorem heavyRoot701 : checkPacketRoot 701 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 716
  · exact ⟨0,716,by omega,h0,heavyWindow701At0⟩
  exact ⟨716,1133,by omega,b.isLt,heavyWindow701At716⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow702At0 : checkPacketWindow 702 0 1133 0 703 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow702At703 : checkPacketWindow 702 0 1133 703 1133 = true := by
  decide +kernel

theorem heavyRoot702 : checkPacketRoot 702 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 703
  · exact ⟨0,703,by omega,h0,heavyWindow702At0⟩
  exact ⟨703,1133,by omega,b.isLt,heavyWindow702At703⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow703At0 : checkPacketWindow 703 0 1133 0 172 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow703At172 : checkPacketWindow 703 0 1133 172 961 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow703At961 : checkPacketWindow 703 0 1133 961 1133 = true := by
  decide +kernel

theorem heavyRoot703 : checkPacketRoot 703 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 172
  · exact ⟨0,172,by omega,h0,heavyWindow703At0⟩
  by_cases h172 : b.val < 961
  · exact ⟨172,961,by omega,h172,heavyWindow703At172⟩
  exact ⟨961,1133,by omega,b.isLt,heavyWindow703At961⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow704At0 : checkPacketWindow 704 0 1133 0 892 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow704At892 : checkPacketWindow 704 0 1133 892 1133 = true := by
  decide +kernel

theorem heavyRoot704 : checkPacketRoot 704 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 892
  · exact ⟨0,892,by omega,h0,heavyWindow704At0⟩
  exact ⟨892,1133,by omega,b.isLt,heavyWindow704At892⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow705At0 : checkPacketWindow 705 0 1133 0 857 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow705At857 : checkPacketWindow 705 0 1133 857 1133 = true := by
  decide +kernel

theorem heavyRoot705 : checkPacketRoot 705 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 857
  · exact ⟨0,857,by omega,h0,heavyWindow705At0⟩
  exact ⟨857,1133,by omega,b.isLt,heavyWindow705At857⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow706At0 : checkPacketWindow 706 0 1133 0 126 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow706At126 : checkPacketWindow 706 0 1133 126 897 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow706At897 : checkPacketWindow 706 0 1133 897 1133 = true := by
  decide +kernel

theorem heavyRoot706 : checkPacketRoot 706 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 126
  · exact ⟨0,126,by omega,h0,heavyWindow706At0⟩
  by_cases h126 : b.val < 897
  · exact ⟨126,897,by omega,h126,heavyWindow706At126⟩
  exact ⟨897,1133,by omega,b.isLt,heavyWindow706At897⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow708At0 : checkPacketWindow 708 0 1133 0 998 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow708At998 : checkPacketWindow 708 0 1133 998 1133 = true := by
  decide +kernel

theorem heavyRoot708 : checkPacketRoot 708 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 998
  · exact ⟨0,998,by omega,h0,heavyWindow708At0⟩
  exact ⟨998,1133,by omega,b.isLt,heavyWindow708At998⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow709At0 : checkPacketWindow 709 0 1133 0 88 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow709At88 : checkPacketWindow 709 0 1133 88 724 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow709At724 : checkPacketWindow 709 0 1133 724 1133 = true := by
  decide +kernel

theorem heavyRoot709 : checkPacketRoot 709 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 88
  · exact ⟨0,88,by omega,h0,heavyWindow709At0⟩
  by_cases h88 : b.val < 724
  · exact ⟨88,724,by omega,h88,heavyWindow709At88⟩
  exact ⟨724,1133,by omega,b.isLt,heavyWindow709At724⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow710At0 : checkPacketWindow 710 0 1133 0 940 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow710At940 : checkPacketWindow 710 0 1133 940 1133 = true := by
  decide +kernel

theorem heavyRoot710 : checkPacketRoot 710 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 940
  · exact ⟨0,940,by omega,h0,heavyWindow710At0⟩
  exact ⟨940,1133,by omega,b.isLt,heavyWindow710At940⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow711At0 : checkPacketWindow 711 0 1133 0 862 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow711At862 : checkPacketWindow 711 0 1133 862 1133 = true := by
  decide +kernel

theorem heavyRoot711 : checkPacketRoot 711 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 862
  · exact ⟨0,862,by omega,h0,heavyWindow711At0⟩
  exact ⟨862,1133,by omega,b.isLt,heavyWindow711At862⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow712At0 : checkPacketWindow 712 0 1133 0 100 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow712At100 : checkPacketWindow 712 0 1133 100 944 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow712At944 : checkPacketWindow 712 0 1133 944 1133 = true := by
  decide +kernel

theorem heavyRoot712 : checkPacketRoot 712 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 100
  · exact ⟨0,100,by omega,h0,heavyWindow712At0⟩
  by_cases h100 : b.val < 944
  · exact ⟨100,944,by omega,h100,heavyWindow712At100⟩
  exact ⟨944,1133,by omega,b.isLt,heavyWindow712At944⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow713At0 : checkPacketWindow 713 0 1133 0 19 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow713At19 : checkPacketWindow 713 0 1133 19 34 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow713At34 : checkPacketWindow 713 0 1133 34 72 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow713At72 : checkPacketWindow 713 0 1133 72 82 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow713At82 : checkPacketWindow 713 0 1133 82 579 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow713At579 : checkPacketWindow 713 0 1133 579 903 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow713At903 : checkPacketWindow 713 0 1133 903 1125 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow713At1125 : checkPacketWindow 713 0 1133 1125 1130 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow713At1130 : checkPacketWindow 713 0 1133 1130 1133 = true := by
  decide +kernel

theorem heavyRoot713 : checkPacketRoot 713 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 19
  · exact ⟨0,19,by omega,h0,heavyWindow713At0⟩
  by_cases h19 : b.val < 34
  · exact ⟨19,34,by omega,h19,heavyWindow713At19⟩
  by_cases h34 : b.val < 72
  · exact ⟨34,72,by omega,h34,heavyWindow713At34⟩
  by_cases h72 : b.val < 82
  · exact ⟨72,82,by omega,h72,heavyWindow713At72⟩
  by_cases h82 : b.val < 579
  · exact ⟨82,579,by omega,h82,heavyWindow713At82⟩
  by_cases h579 : b.val < 903
  · exact ⟨579,903,by omega,h579,heavyWindow713At579⟩
  by_cases h903 : b.val < 1125
  · exact ⟨903,1125,by omega,h903,heavyWindow713At903⟩
  by_cases h1125 : b.val < 1130
  · exact ⟨1125,1130,by omega,h1125,heavyWindow713At1125⟩
  exact ⟨1130,1133,by omega,b.isLt,heavyWindow713At1130⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow715At0 : checkPacketWindow 715 0 1133 0 101 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow715At101 : checkPacketWindow 715 0 1133 101 974 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow715At974 : checkPacketWindow 715 0 1133 974 1133 = true := by
  decide +kernel

theorem heavyRoot715 : checkPacketRoot 715 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 101
  · exact ⟨0,101,by omega,h0,heavyWindow715At0⟩
  by_cases h101 : b.val < 974
  · exact ⟨101,974,by omega,h101,heavyWindow715At101⟩
  exact ⟨974,1133,by omega,b.isLt,heavyWindow715At974⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow717At0 : checkPacketWindow 717 0 1133 0 948 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow717At948 : checkPacketWindow 717 0 1133 948 1133 = true := by
  decide +kernel

theorem heavyRoot717 : checkPacketRoot 717 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 948
  · exact ⟨0,948,by omega,h0,heavyWindow717At0⟩
  exact ⟨948,1133,by omega,b.isLt,heavyWindow717At948⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow718At0 : checkPacketWindow 718 0 1133 0 735 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow718At735 : checkPacketWindow 718 0 1133 735 1133 = true := by
  decide +kernel

theorem heavyRoot718 : checkPacketRoot 718 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 735
  · exact ⟨0,735,by omega,h0,heavyWindow718At0⟩
  exact ⟨735,1133,by omega,b.isLt,heavyWindow718At735⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow721At0 : checkPacketWindow 721 0 1133 0 104 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow721At104 : checkPacketWindow 721 0 1133 104 982 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow721At982 : checkPacketWindow 721 0 1133 982 1133 = true := by
  decide +kernel

theorem heavyRoot721 : checkPacketRoot 721 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 104
  · exact ⟨0,104,by omega,h0,heavyWindow721At0⟩
  by_cases h104 : b.val < 982
  · exact ⟨104,982,by omega,h104,heavyWindow721At104⟩
  exact ⟨982,1133,by omega,b.isLt,heavyWindow721At982⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow722At0 : checkPacketWindow 722 0 1133 0 591 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow722At591 : checkPacketWindow 722 0 1133 591 1133 = true := by
  decide +kernel

theorem heavyRoot722 : checkPacketRoot 722 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 591
  · exact ⟨0,591,by omega,h0,heavyWindow722At0⟩
  exact ⟨591,1133,by omega,b.isLt,heavyWindow722At591⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow723At0 : checkPacketWindow 723 0 1133 0 725 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow723At725 : checkPacketWindow 723 0 1133 725 1133 = true := by
  decide +kernel

theorem heavyRoot723 : checkPacketRoot 723 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 725
  · exact ⟨0,725,by omega,h0,heavyWindow723At0⟩
  exact ⟨725,1133,by omega,b.isLt,heavyWindow723At725⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow724At0 : checkPacketWindow 724 0 1133 0 595 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow724At595 : checkPacketWindow 724 0 1133 595 1133 = true := by
  decide +kernel

theorem heavyRoot724 : checkPacketRoot 724 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 595
  · exact ⟨0,595,by omega,h0,heavyWindow724At0⟩
  exact ⟨595,1133,by omega,b.isLt,heavyWindow724At595⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow726At0 : checkPacketWindow 726 0 1133 0 983 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow726At983 : checkPacketWindow 726 0 1133 983 1133 = true := by
  decide +kernel

theorem heavyRoot726 : checkPacketRoot 726 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 983
  · exact ⟨0,983,by omega,h0,heavyWindow726At0⟩
  exact ⟨983,1133,by omega,b.isLt,heavyWindow726At983⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow727At0 : checkPacketWindow 727 0 1133 0 730 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow727At730 : checkPacketWindow 727 0 1133 730 1133 = true := by
  decide +kernel

theorem heavyRoot727 : checkPacketRoot 727 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 730
  · exact ⟨0,730,by omega,h0,heavyWindow727At0⟩
  exact ⟨730,1133,by omega,b.isLt,heavyWindow727At730⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow728At0 : checkPacketWindow 728 0 1133 0 916 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow728At916 : checkPacketWindow 728 0 1133 916 1133 = true := by
  decide +kernel

theorem heavyRoot728 : checkPacketRoot 728 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 916
  · exact ⟨0,916,by omega,h0,heavyWindow728At0⟩
  exact ⟨916,1133,by omega,b.isLt,heavyWindow728At916⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow729At0 : checkPacketWindow 729 0 1133 0 988 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow729At988 : checkPacketWindow 729 0 1133 988 1133 = true := by
  decide +kernel

theorem heavyRoot729 : checkPacketRoot 729 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 988
  · exact ⟨0,988,by omega,h0,heavyWindow729At0⟩
  exact ⟨988,1133,by omega,b.isLt,heavyWindow729At988⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow730At0 : checkPacketWindow 730 0 1133 0 208 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow730At208 : checkPacketWindow 730 0 1133 208 1133 = true := by
  decide +kernel

theorem heavyRoot730 : checkPacketRoot 730 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 208
  · exact ⟨0,208,by omega,h0,heavyWindow730At0⟩
  exact ⟨208,1133,by omega,b.isLt,heavyWindow730At208⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow731At0 : checkPacketWindow 731 0 1133 0 921 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow731At921 : checkPacketWindow 731 0 1133 921 1133 = true := by
  decide +kernel

theorem heavyRoot731 : checkPacketRoot 731 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 921
  · exact ⟨0,921,by omega,h0,heavyWindow731At0⟩
  exact ⟨921,1133,by omega,b.isLt,heavyWindow731At921⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow733At0 : checkPacketWindow 733 0 1133 0 607 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow733At607 : checkPacketWindow 733 0 1133 607 1133 = true := by
  decide +kernel

theorem heavyRoot733 : checkPacketRoot 733 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 607
  · exact ⟨0,607,by omega,h0,heavyWindow733At0⟩
  exact ⟨607,1133,by omega,b.isLt,heavyWindow733At607⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow735At0 : checkPacketWindow 735 0 1133 0 785 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow735At785 : checkPacketWindow 735 0 1133 785 1133 = true := by
  decide +kernel

theorem heavyRoot735 : checkPacketRoot 735 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 785
  · exact ⟨0,785,by omega,h0,heavyWindow735At0⟩
  exact ⟨785,1133,by omega,b.isLt,heavyWindow735At785⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow736At0 : checkPacketWindow 736 0 1133 0 740 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow736At740 : checkPacketWindow 736 0 1133 740 1133 = true := by
  decide +kernel

theorem heavyRoot736 : checkPacketRoot 736 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 740
  · exact ⟨0,740,by omega,h0,heavyWindow736At0⟩
  exact ⟨740,1133,by omega,b.isLt,heavyWindow736At740⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow739At0 : checkPacketWindow 739 0 1133 0 103 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow739At103 : checkPacketWindow 739 0 1133 103 971 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow739At971 : checkPacketWindow 739 0 1133 971 1133 = true := by
  decide +kernel

theorem heavyRoot739 : checkPacketRoot 739 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 103
  · exact ⟨0,103,by omega,h0,heavyWindow739At0⟩
  by_cases h103 : b.val < 971
  · exact ⟨103,971,by omega,h103,heavyWindow739At103⟩
  exact ⟨971,1133,by omega,b.isLt,heavyWindow739At971⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow742At0 : checkPacketWindow 742 0 1133 0 759 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow742At759 : checkPacketWindow 742 0 1133 759 1133 = true := by
  decide +kernel

theorem heavyRoot742 : checkPacketRoot 742 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 759
  · exact ⟨0,759,by omega,h0,heavyWindow742At0⟩
  exact ⟨759,1133,by omega,b.isLt,heavyWindow742At759⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow743At0 : checkPacketWindow 743 0 1133 0 1002 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow743At1002 : checkPacketWindow 743 0 1133 1002 1133 = true := by
  decide +kernel

theorem heavyRoot743 : checkPacketRoot 743 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 1002
  · exact ⟨0,1002,by omega,h0,heavyWindow743At0⟩
  exact ⟨1002,1133,by omega,b.isLt,heavyWindow743At1002⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow744At0 : checkPacketWindow 744 0 1133 0 793 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow744At793 : checkPacketWindow 744 0 1133 793 1133 = true := by
  decide +kernel

theorem heavyRoot744 : checkPacketRoot 744 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 793
  · exact ⟨0,793,by omega,h0,heavyWindow744At0⟩
  exact ⟨793,1133,by omega,b.isLt,heavyWindow744At793⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow746At0 : checkPacketWindow 746 0 1133 0 749 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow746At749 : checkPacketWindow 746 0 1133 749 1133 = true := by
  decide +kernel

theorem heavyRoot746 : checkPacketRoot 746 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 749
  · exact ⟨0,749,by omega,h0,heavyWindow746At0⟩
  exact ⟨749,1133,by omega,b.isLt,heavyWindow746At749⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow748At0 : checkPacketWindow 748 0 1133 0 761 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow748At761 : checkPacketWindow 748 0 1133 761 1133 = true := by
  decide +kernel

theorem heavyRoot748 : checkPacketRoot 748 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 761
  · exact ⟨0,761,by omega,h0,heavyWindow748At0⟩
  exact ⟨761,1133,by omega,b.isLt,heavyWindow748At761⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow749At0 : checkPacketWindow 749 0 1133 0 979 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow749At979 : checkPacketWindow 749 0 1133 979 1133 = true := by
  decide +kernel

theorem heavyRoot749 : checkPacketRoot 749 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 979
  · exact ⟨0,979,by omega,h0,heavyWindow749At0⟩
  exact ⟨979,1133,by omega,b.isLt,heavyWindow749At979⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow751At0 : checkPacketWindow 751 0 1133 0 801 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow751At801 : checkPacketWindow 751 0 1133 801 1133 = true := by
  decide +kernel

theorem heavyRoot751 : checkPacketRoot 751 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 801
  · exact ⟨0,801,by omega,h0,heavyWindow751At0⟩
  exact ⟨801,1133,by omega,b.isLt,heavyWindow751At801⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow752At0 : checkPacketWindow 752 0 1133 0 95 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow752At95 : checkPacketWindow 752 0 1133 95 770 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow752At770 : checkPacketWindow 752 0 1133 770 1133 = true := by
  decide +kernel

theorem heavyRoot752 : checkPacketRoot 752 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 95
  · exact ⟨0,95,by omega,h0,heavyWindow752At0⟩
  by_cases h95 : b.val < 770
  · exact ⟨95,770,by omega,h95,heavyWindow752At95⟩
  exact ⟨770,1133,by omega,b.isLt,heavyWindow752At770⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow755At0 : checkPacketWindow 755 0 1133 0 781 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow755At781 : checkPacketWindow 755 0 1133 781 1133 = true := by
  decide +kernel

theorem heavyRoot755 : checkPacketRoot 755 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 781
  · exact ⟨0,781,by omega,h0,heavyWindow755At0⟩
  exact ⟨781,1133,by omega,b.isLt,heavyWindow755At781⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow756At0 : checkPacketWindow 756 0 1133 0 773 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow756At773 : checkPacketWindow 756 0 1133 773 1133 = true := by
  decide +kernel

theorem heavyRoot756 : checkPacketRoot 756 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 773
  · exact ⟨0,773,by omega,h0,heavyWindow756At0⟩
  exact ⟨773,1133,by omega,b.isLt,heavyWindow756At773⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow758At0 : checkPacketWindow 758 0 1133 0 761 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow758At761 : checkPacketWindow 758 0 1133 761 1133 = true := by
  decide +kernel

theorem heavyRoot758 : checkPacketRoot 758 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 761
  · exact ⟨0,761,by omega,h0,heavyWindow758At0⟩
  exact ⟨761,1133,by omega,b.isLt,heavyWindow758At761⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow760At0 : checkPacketWindow 760 0 1133 0 1016 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow760At1016 : checkPacketWindow 760 0 1133 1016 1133 = true := by
  decide +kernel

theorem heavyRoot760 : checkPacketRoot 760 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 1016
  · exact ⟨0,1016,by omega,h0,heavyWindow760At0⟩
  exact ⟨1016,1133,by omega,b.isLt,heavyWindow760At1016⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow763At0 : checkPacketWindow 763 0 1133 0 949 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow763At949 : checkPacketWindow 763 0 1133 949 1133 = true := by
  decide +kernel

theorem heavyRoot763 : checkPacketRoot 763 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 949
  · exact ⟨0,949,by omega,h0,heavyWindow763At0⟩
  exact ⟨949,1133,by omega,b.isLt,heavyWindow763At949⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow764At0 : checkPacketWindow 764 0 1133 0 792 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow764At792 : checkPacketWindow 764 0 1133 792 1133 = true := by
  decide +kernel

theorem heavyRoot764 : checkPacketRoot 764 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 792
  · exact ⟨0,792,by omega,h0,heavyWindow764At0⟩
  exact ⟨792,1133,by omega,b.isLt,heavyWindow764At792⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow765At0 : checkPacketWindow 765 0 1133 0 781 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow765At781 : checkPacketWindow 765 0 1133 781 1133 = true := by
  decide +kernel

theorem heavyRoot765 : checkPacketRoot 765 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 781
  · exact ⟨0,781,by omega,h0,heavyWindow765At0⟩
  exact ⟨781,1133,by omega,b.isLt,heavyWindow765At781⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow766At0 : checkPacketWindow 766 0 1133 0 816 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow766At816 : checkPacketWindow 766 0 1133 816 1133 = true := by
  decide +kernel

theorem heavyRoot766 : checkPacketRoot 766 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 816
  · exact ⟨0,816,by omega,h0,heavyWindow766At0⟩
  exact ⟨816,1133,by omega,b.isLt,heavyWindow766At816⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow768At0 : checkPacketWindow 768 0 1133 0 772 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow768At772 : checkPacketWindow 768 0 1133 772 1060 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow768At1060 : checkPacketWindow 768 0 1133 1060 1133 = true := by
  decide +kernel

theorem heavyRoot768 : checkPacketRoot 768 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 772
  · exact ⟨0,772,by omega,h0,heavyWindow768At0⟩
  by_cases h772 : b.val < 1060
  · exact ⟨772,1060,by omega,h772,heavyWindow768At772⟩
  exact ⟨1060,1133,by omega,b.isLt,heavyWindow768At1060⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow770At0 : checkPacketWindow 770 0 1133 0 1025 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow770At1025 : checkPacketWindow 770 0 1133 1025 1133 = true := by
  decide +kernel

theorem heavyRoot770 : checkPacketRoot 770 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 1025
  · exact ⟨0,1025,by omega,h0,heavyWindow770At0⟩
  exact ⟨1025,1133,by omega,b.isLt,heavyWindow770At1025⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow775At0 : checkPacketWindow 775 0 1133 0 264 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow775At264 : checkPacketWindow 775 0 1133 264 1133 = true := by
  decide +kernel

theorem heavyRoot775 : checkPacketRoot 775 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 264
  · exact ⟨0,264,by omega,h0,heavyWindow775At0⟩
  exact ⟨264,1133,by omega,b.isLt,heavyWindow775At264⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow778At0 : checkPacketWindow 778 0 1133 0 1035 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow778At1035 : checkPacketWindow 778 0 1133 1035 1133 = true := by
  decide +kernel

theorem heavyRoot778 : checkPacketRoot 778 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 1035
  · exact ⟨0,1035,by omega,h0,heavyWindow778At0⟩
  exact ⟨1035,1133,by omega,b.isLt,heavyWindow778At1035⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow779At0 : checkPacketWindow 779 0 1133 0 1067 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow779At1067 : checkPacketWindow 779 0 1133 1067 1133 = true := by
  decide +kernel

theorem heavyRoot779 : checkPacketRoot 779 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 1067
  · exact ⟨0,1067,by omega,h0,heavyWindow779At0⟩
  exact ⟨1067,1133,by omega,b.isLt,heavyWindow779At1067⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow780At0 : checkPacketWindow 780 0 1133 0 964 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow780At964 : checkPacketWindow 780 0 1133 964 1133 = true := by
  decide +kernel

theorem heavyRoot780 : checkPacketRoot 780 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 964
  · exact ⟨0,964,by omega,h0,heavyWindow780At0⟩
  exact ⟨964,1133,by omega,b.isLt,heavyWindow780At964⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow781At0 : checkPacketWindow 781 0 1133 0 797 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow781At797 : checkPacketWindow 781 0 1133 797 1133 = true := by
  decide +kernel

theorem heavyRoot781 : checkPacketRoot 781 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 797
  · exact ⟨0,797,by omega,h0,heavyWindow781At0⟩
  exact ⟨797,1133,by omega,b.isLt,heavyWindow781At797⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow782At0 : checkPacketWindow 782 0 1133 0 805 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow782At805 : checkPacketWindow 782 0 1133 805 1133 = true := by
  decide +kernel

theorem heavyRoot782 : checkPacketRoot 782 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 805
  · exact ⟨0,805,by omega,h0,heavyWindow782At0⟩
  exact ⟨805,1133,by omega,b.isLt,heavyWindow782At805⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow784At0 : checkPacketWindow 784 0 1133 0 970 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow784At970 : checkPacketWindow 784 0 1133 970 1133 = true := by
  decide +kernel

theorem heavyRoot784 : checkPacketRoot 784 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 970
  · exact ⟨0,970,by omega,h0,heavyWindow784At0⟩
  exact ⟨970,1133,by omega,b.isLt,heavyWindow784At970⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow786At0 : checkPacketWindow 786 0 1133 0 1040 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow786At1040 : checkPacketWindow 786 0 1133 1040 1133 = true := by
  decide +kernel

theorem heavyRoot786 : checkPacketRoot 786 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 1040
  · exact ⟨0,1040,by omega,h0,heavyWindow786At0⟩
  exact ⟨1040,1133,by omega,b.isLt,heavyWindow786At1040⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow787At0 : checkPacketWindow 787 0 1133 0 124 = true := by
  decide +kernel

end JR13
