import Conjectures.TriangleLogSaving.Jr13.G283Jr13PacketChecks

namespace JR13
open Finset

open Finset

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow0At0 : checkPacketWindow 0 0 1133 0 15 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow0At15 : checkPacketWindow 0 0 1133 15 24 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow0At24 : checkPacketWindow 0 0 1133 24 36 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow0At36 : checkPacketWindow 0 0 1133 36 48 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow0At48 : checkPacketWindow 0 0 1133 48 65 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow0At65 : checkPacketWindow 0 0 1133 65 92 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow0At92 : checkPacketWindow 0 0 1133 92 128 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow0At128 : checkPacketWindow 0 0 1133 128 703 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow0At703 : checkPacketWindow 0 0 1133 703 847 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow0At847 : checkPacketWindow 0 0 1133 847 1015 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow0At1015 : checkPacketWindow 0 0 1133 1015 1133 = true := by
  decide +kernel

theorem heavyRoot0 : checkPacketRoot 0 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 15
  · exact ⟨0,15,by omega,h0,heavyWindow0At0⟩
  by_cases h15 : b.val < 24
  · exact ⟨15,24,by omega,h15,heavyWindow0At15⟩
  by_cases h24 : b.val < 36
  · exact ⟨24,36,by omega,h24,heavyWindow0At24⟩
  by_cases h36 : b.val < 48
  · exact ⟨36,48,by omega,h36,heavyWindow0At36⟩
  by_cases h48 : b.val < 65
  · exact ⟨48,65,by omega,h48,heavyWindow0At48⟩
  by_cases h65 : b.val < 92
  · exact ⟨65,92,by omega,h65,heavyWindow0At65⟩
  by_cases h92 : b.val < 128
  · exact ⟨92,128,by omega,h92,heavyWindow0At92⟩
  by_cases h128 : b.val < 703
  · exact ⟨128,703,by omega,h128,heavyWindow0At128⟩
  by_cases h703 : b.val < 847
  · exact ⟨703,847,by omega,h703,heavyWindow0At703⟩
  by_cases h847 : b.val < 1015
  · exact ⟨847,1015,by omega,h847,heavyWindow0At847⟩
  exact ⟨1015,1133,by omega,b.isLt,heavyWindow0At1015⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow1At0 : checkPacketWindow 1 0 1133 0 15 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow1At15 : checkPacketWindow 1 0 1133 15 21 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow1At21 : checkPacketWindow 1 0 1133 21 30 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow1At30 : checkPacketWindow 1 0 1133 30 43 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow1At43 : checkPacketWindow 1 0 1133 43 57 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow1At57 : checkPacketWindow 1 0 1133 57 83 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow1At83 : checkPacketWindow 1 0 1133 83 117 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow1At117 : checkPacketWindow 1 0 1133 117 591 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow1At591 : checkPacketWindow 1 0 1133 591 771 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow1At771 : checkPacketWindow 1 0 1133 771 952 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow1At952 : checkPacketWindow 1 0 1133 952 1133 = true := by
  decide +kernel

theorem heavyRoot1 : checkPacketRoot 1 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 15
  · exact ⟨0,15,by omega,h0,heavyWindow1At0⟩
  by_cases h15 : b.val < 21
  · exact ⟨15,21,by omega,h15,heavyWindow1At15⟩
  by_cases h21 : b.val < 30
  · exact ⟨21,30,by omega,h21,heavyWindow1At21⟩
  by_cases h30 : b.val < 43
  · exact ⟨30,43,by omega,h30,heavyWindow1At30⟩
  by_cases h43 : b.val < 57
  · exact ⟨43,57,by omega,h43,heavyWindow1At43⟩
  by_cases h57 : b.val < 83
  · exact ⟨57,83,by omega,h57,heavyWindow1At57⟩
  by_cases h83 : b.val < 117
  · exact ⟨83,117,by omega,h83,heavyWindow1At83⟩
  by_cases h117 : b.val < 591
  · exact ⟨117,591,by omega,h117,heavyWindow1At117⟩
  by_cases h591 : b.val < 771
  · exact ⟨591,771,by omega,h591,heavyWindow1At591⟩
  by_cases h771 : b.val < 952
  · exact ⟨771,952,by omega,h771,heavyWindow1At771⟩
  exact ⟨952,1133,by omega,b.isLt,heavyWindow1At952⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow2At0 : checkPacketWindow 2 0 1133 0 16 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow2At16 : checkPacketWindow 2 0 1133 16 21 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow2At21 : checkPacketWindow 2 0 1133 21 30 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow2At30 : checkPacketWindow 2 0 1133 30 44 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow2At44 : checkPacketWindow 2 0 1133 44 58 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow2At58 : checkPacketWindow 2 0 1133 58 79 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow2At79 : checkPacketWindow 2 0 1133 79 117 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow2At117 : checkPacketWindow 2 0 1133 117 619 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow2At619 : checkPacketWindow 2 0 1133 619 759 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow2At759 : checkPacketWindow 2 0 1133 759 937 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow2At937 : checkPacketWindow 2 0 1133 937 1133 = true := by
  decide +kernel

theorem heavyRoot2 : checkPacketRoot 2 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 16
  · exact ⟨0,16,by omega,h0,heavyWindow2At0⟩
  by_cases h16 : b.val < 21
  · exact ⟨16,21,by omega,h16,heavyWindow2At16⟩
  by_cases h21 : b.val < 30
  · exact ⟨21,30,by omega,h21,heavyWindow2At21⟩
  by_cases h30 : b.val < 44
  · exact ⟨30,44,by omega,h30,heavyWindow2At30⟩
  by_cases h44 : b.val < 58
  · exact ⟨44,58,by omega,h44,heavyWindow2At44⟩
  by_cases h58 : b.val < 79
  · exact ⟨58,79,by omega,h58,heavyWindow2At58⟩
  by_cases h79 : b.val < 117
  · exact ⟨79,117,by omega,h79,heavyWindow2At79⟩
  by_cases h117 : b.val < 619
  · exact ⟨117,619,by omega,h117,heavyWindow2At117⟩
  by_cases h619 : b.val < 759
  · exact ⟨619,759,by omega,h619,heavyWindow2At619⟩
  by_cases h759 : b.val < 937
  · exact ⟨759,937,by omega,h759,heavyWindow2At759⟩
  exact ⟨937,1133,by omega,b.isLt,heavyWindow2At937⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow3At0 : checkPacketWindow 3 0 1133 0 17 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow3At17 : checkPacketWindow 3 0 1133 17 27 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow3At27 : checkPacketWindow 3 0 1133 27 37 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow3At37 : checkPacketWindow 3 0 1133 37 51 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow3At51 : checkPacketWindow 3 0 1133 51 65 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow3At65 : checkPacketWindow 3 0 1133 65 92 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow3At92 : checkPacketWindow 3 0 1133 92 252 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow3At252 : checkPacketWindow 3 0 1133 252 741 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow3At741 : checkPacketWindow 3 0 1133 741 816 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow3At816 : checkPacketWindow 3 0 1133 816 1037 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow3At1037 : checkPacketWindow 3 0 1133 1037 1133 = true := by
  decide +kernel

theorem heavyRoot3 : checkPacketRoot 3 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 17
  · exact ⟨0,17,by omega,h0,heavyWindow3At0⟩
  by_cases h17 : b.val < 27
  · exact ⟨17,27,by omega,h17,heavyWindow3At17⟩
  by_cases h27 : b.val < 37
  · exact ⟨27,37,by omega,h27,heavyWindow3At27⟩
  by_cases h37 : b.val < 51
  · exact ⟨37,51,by omega,h37,heavyWindow3At37⟩
  by_cases h51 : b.val < 65
  · exact ⟨51,65,by omega,h51,heavyWindow3At51⟩
  by_cases h65 : b.val < 92
  · exact ⟨65,92,by omega,h65,heavyWindow3At65⟩
  by_cases h92 : b.val < 252
  · exact ⟨92,252,by omega,h92,heavyWindow3At92⟩
  by_cases h252 : b.val < 741
  · exact ⟨252,741,by omega,h252,heavyWindow3At252⟩
  by_cases h741 : b.val < 816
  · exact ⟨741,816,by omega,h741,heavyWindow3At741⟩
  by_cases h816 : b.val < 1037
  · exact ⟨816,1037,by omega,h816,heavyWindow3At816⟩
  exact ⟨1037,1133,by omega,b.isLt,heavyWindow3At1037⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow4At0 : checkPacketWindow 4 0 1133 0 15 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow4At15 : checkPacketWindow 4 0 1133 15 24 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow4At24 : checkPacketWindow 4 0 1133 24 34 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow4At34 : checkPacketWindow 4 0 1133 34 51 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow4At51 : checkPacketWindow 4 0 1133 51 69 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow4At69 : checkPacketWindow 4 0 1133 69 90 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow4At90 : checkPacketWindow 4 0 1133 90 134 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow4At134 : checkPacketWindow 4 0 1133 134 724 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow4At724 : checkPacketWindow 4 0 1133 724 804 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow4At804 : checkPacketWindow 4 0 1133 804 953 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow4At953 : checkPacketWindow 4 0 1133 953 1133 = true := by
  decide +kernel

theorem heavyRoot4 : checkPacketRoot 4 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 15
  · exact ⟨0,15,by omega,h0,heavyWindow4At0⟩
  by_cases h15 : b.val < 24
  · exact ⟨15,24,by omega,h15,heavyWindow4At15⟩
  by_cases h24 : b.val < 34
  · exact ⟨24,34,by omega,h24,heavyWindow4At24⟩
  by_cases h34 : b.val < 51
  · exact ⟨34,51,by omega,h34,heavyWindow4At34⟩
  by_cases h51 : b.val < 69
  · exact ⟨51,69,by omega,h51,heavyWindow4At51⟩
  by_cases h69 : b.val < 90
  · exact ⟨69,90,by omega,h69,heavyWindow4At69⟩
  by_cases h90 : b.val < 134
  · exact ⟨90,134,by omega,h90,heavyWindow4At90⟩
  by_cases h134 : b.val < 724
  · exact ⟨134,724,by omega,h134,heavyWindow4At134⟩
  by_cases h724 : b.val < 804
  · exact ⟨724,804,by omega,h724,heavyWindow4At724⟩
  by_cases h804 : b.val < 953
  · exact ⟨804,953,by omega,h804,heavyWindow4At804⟩
  exact ⟨953,1133,by omega,b.isLt,heavyWindow4At953⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow5At0 : checkPacketWindow 5 0 1133 0 19 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow5At19 : checkPacketWindow 5 0 1133 19 31 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow5At31 : checkPacketWindow 5 0 1133 31 42 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow5At42 : checkPacketWindow 5 0 1133 42 56 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow5At56 : checkPacketWindow 5 0 1133 56 72 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow5At72 : checkPacketWindow 5 0 1133 72 98 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow5At98 : checkPacketWindow 5 0 1133 98 173 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow5At173 : checkPacketWindow 5 0 1133 173 753 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow5At753 : checkPacketWindow 5 0 1133 753 934 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow5At934 : checkPacketWindow 5 0 1133 934 1133 = true := by
  decide +kernel

theorem heavyRoot5 : checkPacketRoot 5 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 19
  · exact ⟨0,19,by omega,h0,heavyWindow5At0⟩
  by_cases h19 : b.val < 31
  · exact ⟨19,31,by omega,h19,heavyWindow5At19⟩
  by_cases h31 : b.val < 42
  · exact ⟨31,42,by omega,h31,heavyWindow5At31⟩
  by_cases h42 : b.val < 56
  · exact ⟨42,56,by omega,h42,heavyWindow5At42⟩
  by_cases h56 : b.val < 72
  · exact ⟨56,72,by omega,h56,heavyWindow5At56⟩
  by_cases h72 : b.val < 98
  · exact ⟨72,98,by omega,h72,heavyWindow5At72⟩
  by_cases h98 : b.val < 173
  · exact ⟨98,173,by omega,h98,heavyWindow5At98⟩
  by_cases h173 : b.val < 753
  · exact ⟨173,753,by omega,h173,heavyWindow5At173⟩
  by_cases h753 : b.val < 934
  · exact ⟨753,934,by omega,h753,heavyWindow5At753⟩
  exact ⟨934,1133,by omega,b.isLt,heavyWindow5At934⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow6At0 : checkPacketWindow 6 0 1133 0 23 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow6At23 : checkPacketWindow 6 0 1133 23 32 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow6At32 : checkPacketWindow 6 0 1133 32 45 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow6At45 : checkPacketWindow 6 0 1133 45 66 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow6At66 : checkPacketWindow 6 0 1133 66 94 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow6At94 : checkPacketWindow 6 0 1133 94 136 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow6At136 : checkPacketWindow 6 0 1133 136 731 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow6At731 : checkPacketWindow 6 0 1133 731 902 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow6At902 : checkPacketWindow 6 0 1133 902 1133 = true := by
  decide +kernel

theorem heavyRoot6 : checkPacketRoot 6 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 23
  · exact ⟨0,23,by omega,h0,heavyWindow6At0⟩
  by_cases h23 : b.val < 32
  · exact ⟨23,32,by omega,h23,heavyWindow6At23⟩
  by_cases h32 : b.val < 45
  · exact ⟨32,45,by omega,h32,heavyWindow6At32⟩
  by_cases h45 : b.val < 66
  · exact ⟨45,66,by omega,h45,heavyWindow6At45⟩
  by_cases h66 : b.val < 94
  · exact ⟨66,94,by omega,h66,heavyWindow6At66⟩
  by_cases h94 : b.val < 136
  · exact ⟨94,136,by omega,h94,heavyWindow6At94⟩
  by_cases h136 : b.val < 731
  · exact ⟨136,731,by omega,h136,heavyWindow6At136⟩
  by_cases h731 : b.val < 902
  · exact ⟨731,902,by omega,h731,heavyWindow6At731⟩
  exact ⟨902,1133,by omega,b.isLt,heavyWindow6At902⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow7At0 : checkPacketWindow 7 0 1133 0 11 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow7At11 : checkPacketWindow 7 0 1133 11 17 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow7At17 : checkPacketWindow 7 0 1133 17 21 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow7At21 : checkPacketWindow 7 0 1133 21 26 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow7At26 : checkPacketWindow 7 0 1133 26 30 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow7At30 : checkPacketWindow 7 0 1133 30 32 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow7At32 : checkPacketWindow 7 0 1133 32 39 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow7At39 : checkPacketWindow 7 0 1133 39 44 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow7At44 : checkPacketWindow 7 0 1133 44 51 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow7At51 : checkPacketWindow 7 0 1133 51 65 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow7At65 : checkPacketWindow 7 0 1133 65 72 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow7At72 : checkPacketWindow 7 0 1133 72 81 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow7At81 : checkPacketWindow 7 0 1133 81 95 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow7At95 : checkPacketWindow 7 0 1133 95 102 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow7At102 : checkPacketWindow 7 0 1133 102 116 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow7At116 : checkPacketWindow 7 0 1133 116 120 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow7At120 : checkPacketWindow 7 0 1133 120 155 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow7At155 : checkPacketWindow 7 0 1133 155 624 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow7At624 : checkPacketWindow 7 0 1133 624 793 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow7At793 : checkPacketWindow 7 0 1133 793 842 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow7At842 : checkPacketWindow 7 0 1133 842 969 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow7At969 : checkPacketWindow 7 0 1133 969 1024 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow7At1024 : checkPacketWindow 7 0 1133 1024 1127 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow7At1127 : checkPacketWindow 7 0 1133 1127 1133 = true := by
  decide +kernel

theorem heavyRoot7 : checkPacketRoot 7 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 11
  · exact ⟨0,11,by omega,h0,heavyWindow7At0⟩
  by_cases h11 : b.val < 17
  · exact ⟨11,17,by omega,h11,heavyWindow7At11⟩
  by_cases h17 : b.val < 21
  · exact ⟨17,21,by omega,h17,heavyWindow7At17⟩
  by_cases h21 : b.val < 26
  · exact ⟨21,26,by omega,h21,heavyWindow7At21⟩
  by_cases h26 : b.val < 30
  · exact ⟨26,30,by omega,h26,heavyWindow7At26⟩
  by_cases h30 : b.val < 32
  · exact ⟨30,32,by omega,h30,heavyWindow7At30⟩
  by_cases h32 : b.val < 39
  · exact ⟨32,39,by omega,h32,heavyWindow7At32⟩
  by_cases h39 : b.val < 44
  · exact ⟨39,44,by omega,h39,heavyWindow7At39⟩
  by_cases h44 : b.val < 51
  · exact ⟨44,51,by omega,h44,heavyWindow7At44⟩
  by_cases h51 : b.val < 65
  · exact ⟨51,65,by omega,h51,heavyWindow7At51⟩
  by_cases h65 : b.val < 72
  · exact ⟨65,72,by omega,h65,heavyWindow7At65⟩
  by_cases h72 : b.val < 81
  · exact ⟨72,81,by omega,h72,heavyWindow7At72⟩
  by_cases h81 : b.val < 95
  · exact ⟨81,95,by omega,h81,heavyWindow7At81⟩
  by_cases h95 : b.val < 102
  · exact ⟨95,102,by omega,h95,heavyWindow7At95⟩
  by_cases h102 : b.val < 116
  · exact ⟨102,116,by omega,h102,heavyWindow7At102⟩
  by_cases h116 : b.val < 120
  · exact ⟨116,120,by omega,h116,heavyWindow7At116⟩
  by_cases h120 : b.val < 155
  · exact ⟨120,155,by omega,h120,heavyWindow7At120⟩
  by_cases h155 : b.val < 624
  · exact ⟨155,624,by omega,h155,heavyWindow7At155⟩
  by_cases h624 : b.val < 793
  · exact ⟨624,793,by omega,h624,heavyWindow7At624⟩
  by_cases h793 : b.val < 842
  · exact ⟨793,842,by omega,h793,heavyWindow7At793⟩
  by_cases h842 : b.val < 969
  · exact ⟨842,969,by omega,h842,heavyWindow7At842⟩
  by_cases h969 : b.val < 1024
  · exact ⟨969,1024,by omega,h969,heavyWindow7At969⟩
  by_cases h1024 : b.val < 1127
  · exact ⟨1024,1127,by omega,h1024,heavyWindow7At1024⟩
  exact ⟨1127,1133,by omega,b.isLt,heavyWindow7At1127⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow8At0 : checkPacketWindow 8 0 1133 0 13 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow8At13 : checkPacketWindow 8 0 1133 13 18 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow8At18 : checkPacketWindow 8 0 1133 18 19 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow8At19 : checkPacketWindow 8 0 1133 19 22 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow8At22 : checkPacketWindow 8 0 1133 22 28 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow8At28 : checkPacketWindow 8 0 1133 28 38 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow8At38 : checkPacketWindow 8 0 1133 38 47 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow8At47 : checkPacketWindow 8 0 1133 47 59 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow8At59 : checkPacketWindow 8 0 1133 59 72 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow8At72 : checkPacketWindow 8 0 1133 72 73 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow8At73 : checkPacketWindow 8 0 1133 73 80 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow8At80 : checkPacketWindow 8 0 1133 80 87 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow8At87 : checkPacketWindow 8 0 1133 87 89 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow8At89 : checkPacketWindow 8 0 1133 89 110 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow8At110 : checkPacketWindow 8 0 1133 110 184 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow8At184 : checkPacketWindow 8 0 1133 184 728 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow8At728 : checkPacketWindow 8 0 1133 728 784 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow8At784 : checkPacketWindow 8 0 1133 784 903 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow8At903 : checkPacketWindow 8 0 1133 903 1028 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow8At1028 : checkPacketWindow 8 0 1133 1028 1125 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow8At1125 : checkPacketWindow 8 0 1133 1125 1130 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow8At1130 : checkPacketWindow 8 0 1133 1130 1133 = true := by
  decide +kernel

theorem heavyRoot8 : checkPacketRoot 8 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 13
  · exact ⟨0,13,by omega,h0,heavyWindow8At0⟩
  by_cases h13 : b.val < 18
  · exact ⟨13,18,by omega,h13,heavyWindow8At13⟩
  by_cases h18 : b.val < 19
  · exact ⟨18,19,by omega,h18,heavyWindow8At18⟩
  by_cases h19 : b.val < 22
  · exact ⟨19,22,by omega,h19,heavyWindow8At19⟩
  by_cases h22 : b.val < 28
  · exact ⟨22,28,by omega,h22,heavyWindow8At22⟩
  by_cases h28 : b.val < 38
  · exact ⟨28,38,by omega,h28,heavyWindow8At28⟩
  by_cases h38 : b.val < 47
  · exact ⟨38,47,by omega,h38,heavyWindow8At38⟩
  by_cases h47 : b.val < 59
  · exact ⟨47,59,by omega,h47,heavyWindow8At47⟩
  by_cases h59 : b.val < 72
  · exact ⟨59,72,by omega,h59,heavyWindow8At59⟩
  by_cases h72 : b.val < 73
  · exact ⟨72,73,by omega,h72,heavyWindow8At72⟩
  by_cases h73 : b.val < 80
  · exact ⟨73,80,by omega,h73,heavyWindow8At73⟩
  by_cases h80 : b.val < 87
  · exact ⟨80,87,by omega,h80,heavyWindow8At80⟩
  by_cases h87 : b.val < 89
  · exact ⟨87,89,by omega,h87,heavyWindow8At87⟩
  by_cases h89 : b.val < 110
  · exact ⟨89,110,by omega,h89,heavyWindow8At89⟩
  by_cases h110 : b.val < 184
  · exact ⟨110,184,by omega,h110,heavyWindow8At110⟩
  by_cases h184 : b.val < 728
  · exact ⟨184,728,by omega,h184,heavyWindow8At184⟩
  by_cases h728 : b.val < 784
  · exact ⟨728,784,by omega,h728,heavyWindow8At728⟩
  by_cases h784 : b.val < 903
  · exact ⟨784,903,by omega,h784,heavyWindow8At784⟩
  by_cases h903 : b.val < 1028
  · exact ⟨903,1028,by omega,h903,heavyWindow8At903⟩
  by_cases h1028 : b.val < 1125
  · exact ⟨1028,1125,by omega,h1028,heavyWindow8At1028⟩
  by_cases h1125 : b.val < 1130
  · exact ⟨1125,1130,by omega,h1125,heavyWindow8At1125⟩
  exact ⟨1130,1133,by omega,b.isLt,heavyWindow8At1130⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow9At0 : checkPacketWindow 9 0 1133 0 19 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow9At19 : checkPacketWindow 9 0 1133 19 35 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow9At35 : checkPacketWindow 9 0 1133 35 46 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow9At46 : checkPacketWindow 9 0 1133 46 67 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow9At67 : checkPacketWindow 9 0 1133 67 90 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow9At90 : checkPacketWindow 9 0 1133 90 116 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow9At116 : checkPacketWindow 9 0 1133 116 462 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow9At462 : checkPacketWindow 9 0 1133 462 862 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow9At862 : checkPacketWindow 9 0 1133 862 1016 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow9At1016 : checkPacketWindow 9 0 1133 1016 1133 = true := by
  decide +kernel

theorem heavyRoot9 : checkPacketRoot 9 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 19
  · exact ⟨0,19,by omega,h0,heavyWindow9At0⟩
  by_cases h19 : b.val < 35
  · exact ⟨19,35,by omega,h19,heavyWindow9At19⟩
  by_cases h35 : b.val < 46
  · exact ⟨35,46,by omega,h35,heavyWindow9At35⟩
  by_cases h46 : b.val < 67
  · exact ⟨46,67,by omega,h46,heavyWindow9At46⟩
  by_cases h67 : b.val < 90
  · exact ⟨67,90,by omega,h67,heavyWindow9At67⟩
  by_cases h90 : b.val < 116
  · exact ⟨90,116,by omega,h90,heavyWindow9At90⟩
  by_cases h116 : b.val < 462
  · exact ⟨116,462,by omega,h116,heavyWindow9At116⟩
  by_cases h462 : b.val < 862
  · exact ⟨462,862,by omega,h462,heavyWindow9At462⟩
  by_cases h862 : b.val < 1016
  · exact ⟨862,1016,by omega,h862,heavyWindow9At862⟩
  exact ⟨1016,1133,by omega,b.isLt,heavyWindow9At1016⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow10At0 : checkPacketWindow 10 0 1133 0 27 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow10At27 : checkPacketWindow 10 0 1133 27 40 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow10At40 : checkPacketWindow 10 0 1133 40 54 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow10At54 : checkPacketWindow 10 0 1133 54 75 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow10At75 : checkPacketWindow 10 0 1133 75 103 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow10At103 : checkPacketWindow 10 0 1133 103 192 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow10At192 : checkPacketWindow 10 0 1133 192 768 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow10At768 : checkPacketWindow 10 0 1133 768 976 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow10At976 : checkPacketWindow 10 0 1133 976 1133 = true := by
  decide +kernel

theorem heavyRoot10 : checkPacketRoot 10 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 27
  · exact ⟨0,27,by omega,h0,heavyWindow10At0⟩
  by_cases h27 : b.val < 40
  · exact ⟨27,40,by omega,h27,heavyWindow10At27⟩
  by_cases h40 : b.val < 54
  · exact ⟨40,54,by omega,h40,heavyWindow10At40⟩
  by_cases h54 : b.val < 75
  · exact ⟨54,75,by omega,h54,heavyWindow10At54⟩
  by_cases h75 : b.val < 103
  · exact ⟨75,103,by omega,h75,heavyWindow10At75⟩
  by_cases h103 : b.val < 192
  · exact ⟨103,192,by omega,h103,heavyWindow10At103⟩
  by_cases h192 : b.val < 768
  · exact ⟨192,768,by omega,h192,heavyWindow10At192⟩
  by_cases h768 : b.val < 976
  · exact ⟨768,976,by omega,h768,heavyWindow10At768⟩
  exact ⟨976,1133,by omega,b.isLt,heavyWindow10At976⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow11At0 : checkPacketWindow 11 0 1133 0 25 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow11At25 : checkPacketWindow 11 0 1133 25 42 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow11At42 : checkPacketWindow 11 0 1133 42 56 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow11At56 : checkPacketWindow 11 0 1133 56 77 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow11At77 : checkPacketWindow 11 0 1133 77 111 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow11At111 : checkPacketWindow 11 0 1133 111 729 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow11At729 : checkPacketWindow 11 0 1133 729 893 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow11At893 : checkPacketWindow 11 0 1133 893 1133 = true := by
  decide +kernel

theorem heavyRoot11 : checkPacketRoot 11 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 25
  · exact ⟨0,25,by omega,h0,heavyWindow11At0⟩
  by_cases h25 : b.val < 42
  · exact ⟨25,42,by omega,h25,heavyWindow11At25⟩
  by_cases h42 : b.val < 56
  · exact ⟨42,56,by omega,h42,heavyWindow11At42⟩
  by_cases h56 : b.val < 77
  · exact ⟨56,77,by omega,h56,heavyWindow11At56⟩
  by_cases h77 : b.val < 111
  · exact ⟨77,111,by omega,h77,heavyWindow11At77⟩
  by_cases h111 : b.val < 729
  · exact ⟨111,729,by omega,h111,heavyWindow11At111⟩
  by_cases h729 : b.val < 893
  · exact ⟨729,893,by omega,h729,heavyWindow11At729⟩
  exact ⟨893,1133,by omega,b.isLt,heavyWindow11At893⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow12At0 : checkPacketWindow 12 0 1133 0 26 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow12At26 : checkPacketWindow 12 0 1133 26 38 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow12At38 : checkPacketWindow 12 0 1133 38 50 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow12At50 : checkPacketWindow 12 0 1133 50 71 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow12At71 : checkPacketWindow 12 0 1133 71 99 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow12At99 : checkPacketWindow 12 0 1133 99 204 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow12At204 : checkPacketWindow 12 0 1133 204 799 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow12At799 : checkPacketWindow 12 0 1133 799 1019 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow12At1019 : checkPacketWindow 12 0 1133 1019 1133 = true := by
  decide +kernel

theorem heavyRoot12 : checkPacketRoot 12 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 26
  · exact ⟨0,26,by omega,h0,heavyWindow12At0⟩
  by_cases h26 : b.val < 38
  · exact ⟨26,38,by omega,h26,heavyWindow12At26⟩
  by_cases h38 : b.val < 50
  · exact ⟨38,50,by omega,h38,heavyWindow12At38⟩
  by_cases h50 : b.val < 71
  · exact ⟨50,71,by omega,h50,heavyWindow12At50⟩
  by_cases h71 : b.val < 99
  · exact ⟨71,99,by omega,h71,heavyWindow12At71⟩
  by_cases h99 : b.val < 204
  · exact ⟨99,204,by omega,h99,heavyWindow12At99⟩
  by_cases h204 : b.val < 799
  · exact ⟨204,799,by omega,h204,heavyWindow12At204⟩
  by_cases h799 : b.val < 1019
  · exact ⟨799,1019,by omega,h799,heavyWindow12At799⟩
  exact ⟨1019,1133,by omega,b.isLt,heavyWindow12At1019⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow13At0 : checkPacketWindow 13 0 1133 0 20 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow13At20 : checkPacketWindow 13 0 1133 20 30 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow13At30 : checkPacketWindow 13 0 1133 30 40 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow13At40 : checkPacketWindow 13 0 1133 40 54 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow13At54 : checkPacketWindow 13 0 1133 54 79 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow13At79 : checkPacketWindow 13 0 1133 79 116 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow13At116 : checkPacketWindow 13 0 1133 116 733 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow13At733 : checkPacketWindow 13 0 1133 733 884 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow13At884 : checkPacketWindow 13 0 1133 884 1046 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow13At1046 : checkPacketWindow 13 0 1133 1046 1133 = true := by
  decide +kernel

theorem heavyRoot13 : checkPacketRoot 13 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 20
  · exact ⟨0,20,by omega,h0,heavyWindow13At0⟩
  by_cases h20 : b.val < 30
  · exact ⟨20,30,by omega,h20,heavyWindow13At20⟩
  by_cases h30 : b.val < 40
  · exact ⟨30,40,by omega,h30,heavyWindow13At30⟩
  by_cases h40 : b.val < 54
  · exact ⟨40,54,by omega,h40,heavyWindow13At40⟩
  by_cases h54 : b.val < 79
  · exact ⟨54,79,by omega,h54,heavyWindow13At54⟩
  by_cases h79 : b.val < 116
  · exact ⟨79,116,by omega,h79,heavyWindow13At79⟩
  by_cases h116 : b.val < 733
  · exact ⟨116,733,by omega,h116,heavyWindow13At116⟩
  by_cases h733 : b.val < 884
  · exact ⟨733,884,by omega,h733,heavyWindow13At733⟩
  by_cases h884 : b.val < 1046
  · exact ⟨884,1046,by omega,h884,heavyWindow13At884⟩
  exact ⟨1046,1133,by omega,b.isLt,heavyWindow13At1046⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow14At0 : checkPacketWindow 14 0 1133 0 21 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow14At21 : checkPacketWindow 14 0 1133 21 33 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow14At33 : checkPacketWindow 14 0 1133 33 47 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow14At47 : checkPacketWindow 14 0 1133 47 66 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow14At66 : checkPacketWindow 14 0 1133 66 87 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow14At87 : checkPacketWindow 14 0 1133 87 121 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow14At121 : checkPacketWindow 14 0 1133 121 736 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow14At736 : checkPacketWindow 14 0 1133 736 886 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow14At886 : checkPacketWindow 14 0 1133 886 1133 = true := by
  decide +kernel

theorem heavyRoot14 : checkPacketRoot 14 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 21
  · exact ⟨0,21,by omega,h0,heavyWindow14At0⟩
  by_cases h21 : b.val < 33
  · exact ⟨21,33,by omega,h21,heavyWindow14At21⟩
  by_cases h33 : b.val < 47
  · exact ⟨33,47,by omega,h33,heavyWindow14At33⟩
  by_cases h47 : b.val < 66
  · exact ⟨47,66,by omega,h47,heavyWindow14At47⟩
  by_cases h66 : b.val < 87
  · exact ⟨66,87,by omega,h66,heavyWindow14At66⟩
  by_cases h87 : b.val < 121
  · exact ⟨87,121,by omega,h87,heavyWindow14At87⟩
  by_cases h121 : b.val < 736
  · exact ⟨121,736,by omega,h121,heavyWindow14At121⟩
  by_cases h736 : b.val < 886
  · exact ⟨736,886,by omega,h736,heavyWindow14At736⟩
  exact ⟨886,1133,by omega,b.isLt,heavyWindow14At886⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow15At0 : checkPacketWindow 15 0 1133 0 22 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow15At22 : checkPacketWindow 15 0 1133 22 35 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow15At35 : checkPacketWindow 15 0 1133 35 49 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow15At49 : checkPacketWindow 15 0 1133 49 67 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow15At67 : checkPacketWindow 15 0 1133 67 88 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow15At88 : checkPacketWindow 15 0 1133 88 189 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow15At189 : checkPacketWindow 15 0 1133 189 754 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow15At754 : checkPacketWindow 15 0 1133 754 926 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow15At926 : checkPacketWindow 15 0 1133 926 1133 = true := by
  decide +kernel

theorem heavyRoot15 : checkPacketRoot 15 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 22
  · exact ⟨0,22,by omega,h0,heavyWindow15At0⟩
  by_cases h22 : b.val < 35
  · exact ⟨22,35,by omega,h22,heavyWindow15At22⟩
  by_cases h35 : b.val < 49
  · exact ⟨35,49,by omega,h35,heavyWindow15At35⟩
  by_cases h49 : b.val < 67
  · exact ⟨49,67,by omega,h49,heavyWindow15At49⟩
  by_cases h67 : b.val < 88
  · exact ⟨67,88,by omega,h67,heavyWindow15At67⟩
  by_cases h88 : b.val < 189
  · exact ⟨88,189,by omega,h88,heavyWindow15At88⟩
  by_cases h189 : b.val < 754
  · exact ⟨189,754,by omega,h189,heavyWindow15At189⟩
  by_cases h754 : b.val < 926
  · exact ⟨754,926,by omega,h754,heavyWindow15At754⟩
  exact ⟨926,1133,by omega,b.isLt,heavyWindow15At926⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow16At0 : checkPacketWindow 16 0 1133 0 33 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow16At33 : checkPacketWindow 16 0 1133 33 47 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow16At47 : checkPacketWindow 16 0 1133 47 61 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow16At61 : checkPacketWindow 16 0 1133 61 82 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow16At82 : checkPacketWindow 16 0 1133 82 109 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow16At109 : checkPacketWindow 16 0 1133 109 550 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow16At550 : checkPacketWindow 16 0 1133 550 928 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow16At928 : checkPacketWindow 16 0 1133 928 1133 = true := by
  decide +kernel

theorem heavyRoot16 : checkPacketRoot 16 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 33
  · exact ⟨0,33,by omega,h0,heavyWindow16At0⟩
  by_cases h33 : b.val < 47
  · exact ⟨33,47,by omega,h33,heavyWindow16At33⟩
  by_cases h47 : b.val < 61
  · exact ⟨47,61,by omega,h47,heavyWindow16At47⟩
  by_cases h61 : b.val < 82
  · exact ⟨61,82,by omega,h61,heavyWindow16At61⟩
  by_cases h82 : b.val < 109
  · exact ⟨82,109,by omega,h82,heavyWindow16At82⟩
  by_cases h109 : b.val < 550
  · exact ⟨109,550,by omega,h109,heavyWindow16At109⟩
  by_cases h550 : b.val < 928
  · exact ⟨550,928,by omega,h550,heavyWindow16At550⟩
  exact ⟨928,1133,by omega,b.isLt,heavyWindow16At928⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow17At0 : checkPacketWindow 17 0 1133 0 28 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow17At28 : checkPacketWindow 17 0 1133 28 30 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow17At30 : checkPacketWindow 17 0 1133 30 31 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow17At31 : checkPacketWindow 17 0 1133 31 37 = true := by
  decide +kernel

end JR13
