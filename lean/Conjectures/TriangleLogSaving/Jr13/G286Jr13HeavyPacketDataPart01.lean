import Conjectures.TriangleLogSaving.Jr13.G286Jr13HeavyPacketDataPart00

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow17At37 : checkPacketWindow 17 0 1133 37 44 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow17At44 : checkPacketWindow 17 0 1133 44 51 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow17At51 : checkPacketWindow 17 0 1133 51 58 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow17At58 : checkPacketWindow 17 0 1133 58 65 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow17At65 : checkPacketWindow 17 0 1133 65 72 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow17At72 : checkPacketWindow 17 0 1133 72 77 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow17At77 : checkPacketWindow 17 0 1133 77 84 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow17At84 : checkPacketWindow 17 0 1133 84 87 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow17At87 : checkPacketWindow 17 0 1133 87 93 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow17At93 : checkPacketWindow 17 0 1133 93 121 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow17At121 : checkPacketWindow 17 0 1133 121 201 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow17At201 : checkPacketWindow 17 0 1133 201 761 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow17At761 : checkPacketWindow 17 0 1133 761 793 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow17At793 : checkPacketWindow 17 0 1133 793 796 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow17At796 : checkPacketWindow 17 0 1133 796 942 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow17At942 : checkPacketWindow 17 0 1133 942 1130 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow17At1130 : checkPacketWindow 17 0 1133 1130 1133 = true := by
  decide +kernel

theorem heavyRoot17 : checkPacketRoot 17 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 28
  · exact ⟨0,28,by omega,h0,heavyWindow17At0⟩
  by_cases h28 : b.val < 30
  · exact ⟨28,30,by omega,h28,heavyWindow17At28⟩
  by_cases h30 : b.val < 31
  · exact ⟨30,31,by omega,h30,heavyWindow17At30⟩
  by_cases h31 : b.val < 37
  · exact ⟨31,37,by omega,h31,heavyWindow17At31⟩
  by_cases h37 : b.val < 44
  · exact ⟨37,44,by omega,h37,heavyWindow17At37⟩
  by_cases h44 : b.val < 51
  · exact ⟨44,51,by omega,h44,heavyWindow17At44⟩
  by_cases h51 : b.val < 58
  · exact ⟨51,58,by omega,h51,heavyWindow17At51⟩
  by_cases h58 : b.val < 65
  · exact ⟨58,65,by omega,h58,heavyWindow17At58⟩
  by_cases h65 : b.val < 72
  · exact ⟨65,72,by omega,h65,heavyWindow17At65⟩
  by_cases h72 : b.val < 77
  · exact ⟨72,77,by omega,h72,heavyWindow17At72⟩
  by_cases h77 : b.val < 84
  · exact ⟨77,84,by omega,h77,heavyWindow17At77⟩
  by_cases h84 : b.val < 87
  · exact ⟨84,87,by omega,h84,heavyWindow17At84⟩
  by_cases h87 : b.val < 93
  · exact ⟨87,93,by omega,h87,heavyWindow17At87⟩
  by_cases h93 : b.val < 121
  · exact ⟨93,121,by omega,h93,heavyWindow17At93⟩
  by_cases h121 : b.val < 201
  · exact ⟨121,201,by omega,h121,heavyWindow17At121⟩
  by_cases h201 : b.val < 761
  · exact ⟨201,761,by omega,h201,heavyWindow17At201⟩
  by_cases h761 : b.val < 793
  · exact ⟨761,793,by omega,h761,heavyWindow17At761⟩
  by_cases h793 : b.val < 796
  · exact ⟨793,796,by omega,h793,heavyWindow17At793⟩
  by_cases h796 : b.val < 942
  · exact ⟨796,942,by omega,h796,heavyWindow17At796⟩
  by_cases h942 : b.val < 1130
  · exact ⟨942,1130,by omega,h942,heavyWindow17At942⟩
  exact ⟨1130,1133,by omega,b.isLt,heavyWindow17At1130⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow18At0 : checkPacketWindow 18 0 1133 0 36 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow18At36 : checkPacketWindow 18 0 1133 36 50 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow18At50 : checkPacketWindow 18 0 1133 50 64 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow18At64 : checkPacketWindow 18 0 1133 64 91 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow18At91 : checkPacketWindow 18 0 1133 91 207 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow18At207 : checkPacketWindow 18 0 1133 207 896 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow18At896 : checkPacketWindow 18 0 1133 896 1133 = true := by
  decide +kernel

theorem heavyRoot18 : checkPacketRoot 18 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 36
  · exact ⟨0,36,by omega,h0,heavyWindow18At0⟩
  by_cases h36 : b.val < 50
  · exact ⟨36,50,by omega,h36,heavyWindow18At36⟩
  by_cases h50 : b.val < 64
  · exact ⟨50,64,by omega,h50,heavyWindow18At50⟩
  by_cases h64 : b.val < 91
  · exact ⟨64,91,by omega,h64,heavyWindow18At64⟩
  by_cases h91 : b.val < 207
  · exact ⟨91,207,by omega,h91,heavyWindow18At91⟩
  by_cases h207 : b.val < 896
  · exact ⟨207,896,by omega,h207,heavyWindow18At207⟩
  exact ⟨896,1133,by omega,b.isLt,heavyWindow18At896⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow19At0 : checkPacketWindow 19 0 1133 0 26 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow19At26 : checkPacketWindow 19 0 1133 26 33 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow19At33 : checkPacketWindow 19 0 1133 33 40 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow19At40 : checkPacketWindow 19 0 1133 40 53 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow19At53 : checkPacketWindow 19 0 1133 53 61 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow19At61 : checkPacketWindow 19 0 1133 61 72 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow19At72 : checkPacketWindow 19 0 1133 72 86 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow19At86 : checkPacketWindow 19 0 1133 86 95 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow19At95 : checkPacketWindow 19 0 1133 95 103 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow19At103 : checkPacketWindow 19 0 1133 103 107 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow19At107 : checkPacketWindow 19 0 1133 107 117 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow19At117 : checkPacketWindow 19 0 1133 117 209 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow19At209 : checkPacketWindow 19 0 1133 209 755 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow19At755 : checkPacketWindow 19 0 1133 755 823 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow19At823 : checkPacketWindow 19 0 1133 823 1012 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow19At1012 : checkPacketWindow 19 0 1133 1012 1068 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow19At1068 : checkPacketWindow 19 0 1133 1068 1126 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow19At1126 : checkPacketWindow 19 0 1133 1126 1127 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow19At1127 : checkPacketWindow 19 0 1133 1127 1133 = true := by
  decide +kernel

theorem heavyRoot19 : checkPacketRoot 19 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 26
  · exact ⟨0,26,by omega,h0,heavyWindow19At0⟩
  by_cases h26 : b.val < 33
  · exact ⟨26,33,by omega,h26,heavyWindow19At26⟩
  by_cases h33 : b.val < 40
  · exact ⟨33,40,by omega,h33,heavyWindow19At33⟩
  by_cases h40 : b.val < 53
  · exact ⟨40,53,by omega,h40,heavyWindow19At40⟩
  by_cases h53 : b.val < 61
  · exact ⟨53,61,by omega,h53,heavyWindow19At53⟩
  by_cases h61 : b.val < 72
  · exact ⟨61,72,by omega,h61,heavyWindow19At61⟩
  by_cases h72 : b.val < 86
  · exact ⟨72,86,by omega,h72,heavyWindow19At72⟩
  by_cases h86 : b.val < 95
  · exact ⟨86,95,by omega,h86,heavyWindow19At86⟩
  by_cases h95 : b.val < 103
  · exact ⟨95,103,by omega,h95,heavyWindow19At95⟩
  by_cases h103 : b.val < 107
  · exact ⟨103,107,by omega,h103,heavyWindow19At103⟩
  by_cases h107 : b.val < 117
  · exact ⟨107,117,by omega,h107,heavyWindow19At107⟩
  by_cases h117 : b.val < 209
  · exact ⟨117,209,by omega,h117,heavyWindow19At117⟩
  by_cases h209 : b.val < 755
  · exact ⟨209,755,by omega,h209,heavyWindow19At209⟩
  by_cases h755 : b.val < 823
  · exact ⟨755,823,by omega,h755,heavyWindow19At755⟩
  by_cases h823 : b.val < 1012
  · exact ⟨823,1012,by omega,h823,heavyWindow19At823⟩
  by_cases h1012 : b.val < 1068
  · exact ⟨1012,1068,by omega,h1012,heavyWindow19At1012⟩
  by_cases h1068 : b.val < 1126
  · exact ⟨1068,1126,by omega,h1068,heavyWindow19At1068⟩
  by_cases h1126 : b.val < 1127
  · exact ⟨1126,1127,by omega,h1126,heavyWindow19At1126⟩
  exact ⟨1127,1133,by omega,b.isLt,heavyWindow19At1127⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow20At0 : checkPacketWindow 20 0 1133 0 30 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow20At30 : checkPacketWindow 20 0 1133 30 41 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow20At41 : checkPacketWindow 20 0 1133 41 59 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow20At59 : checkPacketWindow 20 0 1133 59 80 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow20At80 : checkPacketWindow 20 0 1133 80 103 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow20At103 : checkPacketWindow 20 0 1133 103 213 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow20At213 : checkPacketWindow 20 0 1133 213 781 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow20At781 : checkPacketWindow 20 0 1133 781 1013 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow20At1013 : checkPacketWindow 20 0 1133 1013 1133 = true := by
  decide +kernel

theorem heavyRoot20 : checkPacketRoot 20 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 30
  · exact ⟨0,30,by omega,h0,heavyWindow20At0⟩
  by_cases h30 : b.val < 41
  · exact ⟨30,41,by omega,h30,heavyWindow20At30⟩
  by_cases h41 : b.val < 59
  · exact ⟨41,59,by omega,h41,heavyWindow20At41⟩
  by_cases h59 : b.val < 80
  · exact ⟨59,80,by omega,h59,heavyWindow20At59⟩
  by_cases h80 : b.val < 103
  · exact ⟨80,103,by omega,h80,heavyWindow20At80⟩
  by_cases h103 : b.val < 213
  · exact ⟨103,213,by omega,h103,heavyWindow20At103⟩
  by_cases h213 : b.val < 781
  · exact ⟨213,781,by omega,h213,heavyWindow20At213⟩
  by_cases h781 : b.val < 1013
  · exact ⟨781,1013,by omega,h781,heavyWindow20At781⟩
  exact ⟨1013,1133,by omega,b.isLt,heavyWindow20At1013⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow21At0 : checkPacketWindow 21 0 1133 0 31 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow21At31 : checkPacketWindow 21 0 1133 31 42 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow21At42 : checkPacketWindow 21 0 1133 42 56 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow21At56 : checkPacketWindow 21 0 1133 56 81 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow21At81 : checkPacketWindow 21 0 1133 81 116 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow21At116 : checkPacketWindow 21 0 1133 116 639 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow21At639 : checkPacketWindow 21 0 1133 639 829 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow21At829 : checkPacketWindow 21 0 1133 829 1070 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow21At1070 : checkPacketWindow 21 0 1133 1070 1133 = true := by
  decide +kernel

theorem heavyRoot21 : checkPacketRoot 21 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 31
  · exact ⟨0,31,by omega,h0,heavyWindow21At0⟩
  by_cases h31 : b.val < 42
  · exact ⟨31,42,by omega,h31,heavyWindow21At31⟩
  by_cases h42 : b.val < 56
  · exact ⟨42,56,by omega,h42,heavyWindow21At42⟩
  by_cases h56 : b.val < 81
  · exact ⟨56,81,by omega,h56,heavyWindow21At56⟩
  by_cases h81 : b.val < 116
  · exact ⟨81,116,by omega,h81,heavyWindow21At81⟩
  by_cases h116 : b.val < 639
  · exact ⟨116,639,by omega,h116,heavyWindow21At116⟩
  by_cases h639 : b.val < 829
  · exact ⟨639,829,by omega,h639,heavyWindow21At639⟩
  by_cases h829 : b.val < 1070
  · exact ⟨829,1070,by omega,h829,heavyWindow21At829⟩
  exact ⟨1070,1133,by omega,b.isLt,heavyWindow21At1070⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow22At0 : checkPacketWindow 22 0 1133 0 40 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow22At40 : checkPacketWindow 22 0 1133 40 56 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow22At56 : checkPacketWindow 22 0 1133 56 75 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow22At75 : checkPacketWindow 22 0 1133 75 112 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow22At112 : checkPacketWindow 22 0 1133 112 643 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow22At643 : checkPacketWindow 22 0 1133 643 908 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow22At908 : checkPacketWindow 22 0 1133 908 1133 = true := by
  decide +kernel

theorem heavyRoot22 : checkPacketRoot 22 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 40
  · exact ⟨0,40,by omega,h0,heavyWindow22At0⟩
  by_cases h40 : b.val < 56
  · exact ⟨40,56,by omega,h40,heavyWindow22At40⟩
  by_cases h56 : b.val < 75
  · exact ⟨56,75,by omega,h56,heavyWindow22At56⟩
  by_cases h75 : b.val < 112
  · exact ⟨75,112,by omega,h75,heavyWindow22At75⟩
  by_cases h112 : b.val < 643
  · exact ⟨112,643,by omega,h112,heavyWindow22At112⟩
  by_cases h643 : b.val < 908
  · exact ⟨643,908,by omega,h643,heavyWindow22At643⟩
  exact ⟨908,1133,by omega,b.isLt,heavyWindow22At908⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow23At0 : checkPacketWindow 23 0 1133 0 38 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow23At38 : checkPacketWindow 23 0 1133 38 52 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow23At52 : checkPacketWindow 23 0 1133 52 66 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow23At66 : checkPacketWindow 23 0 1133 66 91 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow23At91 : checkPacketWindow 23 0 1133 91 229 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow23At229 : checkPacketWindow 23 0 1133 229 793 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow23At793 : checkPacketWindow 23 0 1133 793 934 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow23At934 : checkPacketWindow 23 0 1133 934 1133 = true := by
  decide +kernel

theorem heavyRoot23 : checkPacketRoot 23 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 38
  · exact ⟨0,38,by omega,h0,heavyWindow23At0⟩
  by_cases h38 : b.val < 52
  · exact ⟨38,52,by omega,h38,heavyWindow23At38⟩
  by_cases h52 : b.val < 66
  · exact ⟨52,66,by omega,h52,heavyWindow23At52⟩
  by_cases h66 : b.val < 91
  · exact ⟨66,91,by omega,h66,heavyWindow23At66⟩
  by_cases h91 : b.val < 229
  · exact ⟨91,229,by omega,h91,heavyWindow23At91⟩
  by_cases h229 : b.val < 793
  · exact ⟨229,793,by omega,h229,heavyWindow23At229⟩
  by_cases h793 : b.val < 934
  · exact ⟨793,934,by omega,h793,heavyWindow23At793⟩
  exact ⟨934,1133,by omega,b.isLt,heavyWindow23At934⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow24At0 : checkPacketWindow 24 0 1133 0 43 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow24At43 : checkPacketWindow 24 0 1133 43 59 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow24At59 : checkPacketWindow 24 0 1133 59 78 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow24At78 : checkPacketWindow 24 0 1133 78 119 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow24At119 : checkPacketWindow 24 0 1133 119 775 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow24At775 : checkPacketWindow 24 0 1133 775 1002 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow24At1002 : checkPacketWindow 24 0 1133 1002 1133 = true := by
  decide +kernel

theorem heavyRoot24 : checkPacketRoot 24 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 43
  · exact ⟨0,43,by omega,h0,heavyWindow24At0⟩
  by_cases h43 : b.val < 59
  · exact ⟨43,59,by omega,h43,heavyWindow24At43⟩
  by_cases h59 : b.val < 78
  · exact ⟨59,78,by omega,h59,heavyWindow24At59⟩
  by_cases h78 : b.val < 119
  · exact ⟨78,119,by omega,h78,heavyWindow24At78⟩
  by_cases h119 : b.val < 775
  · exact ⟨119,775,by omega,h119,heavyWindow24At119⟩
  by_cases h775 : b.val < 1002
  · exact ⟨775,1002,by omega,h775,heavyWindow24At775⟩
  exact ⟨1002,1133,by omega,b.isLt,heavyWindow24At1002⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow25At0 : checkPacketWindow 25 0 1133 0 36 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow25At36 : checkPacketWindow 25 0 1133 36 54 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow25At54 : checkPacketWindow 25 0 1133 54 72 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow25At72 : checkPacketWindow 25 0 1133 72 100 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow25At100 : checkPacketWindow 25 0 1133 100 659 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow25At659 : checkPacketWindow 25 0 1133 659 909 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow25At909 : checkPacketWindow 25 0 1133 909 1133 = true := by
  decide +kernel

theorem heavyRoot25 : checkPacketRoot 25 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 36
  · exact ⟨0,36,by omega,h0,heavyWindow25At0⟩
  by_cases h36 : b.val < 54
  · exact ⟨36,54,by omega,h36,heavyWindow25At36⟩
  by_cases h54 : b.val < 72
  · exact ⟨54,72,by omega,h54,heavyWindow25At54⟩
  by_cases h72 : b.val < 100
  · exact ⟨72,100,by omega,h72,heavyWindow25At72⟩
  by_cases h100 : b.val < 659
  · exact ⟨100,659,by omega,h100,heavyWindow25At100⟩
  by_cases h659 : b.val < 909
  · exact ⟨659,909,by omega,h659,heavyWindow25At659⟩
  exact ⟨909,1133,by omega,b.isLt,heavyWindow25At909⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow26At0 : checkPacketWindow 26 0 1133 0 37 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow26At37 : checkPacketWindow 26 0 1133 37 48 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow26At48 : checkPacketWindow 26 0 1133 48 66 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow26At66 : checkPacketWindow 26 0 1133 66 90 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow26At90 : checkPacketWindow 26 0 1133 90 121 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow26At121 : checkPacketWindow 26 0 1133 121 783 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow26At783 : checkPacketWindow 26 0 1133 783 943 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow26At943 : checkPacketWindow 26 0 1133 943 1133 = true := by
  decide +kernel

theorem heavyRoot26 : checkPacketRoot 26 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 37
  · exact ⟨0,37,by omega,h0,heavyWindow26At0⟩
  by_cases h37 : b.val < 48
  · exact ⟨37,48,by omega,h37,heavyWindow26At37⟩
  by_cases h48 : b.val < 66
  · exact ⟨48,66,by omega,h48,heavyWindow26At48⟩
  by_cases h66 : b.val < 90
  · exact ⟨66,90,by omega,h66,heavyWindow26At66⟩
  by_cases h90 : b.val < 121
  · exact ⟨90,121,by omega,h90,heavyWindow26At90⟩
  by_cases h121 : b.val < 783
  · exact ⟨121,783,by omega,h121,heavyWindow26At121⟩
  by_cases h783 : b.val < 943
  · exact ⟨783,943,by omega,h783,heavyWindow26At783⟩
  exact ⟨943,1133,by omega,b.isLt,heavyWindow26At943⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow27At0 : checkPacketWindow 27 0 1133 0 42 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow27At42 : checkPacketWindow 27 0 1133 42 60 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow27At60 : checkPacketWindow 27 0 1133 60 76 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow27At76 : checkPacketWindow 27 0 1133 76 116 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow27At116 : checkPacketWindow 27 0 1133 116 667 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow27At667 : checkPacketWindow 27 0 1133 667 927 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow27At927 : checkPacketWindow 27 0 1133 927 1133 = true := by
  decide +kernel

theorem heavyRoot27 : checkPacketRoot 27 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 42
  · exact ⟨0,42,by omega,h0,heavyWindow27At0⟩
  by_cases h42 : b.val < 60
  · exact ⟨42,60,by omega,h42,heavyWindow27At42⟩
  by_cases h60 : b.val < 76
  · exact ⟨60,76,by omega,h60,heavyWindow27At60⟩
  by_cases h76 : b.val < 116
  · exact ⟨76,116,by omega,h76,heavyWindow27At76⟩
  by_cases h116 : b.val < 667
  · exact ⟨116,667,by omega,h116,heavyWindow27At116⟩
  by_cases h667 : b.val < 927
  · exact ⟨667,927,by omega,h667,heavyWindow27At667⟩
  exact ⟨927,1133,by omega,b.isLt,heavyWindow27At927⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow28At0 : checkPacketWindow 28 0 1133 0 43 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow28At43 : checkPacketWindow 28 0 1133 43 61 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow28At61 : checkPacketWindow 28 0 1133 61 77 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow28At77 : checkPacketWindow 28 0 1133 77 112 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow28At112 : checkPacketWindow 28 0 1133 112 671 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow28At671 : checkPacketWindow 28 0 1133 671 949 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow28At949 : checkPacketWindow 28 0 1133 949 1133 = true := by
  decide +kernel

theorem heavyRoot28 : checkPacketRoot 28 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 43
  · exact ⟨0,43,by omega,h0,heavyWindow28At0⟩
  by_cases h43 : b.val < 61
  · exact ⟨43,61,by omega,h43,heavyWindow28At43⟩
  by_cases h61 : b.val < 77
  · exact ⟨61,77,by omega,h61,heavyWindow28At61⟩
  by_cases h77 : b.val < 112
  · exact ⟨77,112,by omega,h77,heavyWindow28At77⟩
  by_cases h112 : b.val < 671
  · exact ⟨112,671,by omega,h112,heavyWindow28At112⟩
  by_cases h671 : b.val < 949
  · exact ⟨671,949,by omega,h671,heavyWindow28At671⟩
  exact ⟨949,1133,by omega,b.isLt,heavyWindow28At949⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow29At0 : checkPacketWindow 29 0 1133 0 41 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow29At41 : checkPacketWindow 29 0 1133 41 58 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow29At58 : checkPacketWindow 29 0 1133 58 73 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow29At73 : checkPacketWindow 29 0 1133 73 105 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow29At105 : checkPacketWindow 29 0 1133 105 679 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow29At679 : checkPacketWindow 29 0 1133 679 936 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow29At936 : checkPacketWindow 29 0 1133 936 1133 = true := by
  decide +kernel

theorem heavyRoot29 : checkPacketRoot 29 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 41
  · exact ⟨0,41,by omega,h0,heavyWindow29At0⟩
  by_cases h41 : b.val < 58
  · exact ⟨41,58,by omega,h41,heavyWindow29At41⟩
  by_cases h58 : b.val < 73
  · exact ⟨58,73,by omega,h58,heavyWindow29At58⟩
  by_cases h73 : b.val < 105
  · exact ⟨73,105,by omega,h73,heavyWindow29At73⟩
  by_cases h105 : b.val < 679
  · exact ⟨105,679,by omega,h105,heavyWindow29At105⟩
  by_cases h679 : b.val < 936
  · exact ⟨679,936,by omega,h679,heavyWindow29At679⟩
  exact ⟨936,1133,by omega,b.isLt,heavyWindow29At936⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow30At0 : checkPacketWindow 30 0 1133 0 38 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow30At38 : checkPacketWindow 30 0 1133 38 50 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow30At50 : checkPacketWindow 30 0 1133 50 53 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow30At53 : checkPacketWindow 30 0 1133 53 66 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow30At66 : checkPacketWindow 30 0 1133 66 73 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow30At73 : checkPacketWindow 30 0 1133 73 87 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow30At87 : checkPacketWindow 30 0 1133 87 101 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow30At101 : checkPacketWindow 30 0 1133 101 126 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow30At126 : checkPacketWindow 30 0 1133 126 797 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow30At797 : checkPacketWindow 30 0 1133 797 943 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow30At943 : checkPacketWindow 30 0 1133 943 1049 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow30At1049 : checkPacketWindow 30 0 1133 1049 1133 = true := by
  decide +kernel

theorem heavyRoot30 : checkPacketRoot 30 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 38
  · exact ⟨0,38,by omega,h0,heavyWindow30At0⟩
  by_cases h38 : b.val < 50
  · exact ⟨38,50,by omega,h38,heavyWindow30At38⟩
  by_cases h50 : b.val < 53
  · exact ⟨50,53,by omega,h50,heavyWindow30At50⟩
  by_cases h53 : b.val < 66
  · exact ⟨53,66,by omega,h53,heavyWindow30At53⟩
  by_cases h66 : b.val < 73
  · exact ⟨66,73,by omega,h66,heavyWindow30At66⟩
  by_cases h73 : b.val < 87
  · exact ⟨73,87,by omega,h73,heavyWindow30At73⟩
  by_cases h87 : b.val < 101
  · exact ⟨87,101,by omega,h87,heavyWindow30At87⟩
  by_cases h101 : b.val < 126
  · exact ⟨101,126,by omega,h101,heavyWindow30At101⟩
  by_cases h126 : b.val < 797
  · exact ⟨126,797,by omega,h126,heavyWindow30At126⟩
  by_cases h797 : b.val < 943
  · exact ⟨797,943,by omega,h797,heavyWindow30At797⟩
  by_cases h943 : b.val < 1049
  · exact ⟨943,1049,by omega,h943,heavyWindow30At943⟩
  exact ⟨1049,1133,by omega,b.isLt,heavyWindow30At1049⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow31At0 : checkPacketWindow 31 0 1133 0 47 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow31At47 : checkPacketWindow 31 0 1133 47 65 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow31At65 : checkPacketWindow 31 0 1133 65 86 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow31At86 : checkPacketWindow 31 0 1133 86 130 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow31At130 : checkPacketWindow 31 0 1133 130 820 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow31At820 : checkPacketWindow 31 0 1133 820 1052 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow31At1052 : checkPacketWindow 31 0 1133 1052 1133 = true := by
  decide +kernel

theorem heavyRoot31 : checkPacketRoot 31 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 47
  · exact ⟨0,47,by omega,h0,heavyWindow31At0⟩
  by_cases h47 : b.val < 65
  · exact ⟨47,65,by omega,h47,heavyWindow31At47⟩
  by_cases h65 : b.val < 86
  · exact ⟨65,86,by omega,h65,heavyWindow31At65⟩
  by_cases h86 : b.val < 130
  · exact ⟨86,130,by omega,h86,heavyWindow31At86⟩
  by_cases h130 : b.val < 820
  · exact ⟨130,820,by omega,h130,heavyWindow31At130⟩
  by_cases h820 : b.val < 1052
  · exact ⟨820,1052,by omega,h820,heavyWindow31At820⟩
  exact ⟨1052,1133,by omega,b.isLt,heavyWindow31At1052⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow32At0 : checkPacketWindow 32 0 1133 0 48 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow32At48 : checkPacketWindow 32 0 1133 48 66 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow32At66 : checkPacketWindow 32 0 1133 66 87 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow32At87 : checkPacketWindow 32 0 1133 87 124 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow32At124 : checkPacketWindow 32 0 1133 124 815 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow32At815 : checkPacketWindow 32 0 1133 815 1055 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow32At1055 : checkPacketWindow 32 0 1133 1055 1133 = true := by
  decide +kernel

theorem heavyRoot32 : checkPacketRoot 32 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 48
  · exact ⟨0,48,by omega,h0,heavyWindow32At0⟩
  by_cases h48 : b.val < 66
  · exact ⟨48,66,by omega,h48,heavyWindow32At48⟩
  by_cases h66 : b.val < 87
  · exact ⟨66,87,by omega,h66,heavyWindow32At66⟩
  by_cases h87 : b.val < 124
  · exact ⟨87,124,by omega,h87,heavyWindow32At87⟩
  by_cases h124 : b.val < 815
  · exact ⟨124,815,by omega,h124,heavyWindow32At124⟩
  by_cases h815 : b.val < 1055
  · exact ⟨815,1055,by omega,h815,heavyWindow32At815⟩
  exact ⟨1055,1133,by omega,b.isLt,heavyWindow32At1055⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow33At0 : checkPacketWindow 33 0 1133 0 49 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow33At49 : checkPacketWindow 33 0 1133 49 67 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow33At67 : checkPacketWindow 33 0 1133 67 95 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow33At95 : checkPacketWindow 33 0 1133 95 275 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow33At275 : checkPacketWindow 33 0 1133 275 851 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow33At851 : checkPacketWindow 33 0 1133 851 1091 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow33At1091 : checkPacketWindow 33 0 1133 1091 1133 = true := by
  decide +kernel

theorem heavyRoot33 : checkPacketRoot 33 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 49
  · exact ⟨0,49,by omega,h0,heavyWindow33At0⟩
  by_cases h49 : b.val < 67
  · exact ⟨49,67,by omega,h49,heavyWindow33At49⟩
  by_cases h67 : b.val < 95
  · exact ⟨67,95,by omega,h67,heavyWindow33At67⟩
  by_cases h95 : b.val < 275
  · exact ⟨95,275,by omega,h95,heavyWindow33At95⟩
  by_cases h275 : b.val < 851
  · exact ⟨275,851,by omega,h275,heavyWindow33At275⟩
  by_cases h851 : b.val < 1091
  · exact ⟨851,1091,by omega,h851,heavyWindow33At851⟩
  exact ⟨1091,1133,by omega,b.isLt,heavyWindow33At1091⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow34At0 : checkPacketWindow 34 0 1133 0 50 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow34At50 : checkPacketWindow 34 0 1133 50 68 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow34At68 : checkPacketWindow 34 0 1133 68 89 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow34At89 : checkPacketWindow 34 0 1133 89 137 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow34At137 : checkPacketWindow 34 0 1133 137 830 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow34At830 : checkPacketWindow 34 0 1133 830 1094 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow34At1094 : checkPacketWindow 34 0 1133 1094 1133 = true := by
  decide +kernel

theorem heavyRoot34 : checkPacketRoot 34 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 50
  · exact ⟨0,50,by omega,h0,heavyWindow34At0⟩
  by_cases h50 : b.val < 68
  · exact ⟨50,68,by omega,h50,heavyWindow34At50⟩
  by_cases h68 : b.val < 89
  · exact ⟨68,89,by omega,h68,heavyWindow34At68⟩
  by_cases h89 : b.val < 137
  · exact ⟨89,137,by omega,h89,heavyWindow34At89⟩
  by_cases h137 : b.val < 830
  · exact ⟨137,830,by omega,h137,heavyWindow34At137⟩
  by_cases h830 : b.val < 1094
  · exact ⟨830,1094,by omega,h830,heavyWindow34At830⟩
  exact ⟨1094,1133,by omega,b.isLt,heavyWindow34At1094⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow35At0 : checkPacketWindow 35 0 1133 0 51 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow35At51 : checkPacketWindow 35 0 1133 51 65 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow35At65 : checkPacketWindow 35 0 1133 65 83 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow35At83 : checkPacketWindow 35 0 1133 83 127 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow35At127 : checkPacketWindow 35 0 1133 127 823 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow35At823 : checkPacketWindow 35 0 1133 823 1064 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow35At1064 : checkPacketWindow 35 0 1133 1064 1133 = true := by
  decide +kernel

theorem heavyRoot35 : checkPacketRoot 35 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 51
  · exact ⟨0,51,by omega,h0,heavyWindow35At0⟩
  by_cases h51 : b.val < 65
  · exact ⟨51,65,by omega,h51,heavyWindow35At51⟩
  by_cases h65 : b.val < 83
  · exact ⟨65,83,by omega,h65,heavyWindow35At65⟩
  by_cases h83 : b.val < 127
  · exact ⟨83,127,by omega,h83,heavyWindow35At83⟩
  by_cases h127 : b.val < 823
  · exact ⟨127,823,by omega,h127,heavyWindow35At127⟩
  by_cases h823 : b.val < 1064
  · exact ⟨823,1064,by omega,h823,heavyWindow35At823⟩
  exact ⟨1064,1133,by omega,b.isLt,heavyWindow35At1064⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow36At0 : checkPacketWindow 36 0 1133 0 56 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow36At56 : checkPacketWindow 36 0 1133 56 73 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow36At73 : checkPacketWindow 36 0 1133 73 101 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow36At101 : checkPacketWindow 36 0 1133 101 313 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow36At313 : checkPacketWindow 36 0 1133 313 998 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow36At998 : checkPacketWindow 36 0 1133 998 1133 = true := by
  decide +kernel

theorem heavyRoot36 : checkPacketRoot 36 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 56
  · exact ⟨0,56,by omega,h0,heavyWindow36At0⟩
  by_cases h56 : b.val < 73
  · exact ⟨56,73,by omega,h56,heavyWindow36At56⟩
  by_cases h73 : b.val < 101
  · exact ⟨73,101,by omega,h73,heavyWindow36At73⟩
  by_cases h101 : b.val < 313
  · exact ⟨101,313,by omega,h101,heavyWindow36At101⟩
  by_cases h313 : b.val < 998
  · exact ⟨313,998,by omega,h313,heavyWindow36At313⟩
  exact ⟨998,1133,by omega,b.isLt,heavyWindow36At998⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow37At0 : checkPacketWindow 37 0 1133 0 53 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow37At53 : checkPacketWindow 37 0 1133 53 71 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow37At71 : checkPacketWindow 37 0 1133 71 99 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow37At99 : checkPacketWindow 37 0 1133 99 316 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow37At316 : checkPacketWindow 37 0 1133 316 883 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow37At883 : checkPacketWindow 37 0 1133 883 1133 = true := by
  decide +kernel

theorem heavyRoot37 : checkPacketRoot 37 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 53
  · exact ⟨0,53,by omega,h0,heavyWindow37At0⟩
  by_cases h53 : b.val < 71
  · exact ⟨53,71,by omega,h53,heavyWindow37At53⟩
  by_cases h71 : b.val < 99
  · exact ⟨71,99,by omega,h71,heavyWindow37At71⟩
  by_cases h99 : b.val < 316
  · exact ⟨99,316,by omega,h99,heavyWindow37At99⟩
  by_cases h316 : b.val < 883
  · exact ⟨316,883,by omega,h316,heavyWindow37At316⟩
  exact ⟨883,1133,by omega,b.isLt,heavyWindow37At883⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow38At0 : checkPacketWindow 38 0 1133 0 54 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow38At54 : checkPacketWindow 38 0 1133 54 68 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow38At68 : checkPacketWindow 38 0 1133 68 93 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow38At93 : checkPacketWindow 38 0 1133 93 155 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow38At155 : checkPacketWindow 38 0 1133 155 841 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow38At841 : checkPacketWindow 38 0 1133 841 1133 = true := by
  decide +kernel

theorem heavyRoot38 : checkPacketRoot 38 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 54
  · exact ⟨0,54,by omega,h0,heavyWindow38At0⟩
  by_cases h54 : b.val < 68
  · exact ⟨54,68,by omega,h54,heavyWindow38At54⟩
  by_cases h68 : b.val < 93
  · exact ⟨68,93,by omega,h68,heavyWindow38At68⟩
  by_cases h93 : b.val < 155
  · exact ⟨93,155,by omega,h93,heavyWindow38At93⟩
  by_cases h155 : b.val < 841
  · exact ⟨155,841,by omega,h155,heavyWindow38At155⟩
  exact ⟨841,1133,by omega,b.isLt,heavyWindow38At841⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow39At0 : checkPacketWindow 39 0 1133 0 59 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow39At59 : checkPacketWindow 39 0 1133 59 76 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow39At76 : checkPacketWindow 39 0 1133 76 103 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow39At103 : checkPacketWindow 39 0 1133 103 159 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow39At159 : checkPacketWindow 39 0 1133 159 870 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow39At870 : checkPacketWindow 39 0 1133 870 1133 = true := by
  decide +kernel

end JR13
