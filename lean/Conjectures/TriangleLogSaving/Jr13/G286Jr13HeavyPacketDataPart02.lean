import Conjectures.TriangleLogSaving.Jr13.G286Jr13HeavyPacketDataPart01

namespace JR13
open Finset

theorem heavyRoot39 : checkPacketRoot 39 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 59
  · exact ⟨0,59,by omega,h0,heavyWindow39At0⟩
  by_cases h59 : b.val < 76
  · exact ⟨59,76,by omega,h59,heavyWindow39At59⟩
  by_cases h76 : b.val < 103
  · exact ⟨76,103,by omega,h76,heavyWindow39At76⟩
  by_cases h103 : b.val < 159
  · exact ⟨103,159,by omega,h103,heavyWindow39At103⟩
  by_cases h159 : b.val < 870
  · exact ⟨159,870,by omega,h159,heavyWindow39At159⟩
  exact ⟨870,1133,by omega,b.isLt,heavyWindow39At870⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow40At0 : checkPacketWindow 40 0 1133 0 56 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow40At56 : checkPacketWindow 40 0 1133 56 74 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow40At74 : checkPacketWindow 40 0 1133 74 95 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow40At95 : checkPacketWindow 40 0 1133 95 303 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow40At303 : checkPacketWindow 40 0 1133 303 991 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow40At991 : checkPacketWindow 40 0 1133 991 1133 = true := by
  decide +kernel

theorem heavyRoot40 : checkPacketRoot 40 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 56
  · exact ⟨0,56,by omega,h0,heavyWindow40At0⟩
  by_cases h56 : b.val < 74
  · exact ⟨56,74,by omega,h56,heavyWindow40At56⟩
  by_cases h74 : b.val < 95
  · exact ⟨74,95,by omega,h74,heavyWindow40At74⟩
  by_cases h95 : b.val < 303
  · exact ⟨95,303,by omega,h95,heavyWindow40At95⟩
  by_cases h303 : b.val < 991
  · exact ⟨303,991,by omega,h303,heavyWindow40At303⟩
  exact ⟨991,1133,by omega,b.isLt,heavyWindow40At991⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow41At0 : checkPacketWindow 41 0 1133 0 61 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow41At61 : checkPacketWindow 41 0 1133 61 82 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow41At82 : checkPacketWindow 41 0 1133 82 116 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow41At116 : checkPacketWindow 41 0 1133 116 841 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow41At841 : checkPacketWindow 41 0 1133 841 1117 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow41At1117 : checkPacketWindow 41 0 1133 1117 1133 = true := by
  decide +kernel

theorem heavyRoot41 : checkPacketRoot 41 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 61
  · exact ⟨0,61,by omega,h0,heavyWindow41At0⟩
  by_cases h61 : b.val < 82
  · exact ⟨61,82,by omega,h61,heavyWindow41At61⟩
  by_cases h82 : b.val < 116
  · exact ⟨82,116,by omega,h82,heavyWindow41At82⟩
  by_cases h116 : b.val < 841
  · exact ⟨116,841,by omega,h116,heavyWindow41At116⟩
  by_cases h841 : b.val < 1117
  · exact ⟨841,1117,by omega,h841,heavyWindow41At841⟩
  exact ⟨1117,1133,by omega,b.isLt,heavyWindow41At1117⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow42At0 : checkPacketWindow 42 0 1133 0 62 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow42At62 : checkPacketWindow 42 0 1133 62 83 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow42At83 : checkPacketWindow 42 0 1133 83 134 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow42At134 : checkPacketWindow 42 0 1133 134 855 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow42At855 : checkPacketWindow 42 0 1133 855 1133 = true := by
  decide +kernel

theorem heavyRoot42 : checkPacketRoot 42 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 62
  · exact ⟨0,62,by omega,h0,heavyWindow42At0⟩
  by_cases h62 : b.val < 83
  · exact ⟨62,83,by omega,h62,heavyWindow42At62⟩
  by_cases h83 : b.val < 134
  · exact ⟨83,134,by omega,h83,heavyWindow42At83⟩
  by_cases h134 : b.val < 855
  · exact ⟨134,855,by omega,h134,heavyWindow42At134⟩
  exact ⟨855,1133,by omega,b.isLt,heavyWindow42At855⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow43At0 : checkPacketWindow 43 0 1133 0 65 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow43At65 : checkPacketWindow 43 0 1133 65 84 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow43At84 : checkPacketWindow 43 0 1133 84 175 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow43At175 : checkPacketWindow 43 0 1133 175 880 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow43At880 : checkPacketWindow 43 0 1133 880 1133 = true := by
  decide +kernel

theorem heavyRoot43 : checkPacketRoot 43 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 65
  · exact ⟨0,65,by omega,h0,heavyWindow43At0⟩
  by_cases h65 : b.val < 84
  · exact ⟨65,84,by omega,h65,heavyWindow43At65⟩
  by_cases h84 : b.val < 175
  · exact ⟨84,175,by omega,h84,heavyWindow43At84⟩
  by_cases h175 : b.val < 880
  · exact ⟨175,880,by omega,h175,heavyWindow43At175⟩
  exact ⟨880,1133,by omega,b.isLt,heavyWindow43At880⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow44At0 : checkPacketWindow 44 0 1133 0 66 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow44At66 : checkPacketWindow 44 0 1133 66 88 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow44At88 : checkPacketWindow 44 0 1133 88 317 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow44At317 : checkPacketWindow 44 0 1133 317 979 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow44At979 : checkPacketWindow 44 0 1133 979 1133 = true := by
  decide +kernel

theorem heavyRoot44 : checkPacketRoot 44 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 66
  · exact ⟨0,66,by omega,h0,heavyWindow44At0⟩
  by_cases h66 : b.val < 88
  · exact ⟨66,88,by omega,h66,heavyWindow44At66⟩
  by_cases h88 : b.val < 317
  · exact ⟨88,317,by omega,h88,heavyWindow44At88⟩
  by_cases h317 : b.val < 979
  · exact ⟨317,979,by omega,h317,heavyWindow44At317⟩
  exact ⟨979,1133,by omega,b.isLt,heavyWindow44At979⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow45At0 : checkPacketWindow 45 0 1133 0 65 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow45At65 : checkPacketWindow 45 0 1133 65 86 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow45At86 : checkPacketWindow 45 0 1133 86 183 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow45At183 : checkPacketWindow 45 0 1133 183 888 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow45At888 : checkPacketWindow 45 0 1133 888 1133 = true := by
  decide +kernel

theorem heavyRoot45 : checkPacketRoot 45 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 65
  · exact ⟨0,65,by omega,h0,heavyWindow45At0⟩
  by_cases h65 : b.val < 86
  · exact ⟨65,86,by omega,h65,heavyWindow45At65⟩
  by_cases h86 : b.val < 183
  · exact ⟨86,183,by omega,h86,heavyWindow45At86⟩
  by_cases h183 : b.val < 888
  · exact ⟨183,888,by omega,h183,heavyWindow45At183⟩
  exact ⟨888,1133,by omega,b.isLt,heavyWindow45At888⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow46At0 : checkPacketWindow 46 0 1133 0 66 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow46At66 : checkPacketWindow 46 0 1133 66 89 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow46At89 : checkPacketWindow 46 0 1133 89 327 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow46At327 : checkPacketWindow 46 0 1133 327 987 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow46At987 : checkPacketWindow 46 0 1133 987 1133 = true := by
  decide +kernel

theorem heavyRoot46 : checkPacketRoot 46 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 66
  · exact ⟨0,66,by omega,h0,heavyWindow46At0⟩
  by_cases h66 : b.val < 89
  · exact ⟨66,89,by omega,h66,heavyWindow46At66⟩
  by_cases h89 : b.val < 327
  · exact ⟨89,327,by omega,h89,heavyWindow46At89⟩
  by_cases h327 : b.val < 987
  · exact ⟨327,987,by omega,h327,heavyWindow46At327⟩
  exact ⟨987,1133,by omega,b.isLt,heavyWindow46At987⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow47At0 : checkPacketWindow 47 0 1133 0 67 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow47At67 : checkPacketWindow 47 0 1133 67 90 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow47At90 : checkPacketWindow 47 0 1133 90 329 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow47At329 : checkPacketWindow 47 0 1133 329 991 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow47At991 : checkPacketWindow 47 0 1133 991 1133 = true := by
  decide +kernel

theorem heavyRoot47 : checkPacketRoot 47 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 67
  · exact ⟨0,67,by omega,h0,heavyWindow47At0⟩
  by_cases h67 : b.val < 90
  · exact ⟨67,90,by omega,h67,heavyWindow47At67⟩
  by_cases h90 : b.val < 329
  · exact ⟨90,329,by omega,h90,heavyWindow47At90⟩
  by_cases h329 : b.val < 991
  · exact ⟨329,991,by omega,h329,heavyWindow47At329⟩
  exact ⟨991,1133,by omega,b.isLt,heavyWindow47At991⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow48At0 : checkPacketWindow 48 0 1133 0 70 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow48At70 : checkPacketWindow 48 0 1133 70 92 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow48At92 : checkPacketWindow 48 0 1133 92 360 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow48At360 : checkPacketWindow 48 0 1133 360 1015 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow48At1015 : checkPacketWindow 48 0 1133 1015 1133 = true := by
  decide +kernel

theorem heavyRoot48 : checkPacketRoot 48 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 70
  · exact ⟨0,70,by omega,h0,heavyWindow48At0⟩
  by_cases h70 : b.val < 92
  · exact ⟨70,92,by omega,h70,heavyWindow48At70⟩
  by_cases h92 : b.val < 360
  · exact ⟨92,360,by omega,h92,heavyWindow48At92⟩
  by_cases h360 : b.val < 1015
  · exact ⟨360,1015,by omega,h360,heavyWindow48At360⟩
  exact ⟨1015,1133,by omega,b.isLt,heavyWindow48At1015⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow49At0 : checkPacketWindow 49 0 1133 0 69 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow49At69 : checkPacketWindow 49 0 1133 69 92 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow49At92 : checkPacketWindow 49 0 1133 92 364 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow49At364 : checkPacketWindow 49 0 1133 364 921 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow49At921 : checkPacketWindow 49 0 1133 921 1133 = true := by
  decide +kernel

theorem heavyRoot49 : checkPacketRoot 49 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 69
  · exact ⟨0,69,by omega,h0,heavyWindow49At0⟩
  by_cases h69 : b.val < 92
  · exact ⟨69,92,by omega,h69,heavyWindow49At69⟩
  by_cases h92 : b.val < 364
  · exact ⟨92,364,by omega,h92,heavyWindow49At92⟩
  by_cases h364 : b.val < 921
  · exact ⟨364,921,by omega,h364,heavyWindow49At364⟩
  exact ⟨921,1133,by omega,b.isLt,heavyWindow49At921⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow50At0 : checkPacketWindow 50 0 1133 0 72 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow50At72 : checkPacketWindow 50 0 1133 72 91 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow50At91 : checkPacketWindow 50 0 1133 91 343 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow50At343 : checkPacketWindow 50 0 1133 343 1133 = true := by
  decide +kernel

theorem heavyRoot50 : checkPacketRoot 50 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 72
  · exact ⟨0,72,by omega,h0,heavyWindow50At0⟩
  by_cases h72 : b.val < 91
  · exact ⟨72,91,by omega,h72,heavyWindow50At72⟩
  by_cases h91 : b.val < 343
  · exact ⟨91,343,by omega,h91,heavyWindow50At91⟩
  exact ⟨343,1133,by omega,b.isLt,heavyWindow50At343⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow51At0 : checkPacketWindow 51 0 1133 0 73 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow51At73 : checkPacketWindow 51 0 1133 73 99 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow51At99 : checkPacketWindow 51 0 1133 99 372 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow51At372 : checkPacketWindow 51 0 1133 372 1002 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow51At1002 : checkPacketWindow 51 0 1133 1002 1133 = true := by
  decide +kernel

theorem heavyRoot51 : checkPacketRoot 51 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 73
  · exact ⟨0,73,by omega,h0,heavyWindow51At0⟩
  by_cases h73 : b.val < 99
  · exact ⟨73,99,by omega,h73,heavyWindow51At73⟩
  by_cases h99 : b.val < 372
  · exact ⟨99,372,by omega,h99,heavyWindow51At99⟩
  by_cases h372 : b.val < 1002
  · exact ⟨372,1002,by omega,h372,heavyWindow51At372⟩
  exact ⟨1002,1133,by omega,b.isLt,heavyWindow51At1002⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow52At0 : checkPacketWindow 52 0 1133 0 74 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow52At74 : checkPacketWindow 52 0 1133 74 95 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow52At95 : checkPacketWindow 52 0 1133 95 351 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow52At351 : checkPacketWindow 52 0 1133 351 1133 = true := by
  decide +kernel

theorem heavyRoot52 : checkPacketRoot 52 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 74
  · exact ⟨0,74,by omega,h0,heavyWindow52At0⟩
  by_cases h74 : b.val < 95
  · exact ⟨74,95,by omega,h74,heavyWindow52At74⟩
  by_cases h95 : b.val < 351
  · exact ⟨95,351,by omega,h95,heavyWindow52At95⟩
  exact ⟨351,1133,by omega,b.isLt,heavyWindow52At351⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow53At0 : checkPacketWindow 53 0 1133 0 76 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow53At76 : checkPacketWindow 53 0 1133 76 103 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow53At103 : checkPacketWindow 53 0 1133 103 381 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow53At381 : checkPacketWindow 53 0 1133 381 1133 = true := by
  decide +kernel

theorem heavyRoot53 : checkPacketRoot 53 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 76
  · exact ⟨0,76,by omega,h0,heavyWindow53At0⟩
  by_cases h76 : b.val < 103
  · exact ⟨76,103,by omega,h76,heavyWindow53At76⟩
  by_cases h103 : b.val < 381
  · exact ⟨103,381,by omega,h103,heavyWindow53At103⟩
  exact ⟨381,1133,by omega,b.isLt,heavyWindow53At381⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow54At0 : checkPacketWindow 54 0 1133 0 76 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow54At76 : checkPacketWindow 54 0 1133 76 102 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow54At102 : checkPacketWindow 54 0 1133 102 384 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow54At384 : checkPacketWindow 54 0 1133 384 1133 = true := by
  decide +kernel

theorem heavyRoot54 : checkPacketRoot 54 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 76
  · exact ⟨0,76,by omega,h0,heavyWindow54At0⟩
  by_cases h76 : b.val < 102
  · exact ⟨76,102,by omega,h76,heavyWindow54At76⟩
  by_cases h102 : b.val < 384
  · exact ⟨102,384,by omega,h102,heavyWindow54At102⟩
  exact ⟨384,1133,by omega,b.isLt,heavyWindow54At384⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow55At0 : checkPacketWindow 55 0 1133 0 77 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow55At77 : checkPacketWindow 55 0 1133 77 103 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow55At103 : checkPacketWindow 55 0 1133 103 388 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow55At388 : checkPacketWindow 55 0 1133 388 1133 = true := by
  decide +kernel

theorem heavyRoot55 : checkPacketRoot 55 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 77
  · exact ⟨0,77,by omega,h0,heavyWindow55At0⟩
  by_cases h77 : b.val < 103
  · exact ⟨77,103,by omega,h77,heavyWindow55At77⟩
  by_cases h103 : b.val < 388
  · exact ⟨103,388,by omega,h103,heavyWindow55At103⟩
  exact ⟨388,1133,by omega,b.isLt,heavyWindow55At388⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow56At0 : checkPacketWindow 56 0 1133 0 78 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow56At78 : checkPacketWindow 56 0 1133 78 104 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow56At104 : checkPacketWindow 56 0 1133 104 874 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow56At874 : checkPacketWindow 56 0 1133 874 1133 = true := by
  decide +kernel

theorem heavyRoot56 : checkPacketRoot 56 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 78
  · exact ⟨0,78,by omega,h0,heavyWindow56At0⟩
  by_cases h78 : b.val < 104
  · exact ⟨78,104,by omega,h78,heavyWindow56At78⟩
  by_cases h104 : b.val < 874
  · exact ⟨104,874,by omega,h104,heavyWindow56At104⟩
  exact ⟨874,1133,by omega,b.isLt,heavyWindow56At874⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow57At0 : checkPacketWindow 57 0 1133 0 79 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow57At79 : checkPacketWindow 57 0 1133 79 105 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow57At105 : checkPacketWindow 57 0 1133 105 877 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow57At877 : checkPacketWindow 57 0 1133 877 1133 = true := by
  decide +kernel

theorem heavyRoot57 : checkPacketRoot 57 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 79
  · exact ⟨0,79,by omega,h0,heavyWindow57At0⟩
  by_cases h79 : b.val < 105
  · exact ⟨79,105,by omega,h79,heavyWindow57At79⟩
  by_cases h105 : b.val < 877
  · exact ⟨105,877,by omega,h105,heavyWindow57At105⟩
  exact ⟨877,1133,by omega,b.isLt,heavyWindow57At877⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow58At0 : checkPacketWindow 58 0 1133 0 81 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow58At81 : checkPacketWindow 58 0 1133 81 123 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow58At123 : checkPacketWindow 58 0 1133 123 901 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow58At901 : checkPacketWindow 58 0 1133 901 1133 = true := by
  decide +kernel

theorem heavyRoot58 : checkPacketRoot 58 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 81
  · exact ⟨0,81,by omega,h0,heavyWindow58At0⟩
  by_cases h81 : b.val < 123
  · exact ⟨81,123,by omega,h81,heavyWindow58At81⟩
  by_cases h123 : b.val < 901
  · exact ⟨123,901,by omega,h123,heavyWindow58At123⟩
  exact ⟨901,1133,by omega,b.isLt,heavyWindow58At901⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow59At0 : checkPacketWindow 59 0 1133 0 81 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow59At81 : checkPacketWindow 59 0 1133 81 107 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow59At107 : checkPacketWindow 59 0 1133 107 883 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow59At883 : checkPacketWindow 59 0 1133 883 1133 = true := by
  decide +kernel

theorem heavyRoot59 : checkPacketRoot 59 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 81
  · exact ⟨0,81,by omega,h0,heavyWindow59At0⟩
  by_cases h81 : b.val < 107
  · exact ⟨81,107,by omega,h81,heavyWindow59At81⟩
  by_cases h107 : b.val < 883
  · exact ⟨107,883,by omega,h107,heavyWindow59At107⟩
  exact ⟨883,1133,by omega,b.isLt,heavyWindow59At883⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow60At0 : checkPacketWindow 60 0 1133 0 80 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow60At80 : checkPacketWindow 60 0 1133 80 103 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow60At103 : checkPacketWindow 60 0 1133 103 408 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow60At408 : checkPacketWindow 60 0 1133 408 1133 = true := by
  decide +kernel

theorem heavyRoot60 : checkPacketRoot 60 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 80
  · exact ⟨0,80,by omega,h0,heavyWindow60At0⟩
  by_cases h80 : b.val < 103
  · exact ⟨80,103,by omega,h80,heavyWindow60At80⟩
  by_cases h103 : b.val < 408
  · exact ⟨103,408,by omega,h103,heavyWindow60At103⟩
  exact ⟨408,1133,by omega,b.isLt,heavyWindow60At408⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow61At0 : checkPacketWindow 61 0 1133 0 84 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow61At84 : checkPacketWindow 61 0 1133 84 130 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow61At130 : checkPacketWindow 61 0 1133 130 912 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow61At912 : checkPacketWindow 61 0 1133 912 1133 = true := by
  decide +kernel

theorem heavyRoot61 : checkPacketRoot 61 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 84
  · exact ⟨0,84,by omega,h0,heavyWindow61At0⟩
  by_cases h84 : b.val < 130
  · exact ⟨84,130,by omega,h84,heavyWindow61At84⟩
  by_cases h130 : b.val < 912
  · exact ⟨130,912,by omega,h130,heavyWindow61At130⟩
  exact ⟨912,1133,by omega,b.isLt,heavyWindow61At912⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow62At0 : checkPacketWindow 62 0 1133 0 84 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow62At84 : checkPacketWindow 62 0 1133 84 112 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow62At112 : checkPacketWindow 62 0 1133 112 892 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow62At892 : checkPacketWindow 62 0 1133 892 1133 = true := by
  decide +kernel

theorem heavyRoot62 : checkPacketRoot 62 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 84
  · exact ⟨0,84,by omega,h0,heavyWindow62At0⟩
  by_cases h84 : b.val < 112
  · exact ⟨84,112,by omega,h84,heavyWindow62At84⟩
  by_cases h112 : b.val < 892
  · exact ⟨112,892,by omega,h112,heavyWindow62At112⟩
  exact ⟨892,1133,by omega,b.isLt,heavyWindow62At892⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow63At0 : checkPacketWindow 63 0 1133 0 85 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow63At85 : checkPacketWindow 63 0 1133 85 138 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow63At138 : checkPacketWindow 63 0 1133 138 942 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow63At942 : checkPacketWindow 63 0 1133 942 1133 = true := by
  decide +kernel

theorem heavyRoot63 : checkPacketRoot 63 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 85
  · exact ⟨0,85,by omega,h0,heavyWindow63At0⟩
  by_cases h85 : b.val < 138
  · exact ⟨85,138,by omega,h85,heavyWindow63At85⟩
  by_cases h138 : b.val < 942
  · exact ⟨138,942,by omega,h138,heavyWindow63At138⟩
  exact ⟨942,1133,by omega,b.isLt,heavyWindow63At942⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow64At0 : checkPacketWindow 64 0 1133 0 80 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow64At80 : checkPacketWindow 64 0 1133 80 112 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow64At112 : checkPacketWindow 64 0 1133 112 920 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow64At920 : checkPacketWindow 64 0 1133 920 1133 = true := by
  decide +kernel

theorem heavyRoot64 : checkPacketRoot 64 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 80
  · exact ⟨0,80,by omega,h0,heavyWindow64At0⟩
  by_cases h80 : b.val < 112
  · exact ⟨80,112,by omega,h80,heavyWindow64At80⟩
  by_cases h112 : b.val < 920
  · exact ⟨112,920,by omega,h112,heavyWindow64At112⟩
  exact ⟨920,1133,by omega,b.isLt,heavyWindow64At920⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow65At0 : checkPacketWindow 65 0 1133 0 94 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow65At94 : checkPacketWindow 65 0 1133 94 403 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow65At403 : checkPacketWindow 65 0 1133 403 1133 = true := by
  decide +kernel

theorem heavyRoot65 : checkPacketRoot 65 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 94
  · exact ⟨0,94,by omega,h0,heavyWindow65At0⟩
  by_cases h94 : b.val < 403
  · exact ⟨94,403,by omega,h94,heavyWindow65At94⟩
  exact ⟨403,1133,by omega,b.isLt,heavyWindow65At403⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow66At0 : checkPacketWindow 66 0 1133 0 95 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow66At95 : checkPacketWindow 66 0 1133 95 267 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow66At267 : checkPacketWindow 66 0 1133 267 1096 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow66At1096 : checkPacketWindow 66 0 1133 1096 1133 = true := by
  decide +kernel

theorem heavyRoot66 : checkPacketRoot 66 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 95
  · exact ⟨0,95,by omega,h0,heavyWindow66At0⟩
  by_cases h95 : b.val < 267
  · exact ⟨95,267,by omega,h95,heavyWindow66At95⟩
  by_cases h267 : b.val < 1096
  · exact ⟨267,1096,by omega,h267,heavyWindow66At267⟩
  exact ⟨1096,1133,by omega,b.isLt,heavyWindow66At1096⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow67At0 : checkPacketWindow 67 0 1133 0 87 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow67At87 : checkPacketWindow 67 0 1133 87 117 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow67At117 : checkPacketWindow 67 0 1133 117 952 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow67At952 : checkPacketWindow 67 0 1133 952 1133 = true := by
  decide +kernel

theorem heavyRoot67 : checkPacketRoot 67 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 87
  · exact ⟨0,87,by omega,h0,heavyWindow67At0⟩
  by_cases h87 : b.val < 117
  · exact ⟨87,117,by omega,h87,heavyWindow67At87⟩
  by_cases h117 : b.val < 952
  · exact ⟨117,952,by omega,h117,heavyWindow67At117⟩
  exact ⟨952,1133,by omega,b.isLt,heavyWindow67At952⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow68At0 : checkPacketWindow 68 0 1133 0 97 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow68At97 : checkPacketWindow 68 0 1133 97 440 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow68At440 : checkPacketWindow 68 0 1133 440 1133 = true := by
  decide +kernel

theorem heavyRoot68 : checkPacketRoot 68 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 97
  · exact ⟨0,97,by omega,h0,heavyWindow68At0⟩
  by_cases h97 : b.val < 440
  · exact ⟨97,440,by omega,h97,heavyWindow68At97⟩
  exact ⟨440,1133,by omega,b.isLt,heavyWindow68At440⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow69At0 : checkPacketWindow 69 0 1133 0 98 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow69At98 : checkPacketWindow 69 0 1133 98 913 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow69At913 : checkPacketWindow 69 0 1133 913 1133 = true := by
  decide +kernel

theorem heavyRoot69 : checkPacketRoot 69 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 98
  · exact ⟨0,98,by omega,h0,heavyWindow69At0⟩
  by_cases h98 : b.val < 913
  · exact ⟨98,913,by omega,h98,heavyWindow69At98⟩
  exact ⟨913,1133,by omega,b.isLt,heavyWindow69At913⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow70At0 : checkPacketWindow 70 0 1133 0 100 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow70At100 : checkPacketWindow 70 0 1133 100 916 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow70At916 : checkPacketWindow 70 0 1133 916 1133 = true := by
  decide +kernel

theorem heavyRoot70 : checkPacketRoot 70 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 100
  · exact ⟨0,100,by omega,h0,heavyWindow70At0⟩
  by_cases h100 : b.val < 916
  · exact ⟨100,916,by omega,h100,heavyWindow70At100⟩
  exact ⟨916,1133,by omega,b.isLt,heavyWindow70At916⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow71At0 : checkPacketWindow 71 0 1133 0 100 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow71At100 : checkPacketWindow 71 0 1133 100 919 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow71At919 : checkPacketWindow 71 0 1133 919 1133 = true := by
  decide +kernel

theorem heavyRoot71 : checkPacketRoot 71 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 100
  · exact ⟨0,100,by omega,h0,heavyWindow71At0⟩
  by_cases h100 : b.val < 919
  · exact ⟨100,919,by omega,h100,heavyWindow71At100⟩
  exact ⟨919,1133,by omega,b.isLt,heavyWindow71At919⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow72At0 : checkPacketWindow 72 0 1133 0 87 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow72At87 : checkPacketWindow 72 0 1133 87 88 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow72At88 : checkPacketWindow 72 0 1133 88 106 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow72At106 : checkPacketWindow 72 0 1133 106 116 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow72At116 : checkPacketWindow 72 0 1133 116 428 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow72At428 : checkPacketWindow 72 0 1133 428 967 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow72At967 : checkPacketWindow 72 0 1133 967 1133 = true := by
  decide +kernel

theorem heavyRoot72 : checkPacketRoot 72 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 87
  · exact ⟨0,87,by omega,h0,heavyWindow72At0⟩
  by_cases h87 : b.val < 88
  · exact ⟨87,88,by omega,h87,heavyWindow72At87⟩
  by_cases h88 : b.val < 106
  · exact ⟨88,106,by omega,h88,heavyWindow72At88⟩
  by_cases h106 : b.val < 116
  · exact ⟨106,116,by omega,h106,heavyWindow72At106⟩
  by_cases h116 : b.val < 428
  · exact ⟨116,428,by omega,h116,heavyWindow72At116⟩
  by_cases h428 : b.val < 967
  · exact ⟨428,967,by omega,h428,heavyWindow72At428⟩
  exact ⟨967,1133,by omega,b.isLt,heavyWindow72At967⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow73At0 : checkPacketWindow 73 0 1133 0 102 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow73At102 : checkPacketWindow 73 0 1133 102 461 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow73At461 : checkPacketWindow 73 0 1133 461 1133 = true := by
  decide +kernel

theorem heavyRoot73 : checkPacketRoot 73 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 102
  · exact ⟨0,102,by omega,h0,heavyWindow73At0⟩
  by_cases h102 : b.val < 461
  · exact ⟨102,461,by omega,h102,heavyWindow73At102⟩
  exact ⟨461,1133,by omega,b.isLt,heavyWindow73At461⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow74At0 : checkPacketWindow 74 0 1133 0 103 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow74At103 : checkPacketWindow 74 0 1133 103 299 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow74At299 : checkPacketWindow 74 0 1133 299 1133 = true := by
  decide +kernel

theorem heavyRoot74 : checkPacketRoot 74 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 103
  · exact ⟨0,103,by omega,h0,heavyWindow74At0⟩
  by_cases h103 : b.val < 299
  · exact ⟨103,299,by omega,h103,heavyWindow74At103⟩
  exact ⟨299,1133,by omega,b.isLt,heavyWindow74At299⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow75At0 : checkPacketWindow 75 0 1133 0 105 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow75At105 : checkPacketWindow 75 0 1133 105 945 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow75At945 : checkPacketWindow 75 0 1133 945 1133 = true := by
  decide +kernel

theorem heavyRoot75 : checkPacketRoot 75 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 105
  · exact ⟨0,105,by omega,h0,heavyWindow75At0⟩
  by_cases h105 : b.val < 945
  · exact ⟨105,945,by omega,h105,heavyWindow75At105⟩
  exact ⟨945,1133,by omega,b.isLt,heavyWindow75At945⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow76At0 : checkPacketWindow 76 0 1133 0 112 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow76At112 : checkPacketWindow 76 0 1133 112 1061 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow76At1061 : checkPacketWindow 76 0 1133 1061 1133 = true := by
  decide +kernel

theorem heavyRoot76 : checkPacketRoot 76 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 112
  · exact ⟨0,112,by omega,h0,heavyWindow76At0⟩
  by_cases h112 : b.val < 1061
  · exact ⟨112,1061,by omega,h112,heavyWindow76At112⟩
  exact ⟨1061,1133,by omega,b.isLt,heavyWindow76At1061⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow77At0 : checkPacketWindow 77 0 1133 0 113 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow77At113 : checkPacketWindow 77 0 1133 113 1087 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow77At1087 : checkPacketWindow 77 0 1133 1087 1133 = true := by
  decide +kernel

theorem heavyRoot77 : checkPacketRoot 77 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 113
  · exact ⟨0,113,by omega,h0,heavyWindow77At0⟩
  by_cases h113 : b.val < 1087
  · exact ⟨113,1087,by omega,h113,heavyWindow77At113⟩
  exact ⟨1087,1133,by omega,b.isLt,heavyWindow77At1087⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow78At0 : checkPacketWindow 78 0 1133 0 108 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow78At108 : checkPacketWindow 78 0 1133 108 986 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow78At986 : checkPacketWindow 78 0 1133 986 1133 = true := by
  decide +kernel

theorem heavyRoot78 : checkPacketRoot 78 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 108
  · exact ⟨0,108,by omega,h0,heavyWindow78At0⟩
  by_cases h108 : b.val < 986
  · exact ⟨108,986,by omega,h108,heavyWindow78At108⟩
  exact ⟨986,1133,by omega,b.isLt,heavyWindow78At986⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow79At0 : checkPacketWindow 79 0 1133 0 115 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow79At115 : checkPacketWindow 79 0 1133 115 956 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow79At956 : checkPacketWindow 79 0 1133 956 1133 = true := by
  decide +kernel

theorem heavyRoot79 : checkPacketRoot 79 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 115
  · exact ⟨0,115,by omega,h0,heavyWindow79At0⟩
  by_cases h115 : b.val < 956
  · exact ⟨115,956,by omega,h115,heavyWindow79At115⟩
  exact ⟨956,1133,by omega,b.isLt,heavyWindow79At956⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow80At0 : checkPacketWindow 80 0 1133 0 103 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow80At103 : checkPacketWindow 80 0 1133 103 489 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow80At489 : checkPacketWindow 80 0 1133 489 1133 = true := by
  decide +kernel

theorem heavyRoot80 : checkPacketRoot 80 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 103
  · exact ⟨0,103,by omega,h0,heavyWindow80At0⟩
  by_cases h103 : b.val < 489
  · exact ⟨103,489,by omega,h103,heavyWindow80At103⟩
  exact ⟨489,1133,by omega,b.isLt,heavyWindow80At489⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow81At0 : checkPacketWindow 81 0 1133 0 111 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow81At111 : checkPacketWindow 81 0 1133 111 1076 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow81At1076 : checkPacketWindow 81 0 1133 1076 1133 = true := by
  decide +kernel

theorem heavyRoot81 : checkPacketRoot 81 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 111
  · exact ⟨0,111,by omega,h0,heavyWindow81At0⟩
  by_cases h111 : b.val < 1076
  · exact ⟨111,1076,by omega,h111,heavyWindow81At111⟩
  exact ⟨1076,1133,by omega,b.isLt,heavyWindow81At1076⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow82At0 : checkPacketWindow 82 0 1133 0 116 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow82At116 : checkPacketWindow 82 0 1133 116 1133 = true := by
  decide +kernel

theorem heavyRoot82 : checkPacketRoot 82 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 116
  · exact ⟨0,116,by omega,h0,heavyWindow82At0⟩
  exact ⟨116,1133,by omega,b.isLt,heavyWindow82At116⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow83At0 : checkPacketWindow 83 0 1133 0 117 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow83At117 : checkPacketWindow 83 0 1133 117 1084 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow83At1084 : checkPacketWindow 83 0 1133 1084 1133 = true := by
  decide +kernel

theorem heavyRoot83 : checkPacketRoot 83 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 117
  · exact ⟨0,117,by omega,h0,heavyWindow83At0⟩
  by_cases h117 : b.val < 1084
  · exact ⟨117,1084,by omega,h117,heavyWindow83At117⟩
  exact ⟨1084,1133,by omega,b.isLt,heavyWindow83At1084⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow84At0 : checkPacketWindow 84 0 1133 0 118 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow84At118 : checkPacketWindow 84 0 1133 118 1133 = true := by
  decide +kernel

theorem heavyRoot84 : checkPacketRoot 84 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 118
  · exact ⟨0,118,by omega,h0,heavyWindow84At0⟩
  exact ⟨118,1133,by omega,b.isLt,heavyWindow84At118⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow85At0 : checkPacketWindow 85 0 1133 0 128 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow85At128 : checkPacketWindow 85 0 1133 128 1133 = true := by
  decide +kernel

theorem heavyRoot85 : checkPacketRoot 85 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h0 : b.val < 128
  · exact ⟨0,128,by omega,h0,heavyWindow85At0⟩
  exact ⟨128,1133,by omega,b.isLt,heavyWindow85At128⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow86At0 : checkPacketWindow 86 0 1133 0 116 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow86At116 : checkPacketWindow 86 0 1133 116 1011 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem heavyWindow86At1011 : checkPacketWindow 86 0 1133 1011 1133 = true := by
  decide +kernel

end JR13
