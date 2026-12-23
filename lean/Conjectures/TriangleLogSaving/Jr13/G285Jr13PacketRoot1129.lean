import Conjectures.TriangleLogSaving.Jr13.G285Jr13PacketWindow0
import Conjectures.TriangleLogSaving.Jr13.G285Jr13PacketWindow280
import Conjectures.TriangleLogSaving.Jr13.G285Jr13PacketWindow1000
import Conjectures.TriangleLogSaving.Jr13.G285Jr13PacketWindow1130

namespace JR13
open Finset

theorem packetRoot1129 : checkPacketRoot 1129 0 1133 = true := by
  apply checkPacketRoot_of_windows
  intro b
  by_cases h280 : b.val < 280
  · exact ⟨0,280,Nat.zero_le _,h280,firstPacketWindow1129⟩
  by_cases h1000 : b.val < 1000
  · exact ⟨280,1000,Nat.le_of_not_gt h280,h1000,packetWindow1129_280⟩
  by_cases h1130 : b.val < 1130
  · exact ⟨1000,1130,Nat.le_of_not_gt h1000,h1130,packetWindow1129_1000⟩
  exact ⟨1130,1133,Nat.le_of_not_gt h1130,b.isLt,packetWindow1129_1130⟩

end JR13
