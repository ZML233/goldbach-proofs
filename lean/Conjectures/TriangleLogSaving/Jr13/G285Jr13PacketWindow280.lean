import Conjectures.TriangleLogSaving.Jr13.G283Jr13PacketChecks

namespace JR13

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem packetWindow1129_280 : checkPacketWindow 1129 0 1133 280 1000 = true := by
  decide +kernel

end JR13
