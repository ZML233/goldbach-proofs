import Conjectures.Goldbach.FnsIrreducibility.Row17

namespace FNSBridge.P17

def rs79 : List ℕ := [0, 1, 2, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 31, 32, 33, 36, 38, 40, 41, 42, 44, 45, 46, 49, 50, 51, 52, 55, 57, 58, 61, 62, 64, 65, 67, 69, 71, 72, 73, 76, 78]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem rows79 : Plane17 79 13 rs79 := by
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  all_goals unfold Row; decide +kernel

end FNSBridge.P17
