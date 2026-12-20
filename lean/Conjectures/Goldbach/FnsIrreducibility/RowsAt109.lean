import Conjectures.Goldbach.FnsIrreducibility.Row17

namespace FNSBridge.P17

def rs109 : List ℕ := [0, 1, 4, 6, 10, 11, 13, 14, 16, 18, 24, 27, 30, 34, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 50, 51, 52, 53, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 75, 79, 82, 85, 91, 93, 95, 96, 98, 99, 103, 105, 108]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem rows109 : Plane17 109 18 rs109 := by
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  all_goals unfold Row; decide +kernel

end FNSBridge.P17
