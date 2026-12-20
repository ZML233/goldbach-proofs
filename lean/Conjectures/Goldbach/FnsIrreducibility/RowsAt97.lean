import Conjectures.Goldbach.FnsIrreducibility.Row17

namespace FNSBridge.P17

def rs97 : List ℕ := [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 21, 23, 24, 25, 26, 29, 31, 32, 35, 36, 37, 38, 39, 40, 41, 43, 44, 48, 49, 53, 54, 56, 57, 58, 59, 60, 61, 62, 65, 66, 68, 71, 72, 73, 74, 76, 80, 81, 82, 83, 84, 86, 87, 88, 90, 91, 92, 93, 94, 95]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem rows97 : Plane17 97 16 rs97 := by
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  all_goals unfold Row; decide +kernel

end FNSBridge.P17
