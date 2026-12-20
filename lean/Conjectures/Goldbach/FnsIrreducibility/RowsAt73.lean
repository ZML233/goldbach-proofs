import Conjectures.Goldbach.FnsIrreducibility.Row17

namespace FNSBridge.P17

def rs67 : List ℕ := [0, 1, 3, 5, 8, 9, 14, 15, 22, 24, 25, 27, 40, 42, 43, 45, 52, 53, 58, 59, 62, 64, 66]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem rows67 : Plane17 67 11 rs67 := by
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  all_goals unfold Row; decide +kernel

def rs73 : List ℕ := [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 30, 32, 35, 36, 37, 38, 41, 43, 46, 48, 49, 50, 51, 52, 54, 55, 56, 57, 61, 63, 64, 65, 66, 67, 69, 70, 71, 72]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem rows73 : Plane17 73 12 rs73 := by
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  all_goals unfold Row; decide +kernel

end FNSBridge.P17
