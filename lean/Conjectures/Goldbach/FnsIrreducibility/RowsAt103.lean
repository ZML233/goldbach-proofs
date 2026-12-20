import Conjectures.Goldbach.FnsIrreducibility.Row17

namespace FNSBridge.P17

def rs103 : List ℕ := [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 28, 29, 30, 32, 33, 34, 35, 36, 38, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 91, 92, 93, 96, 97, 98, 99, 100, 101]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem rows103 : Plane17 103 17 rs103 := by
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  all_goals unfold Row; decide +kernel

end FNSBridge.P17
