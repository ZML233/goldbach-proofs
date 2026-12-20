import Conjectures.Goldbach.FnsIrreducibility.Row17

namespace FNSBridge.P17

def rs47 : List ℕ := [0, 5, 10, 11, 13, 15, 19, 20, 22, 23, 26, 29, 30, 31, 33, 35, 38, 39, 40, 41, 43, 44, 45, 46]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem rows47 : Plane17 47 23 rs47 := by
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  all_goals unfold Row; decide +kernel

def rs61 : List ℕ := [0, 1, 3, 4, 5, 8, 9, 11, 12, 13, 14, 15, 16, 19, 20, 22, 23, 24, 25, 27, 28, 33, 34, 36, 37, 38, 39, 41, 42, 45, 46, 47, 48, 49, 50, 52, 53, 56, 57, 58, 60]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem rows61 : Plane17 61 10 rs61 := by
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  all_goals unfold Row; decide +kernel

end FNSBridge.P17
