import Conjectures.Goldbach.FnsIrreducibility.Row17

namespace FNSBridge.P17

def rs11 : List ℕ := [0, 2, 6, 7, 8, 10]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem rows11 : Plane17 11 5 rs11 := by
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  all_goals unfold Row; decide +kernel

def rs13 : List ℕ := [0, 1, 12]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem rows13 : Plane17 13 2 rs13 := by
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  all_goals unfold Row; decide +kernel

def rs19 : List ℕ := [0, 1, 7, 11]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem rows19 : Plane17 19 3 rs19 := by
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  all_goals unfold Row; decide +kernel

def rs23 : List ℕ := [0, 5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem rows23 : Plane17 23 11 rs23 := by
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  all_goals unfold Row; decide +kernel

def rs29 : List ℕ := [0, 1, 4, 5, 6, 7, 9, 13, 16, 20, 22, 23, 24, 25, 28]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem rows29 : Plane17 29 14 rs29 := by
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  all_goals unfold Row; decide +kernel

def rs31 : List ℕ := [0, 3, 6, 11, 12, 13, 17, 21, 22, 24, 26]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem rows31 : Plane17 31 5 rs31 := by
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  all_goals unfold Row; decide +kernel

def rs37 : List ℕ := [0, 2, 5, 13, 15, 17, 18, 19, 20, 22, 24, 32, 35]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem rows37 : Plane17 37 6 rs37 := by
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  all_goals unfold Row; decide +kernel

end FNSBridge.P17
