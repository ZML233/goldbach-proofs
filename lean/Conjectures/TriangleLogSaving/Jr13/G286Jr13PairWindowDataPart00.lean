import Conjectures.TriangleLogSaving.Jr13.G286Jr13HintedPairs

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem hintedPair19Window0 : checkHintedPairWindow 19 0 6 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem hintedPair19Window6 : checkHintedPairWindow 19 6 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem hintedPair19Window12 : checkHintedPairWindow 19 12 18 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem hintedPair19Window18 : checkHintedPairWindow 19 18 24 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem hintedPair19Window24 : checkHintedPairWindow 19 24 26 = true := by
  decide +kernel

theorem hintedWindowRow19 : checkHintedPairs 19 = true := by
  have hLength : (rowList 19).length = 26 := by decide +kernel
  apply checkHintedPairs_of_windows
  intro i hi
  rw [hLength] at hi
  by_cases h0 : i < 6
  · exact ⟨0,6,by omega,h0,hintedPair19Window0⟩
  by_cases h6 : i < 12
  · exact ⟨6,12,by omega,h6,hintedPair19Window6⟩
  by_cases h12 : i < 18
  · exact ⟨12,18,by omega,h12,hintedPair19Window12⟩
  by_cases h18 : i < 24
  · exact ⟨18,24,by omega,h18,hintedPair19Window18⟩
  exact ⟨24,26,by omega,hi,hintedPair19Window24⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem hintedPair47Window0 : checkHintedPairWindow 47 0 6 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem hintedPair47Window6 : checkHintedPairWindow 47 6 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem hintedPair47Window12 : checkHintedPairWindow 47 12 18 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem hintedPair47Window18 : checkHintedPairWindow 47 18 24 = true := by
  decide +kernel

theorem hintedWindowRow47 : checkHintedPairs 47 = true := by
  have hLength : (rowList 47).length = 24 := by decide +kernel
  apply checkHintedPairs_of_windows
  intro i hi
  rw [hLength] at hi
  by_cases h0 : i < 6
  · exact ⟨0,6,by omega,h0,hintedPair47Window0⟩
  by_cases h6 : i < 12
  · exact ⟨6,12,by omega,h6,hintedPair47Window6⟩
  by_cases h12 : i < 18
  · exact ⟨12,18,by omega,h12,hintedPair47Window12⟩
  exact ⟨18,24,by omega,hi,hintedPair47Window18⟩

end JR13
