import Conjectures.TriangleLogSaving.Jr13.G286Jr13ChangedBoxDataPart02

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox30At54 : changedBoxWindow 30 54 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox30At66 : changedBoxWindow 30 66 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox30At78 : changedBoxWindow 30 78 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox30At90 : changedBoxWindow 30 90 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox30At102 : changedBoxWindow 30 102 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox30At114 : changedBoxWindow 30 114 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox30At126 : changedBoxWindow 30 126 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox30At138 : changedBoxWindow 30 138 2 = true := by
  decide +kernel

theorem changedRow30 : safeChangedRow 30 = true := by
  apply safeChangedRow_of_windows
  intro q hq
  by_cases h30 : q.val < 42
  · exact ⟨30,12,by omega,h30,changedBox30At30⟩
  by_cases h42 : q.val < 54
  · exact ⟨42,12,by omega,h42,changedBox30At42⟩
  by_cases h54 : q.val < 66
  · exact ⟨54,12,by omega,h54,changedBox30At54⟩
  by_cases h66 : q.val < 78
  · exact ⟨66,12,by omega,h66,changedBox30At66⟩
  by_cases h78 : q.val < 90
  · exact ⟨78,12,by omega,h78,changedBox30At78⟩
  by_cases h90 : q.val < 102
  · exact ⟨90,12,by omega,h90,changedBox30At90⟩
  by_cases h102 : q.val < 114
  · exact ⟨102,12,by omega,h102,changedBox30At102⟩
  by_cases h114 : q.val < 126
  · exact ⟨114,12,by omega,h114,changedBox30At114⟩
  by_cases h126 : q.val < 138
  · exact ⟨126,12,by omega,h126,changedBox30At126⟩
  exact ⟨138,2,by omega,q.isLt,changedBox30At138⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox62At62 : changedBoxWindow 62 62 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox62At74 : changedBoxWindow 62 74 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox62At86 : changedBoxWindow 62 86 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox62At98 : changedBoxWindow 62 98 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox62At110 : changedBoxWindow 62 110 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox62At122 : changedBoxWindow 62 122 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox62At134 : changedBoxWindow 62 134 6 = true := by
  decide +kernel

theorem changedRow62 : safeChangedRow 62 = true := by
  apply safeChangedRow_of_windows
  intro q hq
  by_cases h62 : q.val < 74
  · exact ⟨62,12,by omega,h62,changedBox62At62⟩
  by_cases h74 : q.val < 86
  · exact ⟨74,12,by omega,h74,changedBox62At74⟩
  by_cases h86 : q.val < 98
  · exact ⟨86,12,by omega,h86,changedBox62At86⟩
  by_cases h98 : q.val < 110
  · exact ⟨98,12,by omega,h98,changedBox62At98⟩
  by_cases h110 : q.val < 122
  · exact ⟨110,12,by omega,h110,changedBox62At110⟩
  by_cases h122 : q.val < 134
  · exact ⟨122,12,by omega,h122,changedBox62At122⟩
  exact ⟨134,6,by omega,q.isLt,changedBox62At134⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox72At72 : changedBoxWindow 72 72 12 = true := by
  decide +kernel

end JR13
