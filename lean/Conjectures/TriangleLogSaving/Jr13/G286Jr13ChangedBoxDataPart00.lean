import Conjectures.TriangleLogSaving.Jr13.G286Jr13LegacyBoxesCore

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox7At7 : changedBoxWindow 7 7 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox7At19 : changedBoxWindow 7 19 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox7At31 : changedBoxWindow 7 31 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox7At43 : changedBoxWindow 7 43 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox7At55 : changedBoxWindow 7 55 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox7At67 : changedBoxWindow 7 67 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox7At79 : changedBoxWindow 7 79 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox7At91 : changedBoxWindow 7 91 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox7At103 : changedBoxWindow 7 103 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox7At115 : changedBoxWindow 7 115 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox7At127 : changedBoxWindow 7 127 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox7At139 : changedBoxWindow 7 139 1 = true := by
  decide +kernel

theorem changedRow7 : safeChangedRow 7 = true := by
  apply safeChangedRow_of_windows
  intro q hq
  by_cases h7 : q.val < 19
  · exact ⟨7,12,by omega,h7,changedBox7At7⟩
  by_cases h19 : q.val < 31
  · exact ⟨19,12,by omega,h19,changedBox7At19⟩
  by_cases h31 : q.val < 43
  · exact ⟨31,12,by omega,h31,changedBox7At31⟩
  by_cases h43 : q.val < 55
  · exact ⟨43,12,by omega,h43,changedBox7At43⟩
  by_cases h55 : q.val < 67
  · exact ⟨55,12,by omega,h55,changedBox7At55⟩
  by_cases h67 : q.val < 79
  · exact ⟨67,12,by omega,h67,changedBox7At67⟩
  by_cases h79 : q.val < 91
  · exact ⟨79,12,by omega,h79,changedBox7At79⟩
  by_cases h91 : q.val < 103
  · exact ⟨91,12,by omega,h91,changedBox7At91⟩
  by_cases h103 : q.val < 115
  · exact ⟨103,12,by omega,h103,changedBox7At103⟩
  by_cases h115 : q.val < 127
  · exact ⟨115,12,by omega,h115,changedBox7At115⟩
  by_cases h127 : q.val < 139
  · exact ⟨127,12,by omega,h127,changedBox7At127⟩
  exact ⟨139,1,by omega,q.isLt,changedBox7At139⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox8At8 : changedBoxWindow 8 8 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox8At20 : changedBoxWindow 8 20 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox8At32 : changedBoxWindow 8 32 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox8At44 : changedBoxWindow 8 44 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox8At56 : changedBoxWindow 8 56 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox8At68 : changedBoxWindow 8 68 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox8At80 : changedBoxWindow 8 80 12 = true := by
  decide +kernel

end JR13
