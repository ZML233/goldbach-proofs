import Conjectures.TriangleLogSaving.Jr13.G286Jr13ChangedBoxDataPart01

namespace JR13
open Finset

theorem changedRow17 : safeChangedRow 17 = true := by
  apply safeChangedRow_of_windows
  intro q hq
  by_cases h17 : q.val < 29
  · exact ⟨17,12,by omega,h17,changedBox17At17⟩
  by_cases h29 : q.val < 41
  · exact ⟨29,12,by omega,h29,changedBox17At29⟩
  by_cases h41 : q.val < 53
  · exact ⟨41,12,by omega,h41,changedBox17At41⟩
  by_cases h53 : q.val < 65
  · exact ⟨53,12,by omega,h53,changedBox17At53⟩
  by_cases h65 : q.val < 77
  · exact ⟨65,12,by omega,h65,changedBox17At65⟩
  by_cases h77 : q.val < 89
  · exact ⟨77,12,by omega,h77,changedBox17At77⟩
  by_cases h89 : q.val < 101
  · exact ⟨89,12,by omega,h89,changedBox17At89⟩
  by_cases h101 : q.val < 113
  · exact ⟨101,12,by omega,h101,changedBox17At101⟩
  by_cases h113 : q.val < 125
  · exact ⟨113,12,by omega,h113,changedBox17At113⟩
  by_cases h125 : q.val < 137
  · exact ⟨125,12,by omega,h125,changedBox17At125⟩
  exact ⟨137,3,by omega,q.isLt,changedBox17At137⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox19At19 : changedBoxWindow 19 19 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox19At31 : changedBoxWindow 19 31 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox19At43 : changedBoxWindow 19 43 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox19At55 : changedBoxWindow 19 55 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox19At67 : changedBoxWindow 19 67 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox19At79 : changedBoxWindow 19 79 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox19At91 : changedBoxWindow 19 91 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox19At103 : changedBoxWindow 19 103 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox19At115 : changedBoxWindow 19 115 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox19At127 : changedBoxWindow 19 127 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox19At139 : changedBoxWindow 19 139 1 = true := by
  decide +kernel

theorem changedRow19 : safeChangedRow 19 = true := by
  apply safeChangedRow_of_windows
  intro q hq
  by_cases h19 : q.val < 31
  · exact ⟨19,12,by omega,h19,changedBox19At19⟩
  by_cases h31 : q.val < 43
  · exact ⟨31,12,by omega,h31,changedBox19At31⟩
  by_cases h43 : q.val < 55
  · exact ⟨43,12,by omega,h43,changedBox19At43⟩
  by_cases h55 : q.val < 67
  · exact ⟨55,12,by omega,h55,changedBox19At55⟩
  by_cases h67 : q.val < 79
  · exact ⟨67,12,by omega,h67,changedBox19At67⟩
  by_cases h79 : q.val < 91
  · exact ⟨79,12,by omega,h79,changedBox19At79⟩
  by_cases h91 : q.val < 103
  · exact ⟨91,12,by omega,h91,changedBox19At91⟩
  by_cases h103 : q.val < 115
  · exact ⟨103,12,by omega,h103,changedBox19At103⟩
  by_cases h115 : q.val < 127
  · exact ⟨115,12,by omega,h115,changedBox19At115⟩
  by_cases h127 : q.val < 139
  · exact ⟨127,12,by omega,h127,changedBox19At127⟩
  exact ⟨139,1,by omega,q.isLt,changedBox19At139⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox30At30 : changedBoxWindow 30 30 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox30At42 : changedBoxWindow 30 42 12 = true := by
  decide +kernel

end JR13
