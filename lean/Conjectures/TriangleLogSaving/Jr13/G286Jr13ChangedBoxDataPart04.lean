import Conjectures.TriangleLogSaving.Jr13.G286Jr13ChangedBoxDataPart03

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox72At84 : changedBoxWindow 72 84 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox72At96 : changedBoxWindow 72 96 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox72At108 : changedBoxWindow 72 108 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox72At120 : changedBoxWindow 72 120 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox72At132 : changedBoxWindow 72 132 8 = true := by
  decide +kernel

theorem changedRow72 : safeChangedRow 72 = true := by
  apply safeChangedRow_of_windows
  intro q hq
  by_cases h72 : q.val < 84
  · exact ⟨72,12,by omega,h72,changedBox72At72⟩
  by_cases h84 : q.val < 96
  · exact ⟨84,12,by omega,h84,changedBox72At84⟩
  by_cases h96 : q.val < 108
  · exact ⟨96,12,by omega,h96,changedBox72At96⟩
  by_cases h108 : q.val < 120
  · exact ⟨108,12,by omega,h108,changedBox72At108⟩
  by_cases h120 : q.val < 132
  · exact ⟨120,12,by omega,h120,changedBox72At120⟩
  exact ⟨132,8,by omega,q.isLt,changedBox72At132⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox87At87 : changedBoxWindow 87 87 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox87At99 : changedBoxWindow 87 99 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox87At111 : changedBoxWindow 87 111 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox87At123 : changedBoxWindow 87 123 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox87At135 : changedBoxWindow 87 135 5 = true := by
  decide +kernel

theorem changedRow87 : safeChangedRow 87 = true := by
  apply safeChangedRow_of_windows
  intro q hq
  by_cases h87 : q.val < 99
  · exact ⟨87,12,by omega,h87,changedBox87At87⟩
  by_cases h99 : q.val < 111
  · exact ⟨99,12,by omega,h99,changedBox87At99⟩
  by_cases h111 : q.val < 123
  · exact ⟨111,12,by omega,h111,changedBox87At111⟩
  by_cases h123 : q.val < 135
  · exact ⟨123,12,by omega,h123,changedBox87At123⟩
  exact ⟨135,5,by omega,q.isLt,changedBox87At135⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox103At103 : changedBoxWindow 103 103 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox103At115 : changedBoxWindow 103 115 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox103At127 : changedBoxWindow 103 127 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox103At139 : changedBoxWindow 103 139 1 = true := by
  decide +kernel

theorem changedRow103 : safeChangedRow 103 = true := by
  apply safeChangedRow_of_windows
  intro q hq
  by_cases h103 : q.val < 115
  · exact ⟨103,12,by omega,h103,changedBox103At103⟩
  by_cases h115 : q.val < 127
  · exact ⟨115,12,by omega,h115,changedBox103At115⟩
  by_cases h127 : q.val < 139
  · exact ⟨127,12,by omega,h127,changedBox103At127⟩
  exact ⟨139,1,by omega,q.isLt,changedBox103At139⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox116At116 : changedBoxWindow 116 116 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox116At128 : changedBoxWindow 116 128 12 = true := by
  decide +kernel

end JR13
