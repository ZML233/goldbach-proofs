import Conjectures.TriangleLogSaving.Jr13.G286Jr13ChangedBoxDataPart00

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox8At92 : changedBoxWindow 8 92 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox8At104 : changedBoxWindow 8 104 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox8At116 : changedBoxWindow 8 116 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox8At128 : changedBoxWindow 8 128 12 = true := by
  decide +kernel

theorem changedRow8 : safeChangedRow 8 = true := by
  apply safeChangedRow_of_windows
  intro q hq
  by_cases h8 : q.val < 20
  · exact ⟨8,12,by omega,h8,changedBox8At8⟩
  by_cases h20 : q.val < 32
  · exact ⟨20,12,by omega,h20,changedBox8At20⟩
  by_cases h32 : q.val < 44
  · exact ⟨32,12,by omega,h32,changedBox8At32⟩
  by_cases h44 : q.val < 56
  · exact ⟨44,12,by omega,h44,changedBox8At44⟩
  by_cases h56 : q.val < 68
  · exact ⟨56,12,by omega,h56,changedBox8At56⟩
  by_cases h68 : q.val < 80
  · exact ⟨68,12,by omega,h68,changedBox8At68⟩
  by_cases h80 : q.val < 92
  · exact ⟨80,12,by omega,h80,changedBox8At80⟩
  by_cases h92 : q.val < 104
  · exact ⟨92,12,by omega,h92,changedBox8At92⟩
  by_cases h104 : q.val < 116
  · exact ⟨104,12,by omega,h104,changedBox8At104⟩
  by_cases h116 : q.val < 128
  · exact ⟨116,12,by omega,h116,changedBox8At116⟩
  exact ⟨128,12,by omega,q.isLt,changedBox8At128⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox17At17 : changedBoxWindow 17 17 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox17At29 : changedBoxWindow 17 29 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox17At41 : changedBoxWindow 17 41 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox17At53 : changedBoxWindow 17 53 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox17At65 : changedBoxWindow 17 65 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox17At77 : changedBoxWindow 17 77 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox17At89 : changedBoxWindow 17 89 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox17At101 : changedBoxWindow 17 101 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox17At113 : changedBoxWindow 17 113 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox17At125 : changedBoxWindow 17 125 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox17At137 : changedBoxWindow 17 137 3 = true := by
  decide +kernel

end JR13
