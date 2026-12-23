import Conjectures.TriangleLogSaving.Jr13.G286Jr13ChangedBoxDataPart04

namespace JR13
open Finset

theorem changedRow116 : safeChangedRow 116 = true := by
  apply safeChangedRow_of_windows
  intro q hq
  by_cases h116 : q.val < 128
  · exact ⟨116,12,by omega,h116,changedBox116At116⟩
  exact ⟨128,12,by omega,q.isLt,changedBox116At128⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox117At117 : changedBoxWindow 117 117 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox117At129 : changedBoxWindow 117 129 11 = true := by
  decide +kernel

theorem changedRow117 : safeChangedRow 117 = true := by
  apply safeChangedRow_of_windows
  intro q hq
  by_cases h117 : q.val < 129
  · exact ⟨117,12,by omega,h117,changedBox117At117⟩
  exact ⟨129,11,by omega,q.isLt,changedBox117At129⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox119At119 : changedBoxWindow 119 119 12 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox119At131 : changedBoxWindow 119 131 9 = true := by
  decide +kernel

theorem changedRow119 : safeChangedRow 119 = true := by
  apply safeChangedRow_of_windows
  intro q hq
  by_cases h119 : q.val < 131
  · exact ⟨119,12,by omega,h119,changedBox119At119⟩
  exact ⟨131,9,by omega,q.isLt,changedBox119At131⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox129At129 : changedBoxWindow 129 129 11 = true := by
  decide +kernel

theorem changedRow129 : safeChangedRow 129 = true := by
  apply safeChangedRow_of_windows
  intro q hq
  exact ⟨129,11,by omega,q.isLt,changedBox129At129⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox130At130 : changedBoxWindow 130 130 10 = true := by
  decide +kernel

theorem changedRow130 : safeChangedRow 130 = true := by
  apply safeChangedRow_of_windows
  intro q hq
  exact ⟨130,10,by omega,q.isLt,changedBox130At130⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem changedBox134At134 : changedBoxWindow 134 134 6 = true := by
  decide +kernel

theorem changedRow134 : safeChangedRow 134 = true := by
  apply safeChangedRow_of_windows
  intro q hq
  exact ⟨134,6,by omega,q.isLt,changedBox134At134⟩

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslllllll : ∀ x : Fin 1, safeChangedRow (0 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowChecksllllllr : ∀ x : Fin 1, safeChangedRow (1 + x.val) = true := by
  decide +kernel

theorem changedRowChecksllllll (x : ℕ) (hl : 0 ≤ x) (hh : x < 2) :
    safeChangedRow x = true := by
  by_cases cut : x < 1
  ·
    have hh := changedRowCheckslllllll (⟨x - 0, by omega⟩ : Fin 1)
    rwa [show 0 + (x - 0) = x by omega] at hh
  ·
    have hh := changedRowChecksllllllr (⟨x - 1, by omega⟩ : Fin 1)
    rwa [show 1 + (x - 1) = x by omega] at hh

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslllllrl : ∀ x : Fin 1, safeChangedRow (2 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem changedRowCheckslllllrr : ∀ x : Fin 1, safeChangedRow (3 + x.val) = true := by
  decide +kernel

theorem changedRowCheckslllllr (x : ℕ) (hl : 2 ≤ x) (hh : x < 4) :
    safeChangedRow x = true := by
  by_cases cut : x < 3
  ·
    have hh := changedRowCheckslllllrl (⟨x - 2, by omega⟩ : Fin 1)
    rwa [show 2 + (x - 2) = x by omega] at hh
  ·
    have hh := changedRowCheckslllllrr (⟨x - 3, by omega⟩ : Fin 1)
    rwa [show 3 + (x - 3) = x by omega] at hh

theorem changedRowCheckslllll (x : ℕ) (hl : 0 ≤ x) (hh : x < 4) :
    safeChangedRow x = true := by
  by_cases cut : x < 2
  ·
    exact changedRowChecksllllll x hl cut
  ·
    exact changedRowCheckslllllr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem changedRowChecksllllrll : ∀ x : Fin 1, safeChangedRow (4 + x.val) = true := by
  decide +kernel

end JR13
