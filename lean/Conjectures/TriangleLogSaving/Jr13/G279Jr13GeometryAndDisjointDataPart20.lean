import Conjectures.TriangleLogSaving.Jr13.G279Jr13GeometryAndDisjointDataPart19

namespace JR13
open Finset

set_option maxHeartbeats 30000000 in
theorem gapChecksrrrll : ∀ x : Fin 4, safeGap (122 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapChecksrrrlrl : ∀ x : Fin 2, safeGap (126 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapChecksrrrlrr : ∀ x : Fin 3, safeGap (128 + x.val) = true := by
  decide +kernel

theorem gapChecksrrrlr (x : ℕ) (hl : 126 ≤ x) (hh : x < 131) :
    safeGap x = true := by
  by_cases cut : x < 128
  ·
    have hh := gapChecksrrrlrl (⟨x - 126, by omega⟩ : Fin 2)
    rwa [show 126 + (x - 126) = x by omega] at hh
  ·
    have hh := gapChecksrrrlrr (⟨x - 128, by omega⟩ : Fin 3)
    rwa [show 128 + (x - 128) = x by omega] at hh

theorem gapChecksrrrl (x : ℕ) (hl : 122 ≤ x) (hh : x < 131) :
    safeGap x = true := by
  by_cases cut : x < 126
  ·
    have hh := gapChecksrrrll (⟨x - 122, by omega⟩ : Fin 4)
    rwa [show 122 + (x - 122) = x by omega] at hh
  ·
    exact gapChecksrrrlr x (by omega) hh

set_option maxHeartbeats 30000000 in
theorem gapChecksrrrrl : ∀ x : Fin 4, safeGap (131 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapChecksrrrrrl : ∀ x : Fin 2, safeGap (135 + x.val) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem gapChecksrrrrrr : ∀ x : Fin 3, safeGap (137 + x.val) = true := by
  decide +kernel

theorem gapChecksrrrrr (x : ℕ) (hl : 135 ≤ x) (hh : x < 140) :
    safeGap x = true := by
  by_cases cut : x < 137
  ·
    have hh := gapChecksrrrrrl (⟨x - 135, by omega⟩ : Fin 2)
    rwa [show 135 + (x - 135) = x by omega] at hh
  ·
    have hh := gapChecksrrrrrr (⟨x - 137, by omega⟩ : Fin 3)
    rwa [show 137 + (x - 137) = x by omega] at hh

theorem gapChecksrrrr (x : ℕ) (hl : 131 ≤ x) (hh : x < 140) :
    safeGap x = true := by
  by_cases cut : x < 135
  ·
    have hh := gapChecksrrrrl (⟨x - 131, by omega⟩ : Fin 4)
    rwa [show 131 + (x - 131) = x by omega] at hh
  ·
    exact gapChecksrrrrr x (by omega) hh

theorem gapChecksrrr (x : ℕ) (hl : 122 ≤ x) (hh : x < 140) :
    safeGap x = true := by
  by_cases cut : x < 131
  ·
    exact gapChecksrrrl x hl cut
  ·
    exact gapChecksrrrr x (by omega) hh

theorem gapChecksrr (x : ℕ) (hl : 105 ≤ x) (hh : x < 140) :
    safeGap x = true := by
  by_cases cut : x < 122
  ·
    exact gapChecksrrl x hl cut
  ·
    exact gapChecksrrr x (by omega) hh

theorem gapChecksr (x : ℕ) (hl : 70 ≤ x) (hh : x < 140) :
    safeGap x = true := by
  by_cases cut : x < 105
  ·
    exact gapChecksrl x hl cut
  ·
    exact gapChecksrr x (by omega) hh

theorem gapChecks (x : ℕ) (hl : 0 ≤ x) (hh : x < 140) :
    safeGap x = true := by
  by_cases cut : x < 70
  ·
    exact gapChecksl x hl cut
  ·
    exact gapChecksr x (by omega) hh

def certifiedGeometry : TableGeometry :=
  geometry_of_finite fun x => geometry_of_pass x.isLt (geometryChecks x.val (Nat.zero_le _) x.isLt)

def certifiedDisjoint (boxes : BoxSound)
    (pairs : ∀ p : Fin 140, ∀ x ∈ R p.val, ∀ y ∈ R p.val, x < y → ∀ e, PairCert x y e) :
    DisjointCertificates :=
  disjoint_of_finite (fun p => gapChecks p.val (Nat.zero_le _) p.isLt) boxes pairs

end JR13
