import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row15Grid

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse PackedNat

namespace Outer186OrderTwo.Row15
noncomputable section

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
noncomputable def d0 : {v : Row // v = Swift.direct pData grid 0 0 95639} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [← literal_eq]
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
noncomputable def d1 : {v : Row // v = Swift.direct pData grid 1 46421 49218} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    unfold Swift.direct Swift.baseFast
    rw [lg1_eq]
    rw [← literal_eq]
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
noncomputable def d2 : {v : Row // v = Swift.direct pData grid 2 24576 71063} := by
  have ht : Swift.threshold pData = 24576 := by decide +kernel
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    unfold Swift.direct Swift.baseFast Swift.otherFast
    rw [ht]
    rw [← literal_eq]
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
noncomputable def d3 : {v : Row // v = Swift.direct pData grid 3 72362 23277} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    unfold Swift.direct Swift.baseFast
    rw [lg3_eq]
    rw [← literal_eq]
    reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def fw0 : {v : ℕ // v = forwardWindow 89197 95639} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def pc0 : {v : ℕ // v = pricedFields lanes (correlate lanes N fw0.val (revResize lanes lanes 17 N (Swift.baseFast literal grid 0 0 N)))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def pc1 : {v : ℕ // v = pricedFields lanes (correlate lanes N fw0.val (revResize lanes lanes 17 N (Swift.baseFast pData grid 1 0 N)))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    unfold Swift.baseFast
    rw [lg1Full_eq]
    rw [← literal_eq]
    reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def pc2 : {v : ℕ // v = pricedFields lanes (correlate lanes N fw0.val (revResize lanes lanes 17 N (Swift.baseFast pData grid 2 0 N)))} := by
  have ht : Swift.threshold pData = 24576 := by decide +kernel
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    unfold Swift.baseFast Swift.otherFast
    rw [ht]
    rw [← literal_eq]
    reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def pc3 : {v : ℕ // v = pricedFields lanes (correlate lanes N fw0.val (revResize lanes lanes 17 N (Swift.baseFast pData grid 3 0 N)))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    unfold Swift.baseFast
    rw [lg3Full_eq]
    rw [← literal_eq]
    reduce

noncomputable def corrFun (k : ℕ) : ℕ :=
  if k = 0 then pc0.val else if k = 1 then pc1.val else if k = 2 then pc2.val else pc3.val

theorem corrFun_eq : ∀ k ≤ 3, corrFun k = palmCorr pData 0 k := by
  have hlo : rankMaskFirst 0 40 = 89197 := by decide +kernel
  have hhi : rankMaskEnd 0 = 95639 := by decide +kernel
  intro k hk
  interval_cases k
  · exact pc0.property.trans (by unfold palmCorr RankData.erasedPacked RankData.packedRaw; rw [hlo, hhi, fw0.property, literal_eq, grid_eq]; rfl)
  · exact pc1.property.trans (by unfold palmCorr RankData.erasedPacked RankData.packedRaw; rw [hlo, hhi, fw0.property, grid_eq]; rfl)
  · exact pc2.property.trans (by unfold palmCorr RankData.erasedPacked RankData.packedRaw; rw [hlo, hhi, fw0.property, grid_eq]; rfl)
  · exact pc3.property.trans (by unfold palmCorr RankData.erasedPacked RankData.packedRaw; rw [hlo, hhi, fw0.property, grid_eq]; rfl)

end
end Outer186OrderTwo.Row15
