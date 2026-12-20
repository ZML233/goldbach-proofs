import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.FastProfile
import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.CoarseGraphT16

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse PackedNat

namespace Outer186OrderTwo.Row16
noncomputable section

def fam := highFamily 0

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : HighSetup 0 16 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  intro k hk
  interval_cases k <;> decide +kernel

def highWin0Fast : ℕ :=
  (signRepeat lanes 6442 * (2 ^ 224)) <<< (lanes * 89197)

theorem highWin0Fast_eq : highWin0Fast = highWindow 0 := by
  have h1 : rankMaskEnd 0 - rankMaskFirst 0 40 = 6442 := by decide +kernel
  have h2 : rankMaskFirst 0 40 = 89197 := by decide +kernel
  unfold highWin0Fast highWindow
  rw [h1, h2, signRepeat_eq (by decide : 0 < lanes)]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def hw0 : {v : ℕ // v = highWin0Fast} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
noncomputable def r0 : {v : ℕ // v = fam.raw 0} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
noncomputable def r1 : {v : ℕ // v = fam.raw 1} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
noncomputable def r2 : {v : ℕ // v = fam.raw 2} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
noncomputable def r3 : {v : ℕ // v = fam.raw 3} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def corr0 : {v : ℕ // v = priceCorr (pairCorr hw0.val r0.val)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def corr1 : {v : ℕ // v = priceCorr (pairCorr hw0.val r1.val)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def corr2 : {v : ℕ // v = priceCorr (pairCorr hw0.val r2.val)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def corr3 : {v : ℕ // v = priceCorr (pairCorr hw0.val r3.val)} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

noncomputable def corrFun (k : ℕ) : ℕ :=
  if k = 0 then corr0.val else if k = 1 then corr1.val else if k = 2 then corr2.val else corr3.val

theorem corrFun_eq : ∀ k ≤ fam.channels, corrFun k = priceCorr (pairCorr (highWindow 0) (fam.raw k)) := by
  intro k hk
  have hk' : k ≤ 3 := hk
  interval_cases k
  · exact corr0.property.trans (by rw [hw0.property, highWin0Fast_eq, r0.property])
  · exact corr1.property.trans (by rw [hw0.property, highWin0Fast_eq, r1.property])
  · exact corr2.property.trans (by rw [hw0.property, highWin0Fast_eq, r2.property])
  · exact corr3.property.trans (by rw [hw0.property, highWin0Fast_eq, r3.property])

end
end Outer186OrderTwo.Row16
