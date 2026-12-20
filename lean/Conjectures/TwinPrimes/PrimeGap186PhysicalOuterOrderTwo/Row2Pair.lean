import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.FastProfile

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse PackedNat

namespace Outer186OrderTwo.Row2
noncomputable section

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def inputsPair : {v : ℕ // v = DualInput.pair 4703 9754 49152 26925579006572934854001402008640944036836582326459448063047762496570} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def fam := DualInput.use 4703 inputsPair.val

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem eqFam : fam = lowFamily 0 2 :=
  (DualInput.spec (b := 0) (q := 2) (a := 4703) (c := 9754) (t := 49152) (z := 26925579006572934854001402008640944036836582326459448063047762496570)
    (by decide +kernel) inputsPair.property (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 0 2 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  exact (DualInput.spec (b := 0) (q := 2) (a := 4703) (c := 9754) (t := 49152) (z := 26925579006572934854001402008640944036836582326459448063047762496570)
    (by decide +kernel) inputsPair.property (by decide +kernel)).2

def radLit : ℕ :=
  (powerRun 26994358194420804570695283724785034165515957005210230358172909547341 17 6442
    64729523428254327446275176037194940653541920485947097143996396479020).1 <<< (lanes * 89197)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem radLit_eq : radLit = radialInput 0 2 40 := by
  unfold radialInput radialSeries radLit
  have h1 : radialLength 0 2 40 = 6442 := by decide +kernel
  have h2 : firstRadial 0 2 40 = 89197 := by decide +kernel
  have h3 : radialRatio 0 2 = 26994358194420804570695283724785034165515957005210230358172909547341 := by decide +kernel
  have h4 : radialStart 0 2 40 = 64729523428254327446275176037194940653541920485947097143996396479020 := by decide +kernel
  rw [h1, h2, h3, h4]
  rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rad : {v : ℕ // v = radLit} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def corr0 : {v : ℕ // v = priceCorr (pairCorr rad.val (fam.raw 0))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def corr1 : {v : ℕ // v = priceCorr (pairCorr rad.val (fam.raw 1))} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

def corrFun (k : ℕ) : ℕ := if k = 0 then corr0.val else corr1.val

theorem corrFun_eq : ∀ k ≤ fam.channels, corrFun k = priceCorr (pairCorr (radialInput 0 2 40) (fam.raw k)) := by
  intro k hk
  have hk' : k ≤ 1 := hk
  interval_cases k
  · exact corr0.property.trans (by rw [rad.property, radLit_eq])
  · exact corr1.property.trans (by rw [rad.property, radLit_eq])

end
end Outer186OrderTwo.Row2
