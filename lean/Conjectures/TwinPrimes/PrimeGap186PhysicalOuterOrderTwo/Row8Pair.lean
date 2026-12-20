import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.FastProfile

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse PackedNat

namespace Outer186OrderTwo.Row8
noncomputable section

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def inputsPair : {v : ℕ // v = DualInput.pair 22247 24271 49152 26951923624774659007792663864188465100202029602862955679252613275604} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def fam := DualInput.use 22247 inputsPair.val

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem eqFam : fam = lowFamily 0 8 :=
  (DualInput.spec (b := 0) (q := 8) (a := 22247) (c := 24271) (t := 49152) (z := 26951923624774659007792663864188465100202029602862955679252613275604)
    (by decide +kernel) inputsPair.property (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 0 8 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  exact (DualInput.spec (b := 0) (q := 8) (a := 22247) (c := 24271) (t := 49152) (z := 26951923624774659007792663864188465100202029602862955679252613275604)
    (by decide +kernel) inputsPair.property (by decide +kernel)).2

def radLit : ℕ :=
  (powerRun 26967972097824014969160377605070261762250745710190622180740129220384 17 6442
    2488345534096624743504494413021925565301041281712687385810418621508777).1 <<< (lanes * 89197)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem radLit_eq : radLit = radialInput 0 8 40 := by
  unfold radialInput radialSeries radLit
  have h1 : radialLength 0 8 40 = 6442 := by decide +kernel
  have h2 : firstRadial 0 8 40 = 89197 := by decide +kernel
  have h3 : radialRatio 0 8 = 26967972097824014969160377605070261762250745710190622180740129220384 := by decide +kernel
  have h4 : radialStart 0 8 40 = 2488345534096624743504494413021925565301041281712687385810418621508777 := by decide +kernel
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

theorem corrFun_eq : ∀ k ≤ fam.channels, corrFun k = priceCorr (pairCorr (radialInput 0 8 40) (fam.raw k)) := by
  intro k hk
  have hk' : k ≤ 1 := hk
  interval_cases k
  · exact corr0.property.trans (by rw [rad.property, radLit_eq])
  · exact corr1.property.trans (by rw [rad.property, radLit_eq])

end
end Outer186OrderTwo.Row8
