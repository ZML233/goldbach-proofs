import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.FastProfile

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse PackedNat

namespace Outer186OrderTwo.Row1
noncomputable section

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def inputsPair : {v : ℕ // v = DualInput.pair 3497 4704 49152 26919855324033127134439199557631013364432928785038131643842424894721} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def fam := DualInput.use 3497 inputsPair.val

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem eqFam : fam = lowFamily 0 1 :=
  (DualInput.spec (b := 0) (q := 1) (a := 3497) (c := 4704) (t := 49152) (z := 26919855324033127134439199557631013364432928785038131643842424894721)
    (by decide +kernel) inputsPair.property (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 0 1 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  exact (DualInput.spec (b := 0) (q := 1) (a := 3497) (c := 4704) (t := 49152) (z := 26919855324033127134439199557631013364432928785038131643842424894721)
    (by decide +kernel) inputsPair.property (by decide +kernel)).2

def radLit : ℕ :=
  (powerRun 27000097717713590736025665299762631489006057636727816621473727139414 17 2032
    28900446585233085277491219015308477239240874565351594174634687007070).1 <<< (lanes * 93607)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem radLit_eq : radLit = radialInput 0 1 40 := by
  unfold radialInput radialSeries radLit
  have h1 : radialLength 0 1 40 = 2032 := by decide +kernel
  have h2 : firstRadial 0 1 40 = 93607 := by decide +kernel
  have h3 : radialRatio 0 1 = 27000097717713590736025665299762631489006057636727816621473727139414 := by decide +kernel
  have h4 : radialStart 0 1 40 = 28900446585233085277491219015308477239240874565351594174634687007070 := by decide +kernel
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

theorem corrFun_eq : ∀ k ≤ fam.channels, corrFun k = priceCorr (pairCorr (radialInput 0 1 40) (fam.raw k)) := by
  intro k hk
  have hk' : k ≤ 1 := hk
  interval_cases k
  · exact corr0.property.trans (by rw [rad.property, radLit_eq])
  · exact corr1.property.trans (by rw [rad.property, radLit_eq])

end
end Outer186OrderTwo.Row1
