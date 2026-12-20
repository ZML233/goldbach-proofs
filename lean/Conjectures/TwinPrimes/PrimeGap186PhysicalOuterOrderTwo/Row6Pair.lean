import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.FastProfile

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse PackedNat

namespace Outer186OrderTwo.Row6
noncomputable section

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def inputsPair : {v : ℕ // v = DualInput.pair 16854 20226 49152 26950491189901335549046833735682125504995518903771508741645630785534} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def fam := DualInput.use 16854 inputsPair.val

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem eqFam : fam = lowFamily 0 6 :=
  (DualInput.spec (b := 0) (q := 6) (a := 16854) (c := 20226) (t := 49152) (z := 26950491189901335549046833735682125504995518903771508741645630785534)
    (by decide +kernel) inputsPair.property (by decide +kernel)).1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 0 6 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  exact (DualInput.spec (b := 0) (q := 6) (a := 16854) (c := 20226) (t := 49152) (z := 26950491189901335549046833735682125504995518903771508741645630785534)
    (by decide +kernel) inputsPair.property (by decide +kernel)).2

def radLit : ℕ :=
  (powerRun 26969405461818145516766272291097026498073479835095263613469567780070 17 6442
    1350828240699753657637730474438314840421210251191042193652991397893317).1 <<< (lanes * 89197)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem radLit_eq : radLit = radialInput 0 6 40 := by
  unfold radialInput radialSeries radLit
  have h1 : radialLength 0 6 40 = 6442 := by decide +kernel
  have h2 : firstRadial 0 6 40 = 89197 := by decide +kernel
  have h3 : radialRatio 0 6 = 26969405461818145516766272291097026498073479835095263613469567780070 := by decide +kernel
  have h4 : radialStart 0 6 40 = 1350828240699753657637730474438314840421210251191042193652991397893317 := by decide +kernel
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

theorem corrFun_eq : ∀ k ≤ fam.channels, corrFun k = priceCorr (pairCorr (radialInput 0 6 40) (fam.raw k)) := by
  intro k hk
  have hk' : k ≤ 1 := hk
  interval_cases k
  · exact corr0.property.trans (by rw [rad.property, radLit_eq])
  · exact corr1.property.trans (by rw [rad.property, radLit_eq])

end
end Outer186OrderTwo.Row6
