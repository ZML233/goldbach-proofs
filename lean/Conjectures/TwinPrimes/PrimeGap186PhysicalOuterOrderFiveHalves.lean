import Mathlib
import Conjectures.EmberEdisonNumberTheory.PrimeGap186PhysicalIntegralInterface.PhysicalBounds
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Bounds0
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Bounds1Core
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Bounds2Proof
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Bounds3Core
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Bounds4
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Bounds5
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Bounds6Core
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Bounds7
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R39
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R40Core
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R41Core
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R42Bound
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R43Core
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R44
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R45
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R46Core
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R47Weight
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R48Bound
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R49Proof
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R50Core
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.R51Core

private theorem outerFiveHalvesChecks :
    Physical186.OuterChecks 1 PrimeGap186.outerOrderFiveHalvesBounds := by
  intro j
  fin_cases j
  · exact ⟨Outer186.R17.rootResult, Outer186.R17.faceResult⟩
  · exact ⟨Outer186.R18.rootResult, Outer186.R18.faceResult⟩
  · exact ⟨Outer186.R19.rootResult, Outer186.R19.faceResult⟩
  · exact ⟨Outer186.R20.rootResult, Outer186.R20.faceResult⟩
  · exact ⟨Outer186.R21.rootResult, Outer186.R21.faceResult⟩
  · exact ⟨Outer186.R22.rootResult, Outer186.R22.faceResult⟩
  · exact ⟨Outer186.R23.rootResult, Outer186.R23.faceResult⟩
  · exact ⟨Outer186.R24.rootResult, Outer186.R24.faceResult⟩
  · exact ⟨Outer186.R25.rootResult, Outer186.R25.faceResult⟩
  · exact ⟨Outer186.R26.rootResult, Outer186.R26.faceResult⟩
  · exact ⟨Outer186.R27.rootResult, Outer186.R27.faceResult⟩
  · exact ⟨Outer186.R28.rootResult, Outer186.R28.faceResult⟩
  · exact ⟨Outer186.R29.rootResult, Outer186.R29.faceResult⟩
  · exact ⟨Outer186.R30.rootResult, Outer186.R30.faceResult⟩
  · exact ⟨Outer186.R31.rootResult, Outer186.R31.faceResult⟩
  · exact ⟨Outer186.R32.rootResult, Outer186.R32.faceResult⟩
  · exact ⟨Outer186.R33.rootResult, Outer186.R33.faceResult⟩
  · exact ⟨Outer186.R34.rootResult, Outer186.R34.faceResult⟩
  · exact ⟨Outer186.R35.rootResult, Outer186.R35.faceResult⟩
  · exact ⟨Outer186.R36.rootResult, Outer186.R36.faceResult⟩
  · exact ⟨Outer186.R37.rootResult, Outer186.R37.faceResult⟩
  · exact ⟨Outer186.R38.rootResult, Outer186.R38.faceResult⟩
  · exact ⟨Outer186.R39.rootResult, Outer186.R39.faceResult⟩
  · exact ⟨Outer186.R40.rootResult, Outer186.R40.faceResult⟩
  · exact ⟨Outer186.R41.rootResult, Outer186.R41.faceResult⟩
  · exact ⟨Outer186.R42.rootResult, Outer186.R42.faceResult⟩
  · exact ⟨Outer186.R43.rootResult, Outer186.R43.faceResult⟩
  · exact ⟨Outer186.R44.rootResult, Outer186.R44.faceResult⟩
  · exact ⟨Outer186.R45.rootResult, Outer186.R45.faceResult⟩
  · exact ⟨Outer186.R46.rootResult, Outer186.R46.faceResult⟩
  · exact ⟨Outer186.R47.rootResult, Outer186.R47.faceResult⟩
  · exact ⟨Outer186.R48.rootResult, Outer186.R48.faceResult⟩
  · exact ⟨Outer186.R49.rootResult, Outer186.R49.faceResult⟩
  · exact ⟨Outer186.R50.rootResult, Outer186.R50.faceResult⟩
  · exact ⟨Outer186.R51.rootResult, Outer186.R51.faceResult⟩

theorem Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderFiveHalves : ((∀ j : Fin PrimeGap186.outerOrderFiveHalvesBounds.length,
    PrimeGap186.physicalSourceOuterRoot 1 j.val /
        ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      ((PrimeGap186.outerOrderFiveHalvesBounds.get j).2.1 : ℝ) / (10 : ℝ) ^ 18 ∧
    PrimeGap186.physicalSourceOuterFace 1 j.val /
        ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      ((PrimeGap186.outerOrderFiveHalvesBounds.get j).2.2.1 : ℝ) / (10 : ℝ) ^ 18)) :=
  Physical186.OuterChecks.physical outerFiveHalvesChecks (by decide)
