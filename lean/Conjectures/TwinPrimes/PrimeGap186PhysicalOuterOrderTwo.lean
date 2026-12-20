import Conjectures.EmberEdisonNumberTheory.PrimeGap186PhysicalIntegralInterface.PhysicalBounds
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row0
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row1
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row2
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row3
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row4
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row5
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row6
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row7
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row8
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row9
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row10
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row11
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row12
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row13
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row14
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row15
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row16

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

theorem Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo :
    (∀ j : Fin PrimeGap186.outerOrderTwoBounds.length,
        PrimeGap186.physicalSourceOuterRoot 0 j.val /
            ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
          ((PrimeGap186.outerOrderTwoBounds.get j).2.1 : ℝ) / (10 : ℝ) ^ 18 ∧
        PrimeGap186.physicalSourceOuterFace 0 j.val /
            ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
          ((PrimeGap186.outerOrderTwoBounds.get j).2.2.1 : ℝ) / (10 : ℝ) ^ 18) := by
  intro j
  have h := Physical186.outer_amounts (b := 0) (by decide) j.val
  have hd : (0 : ℝ) ≤ (23685317816 : ℝ) / (10 : ℝ) ^ 24 := by norm_num
  have lift : ∀ {a b : ℝ},
      (Physical186.outerAmounts 0 j.val).1 / Physical186.Imin ≤ a ∧
      (Physical186.outerAmounts 0 j.val).2 / Physical186.Imin ≤ b →
      PrimeGap186.physicalSourceOuterRoot 0 j.val / ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤ a ∧
      PrimeGap186.physicalSourceOuterFace 0 j.val / ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤ b :=
    fun ⟨h1, h2⟩ =>
      ⟨(div_le_div_of_nonneg_right h.1 hd).trans h1,
       (div_le_div_of_nonneg_right h.2 hd).trans h2⟩
  refine lift ?_
  fin_cases j
  · exact Outer186OrderTwo.Row0.result
  · exact Outer186OrderTwo.Row1.result
  · exact Outer186OrderTwo.Row2.result
  · exact Outer186OrderTwo.Row3.result
  · exact Outer186OrderTwo.Row4.result
  · exact Outer186OrderTwo.Row5.result
  · exact Outer186OrderTwo.Row6.result
  · exact Outer186OrderTwo.Row7.result
  · exact Outer186OrderTwo.Row8.result
  · exact Outer186OrderTwo.Row9.result
  · exact Outer186OrderTwo.Row10.result
  · exact Outer186OrderTwo.Row11.result
  · exact Outer186OrderTwo.Row12.result
  · exact Outer186OrderTwo.Row13.result
  · exact Outer186OrderTwo.Row14.result
  · exact Outer186OrderTwo.Row15.result
  · exact Outer186OrderTwo.Row16.result
