import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.AngleTable0
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.AngleTable1
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.AngleTable2
import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.AngleTable3

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.AngleSum
open Outer186OrderTwo.Face Outer186OrderTwo.RateCore

namespace Outer186OrderTwo.Angle
noncomputable section

def angTbl (i : ℕ) : ℕ × ℕ :=
  match i with
  | 0 => a0.val
  | 1 => a1.val
  | 2 => a2.val
  | 3 => a3.val
  | 4 => a4.val
  | 5 => a5.val
  | 6 => a6.val
  | 7 => a7.val
  | 8 => a8.val
  | 9 => a9.val
  | 10 => a10.val
  | 11 => a11.val
  | 12 => a12.val
  | 13 => a13.val
  | 14 => a14.val
  | 15 => a15.val
  | 16 => a16.val
  | 17 => a17.val
  | 18 => a18.val
  | 19 => a19.val
  | 20 => a20.val
  | 21 => a21.val
  | 22 => a22.val
  | 23 => a23.val
  | 24 => a24.val
  | 25 => a25.val
  | 26 => a26.val
  | 27 => a27.val
  | 28 => a28.val
  | 29 => a29.val
  | 30 => a30.val
  | 31 => a31.val
  | 32 => a32.val
  | 33 => a33.val
  | 34 => a34.val
  | 35 => a35.val
  | 36 => a36.val
  | 37 => a37.val
  | 38 => a38.val
  | 39 => a39.val
  | 40 => a40.val
  | 41 => a41.val
  | 42 => a42.val
  | 43 => a43.val
  | 44 => a44.val
  | 45 => a45.val
  | 46 => a46.val
  | 47 => a47.val
  | 48 => a48.val
  | 49 => a49.val
  | 50 => a50.val
  | 51 => a51.val
  | 52 => a52.val
  | _ => (0, 0)

theorem angTbl_eq : ∀ i < 53, angTbl i = quantAngle224
    (AngleSum.wide faceTbl (AngleSum.keys 0 (4 * i)) true 0 N)
    (AngleSum.wide faceTbl (AngleSum.keys 0 (4 * i)) false 0 N) := by
  intro i hi
  interval_cases i
  · exact a0.property
  · exact a1.property
  · exact a2.property
  · exact a3.property
  · exact a4.property
  · exact a5.property
  · exact a6.property
  · exact a7.property
  · exact a8.property
  · exact a9.property
  · exact a10.property
  · exact a11.property
  · exact a12.property
  · exact a13.property
  · exact a14.property
  · exact a15.property
  · exact a16.property
  · exact a17.property
  · exact a18.property
  · exact a19.property
  · exact a20.property
  · exact a21.property
  · exact a22.property
  · exact a23.property
  · exact a24.property
  · exact a25.property
  · exact a26.property
  · exact a27.property
  · exact a28.property
  · exact a29.property
  · exact a30.property
  · exact a31.property
  · exact a32.property
  · exact a33.property
  · exact a34.property
  · exact a35.property
  · exact a36.property
  · exact a37.property
  · exact a38.property
  · exact a39.property
  · exact a40.property
  · exact a41.property
  · exact a42.property
  · exact a43.property
  · exact a44.property
  · exact a45.property
  · exact a46.property
  · exact a47.property
  · exact a48.property
  · exact a49.property
  · exact a50.property
  · exact a51.property
  · exact a52.property

end
end Outer186OrderTwo.Angle
