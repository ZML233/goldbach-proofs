import Conjectures.TwinPrimes.OddtwinSpectralGridCertificate.Rows2400
import Conjectures.TwinPrimes.OddtwinSpectralGridCertificate.Rows2632
import Conjectures.TwinPrimes.OddtwinSpectralGridCertificate.Rows2784
import Conjectures.TwinPrimes.OddtwinSpectralGridCertificate.Rows2912
import Conjectures.TwinPrimes.OddtwinSpectralGridCertificate.Rows3028
import Conjectures.TwinPrimes.OddtwinSpectralGridCertificate.Rows3136
import Conjectures.TwinPrimes.OddtwinSpectralGridCertificate.Rows3236
import Conjectures.TwinPrimes.OddtwinSpectralGridCertificate.Rows3332

namespace TwinLog7
set_option maxRecDepth 16000 in
private theorem glueAll (f : ℕ → ℕ)
    (v2400 : acc f 2400 232 = 47127886237291217351)
    (v2632 : acc f 2632 152 = 49573881796795561653)
    (v2784 : acc f 2784 128 = 35180799539986253221)
    (v2912 : acc f 2912 116 = 47923611960450366619)
    (v3028 : acc f 3028 108 = 146474324809131423139)
    (v3136 : acc f 3136 100 = 54045877570633684196)
    (v3236 : acc f 3236 96 = 3503508943482478700)
    (v3332 : acc f 3332 88 = 0)
    : acc f 2400 1020 = 383829890857770984879 := by
  have h := (combine (combine (combine v2400 v2632) (combine v2784 v2912)) (combine (combine v3028 v3136) (combine v3236 v3332)))
  exact h

theorem computed : acc (row 7 14076 7910385155999628) 2400 1020 = 383829890857770984879 :=
  glueAll (row 7 14076 7910385155999628) rows2400 rows2632 rows2784 rows2912 rows3028 rows3136 rows3236 rows3332
end TwinLog7
