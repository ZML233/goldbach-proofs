import Conjectures.TwinPrimes.OddtwinElementaryGridCertificate.Rows2400
import Conjectures.TwinPrimes.OddtwinElementaryGridCertificate.Rows2632
import Conjectures.TwinPrimes.OddtwinElementaryGridCertificate.Rows2784
import Conjectures.TwinPrimes.OddtwinElementaryGridCertificate.Rows2912
import Conjectures.TwinPrimes.OddtwinElementaryGridCertificate.Rows3028
import Conjectures.TwinPrimes.OddtwinElementaryGridCertificate.Rows3136
import Conjectures.TwinPrimes.OddtwinElementaryGridCertificate.Rows3236
import Conjectures.TwinPrimes.OddtwinElementaryGridCertificate.Rows3332

namespace TwinLog6
set_option maxRecDepth 16000 in
private theorem glueAll (f : ℕ → ℕ)
    (v2400 : acc f 2400 232 = 127870715884023398080)
    (v2632 : acc f 2632 152 = 225048347504742163486)
    (v2784 : acc f 2784 128 = 180059343006865093940)
    (v2912 : acc f 2912 116 = 120679703045549544605)
    (v3028 : acc f 3028 108 = 65370665571514407611)
    (v3136 : acc f 3136 100 = 210561062336436164470)
    (v3236 : acc f 3236 96 = 512866444191047993875)
    (v3332 : acc f 3332 88 = 205164645408683638932)
    : acc f 2400 1020 = 1647620926948862404999 := by
  have h := (combine (combine (combine v2400 v2632) (combine v2784 v2912)) (combine (combine v3028 v3136) (combine v3236 v3332)))
  exact h

theorem computed : acc (row 6 15408 9495114000000000) 2400 1020 = 1647620926948862404999 :=
  glueAll (row 6 15408 9495114000000000) rows2400 rows2632 rows2784 rows2912 rows3028 rows3136 rows3236 rows3332
end TwinLog6
