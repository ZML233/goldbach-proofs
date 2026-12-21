import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.Slope

/- Algebraic transport lemmas for Kl3Mill.conn, first, second and diagWt.
Based on the rank-six calculation of the mill worker and the approved
PrimeGap186Kloosterman2Correlation.SixMatrices, adapted from FriedlanderIwaniec1985Tau3Ap58over115, Apache-2.0. -/
namespace Kl3Mill
open Matrix
variable {R : Type*} [CommRing R]

section Map
variable {S : Type*} [CommRing S]

theorem map_conn (f : R →+* S) (r s x y : R) :
    (conn r s x y).map f = conn (f r) (f s) (f x) (f y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conn]

theorem map_first (f : R →+* S) (r s a b z : R) :
    (first r s a b z).map f = first (f r) (f s) (f a) (f b) (f z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [first]

theorem map_second (f : R →+* S) (r s a b z : R) :
    (second r s a b z).map f = second (f r) (f s) (f a) (f b) (f z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [second, map_ofNat]

theorem map_diagWt (f : R →+* S) (u z : R) (i : Fin 6) :
    f (diagWt u z i) = diagWt (f u) (f z) i := by
  fin_cases i <;> simp [diagWt]

end Map

theorem diagWt_ne_zero {K : Type*} [Field K] {u z : K} (hu : u ≠ 0) (hz : z ≠ 0)
    (i : Fin 6) : diagWt u z i ≠ 0 := by
  fin_cases i <;> simp [diagWt, hu, hz]

end Kl3Mill
