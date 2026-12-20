import Mathlib.Algebra.Order.Field.Rat
namespace EHP.Certificates
def stripAngleMargin (N start width : ℕ) : ℕ :=
  min (start % N) (N - start % N - width)
def stripSineLower (N d : ℕ) : ℚ :=
  let t := (d:ℚ)/N
  max (2*t) (3*t-(3*t)^3/6)
end EHP.Certificates
