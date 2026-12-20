import Conjectures.Erdos.P114.M0496
import Conjectures.Erdos.P114.M0536
namespace EHP.Certificates
def nonicDescentCaps : ℕ → ℚ
  | 1 => 4/13
  | 2 => 1185/10000 | 3 => 192/10000 | 4 => 834/10000
  | 5 => 3258/10000 | 6 => 6070/10000 | 7 => 8196/10000
  | 9 => 1 | _ => 0
theorem nonic_descent_variance_lt_two :
    variancePolynomialMajorant (fun i : Fin 7 => nonicDescentCaps (i.val+1))
      SignedVariance.terms9 < 2 := by
  decide +kernel
abbrev NonicDescentHeight := NonicGridHeight nonicDescentCaps (4/13) 512
end EHP.Certificates
