import Conjectures.Erdos.P114.M0536
namespace EHP.Certificates
def octicDescentCaps : ℕ → ℚ
  | 1 => 227/500
  | 2 => 205047/1000000 | 3 => 71857/1000000 | 4 => 338142/1000000
  | 5 => 527692/1000000 | 6 => 798670/1000000
  | 8 => 1 | _ => 0
theorem octic_descent_variance_lt_two :
    variancePolynomialMajorant (fun i : Fin 6 => octicDescentCaps (i.val+1))
      SignedVariance.terms8 < 2 := by
  decide +kernel
end EHP.Certificates
