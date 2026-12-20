import Conjectures.Erdos.P114.M0065
namespace EHP.Certificates
def markedMeanCap (k : ℕ) (lo hi : ℚ) : ℕ → ℚ
  | 0 => 1
  | j+1 =>
    let u := (1000/433-lo)/(k:ℚ)
    (Nat.fast_choose k (j+1):ℚ)*u^(j+1) + hi*(Nat.fast_choose k j:ℚ)*u^j
end EHP.Certificates
