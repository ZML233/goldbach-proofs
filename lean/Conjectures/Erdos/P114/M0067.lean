import Conjectures.Erdos.P114.M0015
namespace EHP.Certificates
def DiameterCell.covers (n : ℕ) (L K gap right : ℚ) : ℚ → List DiameterCell → Bool
  | _, [] => false
  | a, c::cs => decide (c.valid n L K gap a) &&
      (decide (right ≤ c.upper) || DiameterCell.covers n L K gap right c.upper cs)
end EHP.Certificates
