import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.Arithmetic

namespace L2c07.Pack

set_option maxRecDepth 40000 in
set_option maxHeartbeats 40000000 in
theorem high12 : (comps 5 12).all (fun v => coeff v == 0) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 40000000 in
theorem high13 : (comps 5 13).all (fun v => coeff v == 0) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 40000000 in
theorem high14 : (comps 5 14).all (fun v => coeff v == 0) = true := by decide +kernel

end L2c07.Pack
