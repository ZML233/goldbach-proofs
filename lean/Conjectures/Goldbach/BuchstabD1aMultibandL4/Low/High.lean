import Conjectures.Goldbach.BuchstabD1aMultibandL4.Low.Arithmetic

namespace L4Occ.Pack

set_option maxRecDepth 40000 in
set_option maxHeartbeats 40000000 in
theorem high12 : (comps 6 12).all (fun v => coeff v == 0) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 40000000 in
theorem high13 : (comps 6 13).all (fun v => coeff v == 0) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 40000000 in
theorem high14 : (comps 6 14).all (fun v => coeff v == 0) = true := by decide +kernel

end L4Occ.Pack
