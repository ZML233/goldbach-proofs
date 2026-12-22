import Conjectures.TriangleLogSaving.J05.Basis
namespace JFive
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
theorem atom_checked : check 891 checkAtom = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
theorem inv_checked : check 179 invCheck = true := by decide +kernel

set_option maxRecDepth 50000 in
theorem period_checked : check 4 periodB = true := by decide +kernel
end JFive
