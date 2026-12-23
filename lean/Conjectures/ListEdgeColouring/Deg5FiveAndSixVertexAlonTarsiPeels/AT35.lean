import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.ATWalk
namespace D5PeelAT
open Finset MvPolynomial
def factors35 : List (Edge 8) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(1,6),(2,4),(2,5),(2,7),(3,4),(3,5),(3,6),(4,5),(4,7),(5,6),(5,7),(6,7)]
theorem pairSet35 : pairs u5 v5=factors35.toFinset := by decide +kernel
theorem factorNodup35 : factors35.Nodup := by decide +kernel

theorem count35 : walk factors35 e35 = (3 : ℤ) := by decide +kernel
theorem coeff35 : (poly u5 v5).coeff (alpha e35) = (3 : ℤ) := by
  rw [poly_eq_list u5 v5 factors35 pairSet35 factorNodup35,walk_correct,count35]
theorem cert35 : (poly u5 v5).coeff (alpha e35) ≠ 0 :=
  coeff35 ▸ (by decide : (3 : ℤ)≠0)
end D5PeelAT
