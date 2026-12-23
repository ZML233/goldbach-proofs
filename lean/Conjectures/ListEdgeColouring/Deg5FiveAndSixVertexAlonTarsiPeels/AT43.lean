import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.ATWalk
namespace D5PeelAT
open Finset MvPolynomial
def factors43 : List (Edge 8) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(1,6),(2,4),(2,5),(2,7),(3,4),(3,5),(3,6),(4,5),(4,7),(5,6),(5,7),(6,7)]
theorem pairSet43 : pairs u5 v5=factors43.toFinset := by decide +kernel
theorem factorNodup43 : factors43.Nodup := by decide +kernel

theorem count43 : walk factors43 e43 = (2 : ℤ) := by decide +kernel
theorem coeff43 : (poly u5 v5).coeff (alpha e43) = (2 : ℤ) := by
  rw [poly_eq_list u5 v5 factors43 pairSet43 factorNodup43,walk_correct,count43]
theorem cert43 : (poly u5 v5).coeff (alpha e43) ≠ 0 :=
  coeff43 ▸ (by decide : (2 : ℤ)≠0)
end D5PeelAT
