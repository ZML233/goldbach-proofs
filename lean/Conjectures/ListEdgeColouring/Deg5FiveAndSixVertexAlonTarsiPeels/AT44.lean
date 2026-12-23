import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.AT44Page15
namespace D5PeelAT
open Finset MvPolynomial

theorem coeff44 : (poly u6 v6).coeff (alpha e44) = (-2 : ℤ) := by
  rw [poly_eq_list u6 v6 tail44_00 (by decide +kernel) (by decide +kernel),walk_correct]
  exact stateCount44_155
theorem cert44 : (poly u6 v6).coeff (alpha e44)≠0 :=
  coeff44 ▸ (by decide : (-2:ℤ)≠0)

end D5PeelAT
