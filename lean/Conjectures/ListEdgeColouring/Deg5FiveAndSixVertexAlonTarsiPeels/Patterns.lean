import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.LocalAT
import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.ATDefs

namespace D5Peel
open D5PeelAT

def cap35 : Fin 5 → ℕ := ![3, 5, 5, 5, 5]

theorem col35 (nz : (poly u5 v5).coeff (D5PeelAT.alpha e35) ≠ 0) : Colourable u5 v5 e35 := by
  apply color_of_cert _ _ _ _ nz
  change (D5Peel.alpha e35).sum (fun _ a => a) = _
  rw [Finsupp.sum_fintype]
  · change (∑ i, e35 i) = (Pairs u5 v5).card
    decide +kernel
  · intro; rfl

theorem margin35 : ∀ i, e35 i+cap35 (u5 i)+cap35 (v5 i) <
    6+deg u5 v5 (u5 i)+deg u5 v5 (v5 i) := by decide +kernel

def cap43 : Fin 5 → ℕ := ![4, 5, 5, 5, 3]

theorem col43 (nz : (poly u5 v5).coeff (D5PeelAT.alpha e43) ≠ 0) : Colourable u5 v5 e43 := by
  apply color_of_cert _ _ _ _ nz
  change (D5Peel.alpha e43).sum (fun _ a => a) = _
  rw [Finsupp.sum_fintype]
  · change (∑ i, e43 i) = (Pairs u5 v5).card
    decide +kernel
  · intro; rfl

theorem margin43 : ∀ i, e43 i+cap43 (u5 i)+cap43 (v5 i) <
    6+deg u5 v5 (u5 i)+deg u5 v5 (v5 i) := by decide +kernel

def cap44 : Fin 6 → ℕ := ![5, 5, 4, 5, 4, 5]

theorem col44 (nz : (poly u6 v6).coeff (D5PeelAT.alpha e44) ≠ 0) : Colourable u6 v6 e44 := by
  apply color_of_cert _ _ _ _ nz
  change (D5Peel.alpha e44).sum (fun _ a => a) = _
  rw [Finsupp.sum_fintype]
  · change (∑ i, e44 i) = (Pairs u6 v6).card
    decide +kernel
  · intro; rfl

theorem margin44 : ∀ i, e44 i+cap44 (u6 i)+cap44 (v6 i) <
    6+deg u6 v6 (u6 i)+deg u6 v6 (v6 i) := by decide +kernel

theorem each5 : ∀ i j,s(u5 i,v5 i)=s(u5 j,v5 j)→i=j := by decide +kernel

theorem each6 : ∀ i j,s(u6 i,v6 i)=s(u6 j,v6 j)→i=j := by decide +kernel

end D5Peel
