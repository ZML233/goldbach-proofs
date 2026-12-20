import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells384Through399
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells400Through415
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells416Through431
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells432Through447
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells448Through463
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells464Through479
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells480Through495

/-
SPDX-License-Identifier: Apache-2.0
Goldbach assembly of the Landau certificates of CGandGameEngineLearner.
Source: https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/tree/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau
-/
private theorem join416 :
    Landau.recursiveCertificateDataRange 1200 300 160 384 32 = ⟨22435074565018, 12214530461119, 14895956363753, 32⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 16 16).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 384 16) (Landau.recursiveCertificateDataRange 1200 300 160 400 16) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells384Through399, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells400Through415] <;> rfl

private theorem join432 :
    Landau.recursiveCertificateDataRange 1200 300 160 384 48 = ⟨33289220790110, 18455516432082, 23342194664714, 48⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 32 16).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 384 32) (Landau.recursiveCertificateDataRange 1200 300 160 416 16) = _
  rw [join416, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells416Through431] <;> rfl

private theorem join448 :
    Landau.recursiveCertificateDataRange 1200 300 160 384 64 = ⟨43880744006277, 24779882913631, 32536614744642, 64⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 48 16).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 384 48) (Landau.recursiveCertificateDataRange 1200 300 160 432 16) = _
  rw [join432, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells432Through447] <;> rfl

private theorem join464 :
    Landau.recursiveCertificateDataRange 1200 300 160 384 80 = ⟨54205360687309, 31194560815423, 42550427205320, 80⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 64 16).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 384 64) (Landau.recursiveCertificateDataRange 1200 300 160 448 16) = _
  rw [join448, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells448Through463] <;> rfl

private theorem join480 :
    Landau.recursiveCertificateDataRange 1200 300 160 384 96 = ⟨64245794954186, 37695512828868, 53461520300129, 96⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 80 16).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 384 80) (Landau.recursiveCertificateDataRange 1200 300 160 464 16) = _
  rw [join464, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells464Through479] <;> rfl

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells384Through495 :
    Landau.recursiveCertificateDataRange 1200 300 160 384 112 = ⟨73992795313784, 44287442714549, 65356862093415, 112⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 96 16).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 384 96) (Landau.recursiveCertificateDataRange 1200 300 160 480 16) = _
  rw [join480, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells480Through495] <;> rfl
