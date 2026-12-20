import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.Bridge
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S0
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S1
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S2
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S3
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S4
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S5
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S6
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S7
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S8
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S9
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S10
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S11
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S12
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S13
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S14
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S15
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S16
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S17
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S18
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S19

theorem Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232 :
    (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 154 8 = 20288144683) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 162 8 = 21636369451) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 170 8 = 22917181449) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 178 8 = 24134215708) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 186 8 = 25290614981) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 194 8 = 26389808603) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 202 8 = 27434808852) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 210 8 = 28428753418) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 218 8 = 29374406902) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 226 6 = 22623900199) := by
  have h_0 : Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 154 8 = 20288144683 :=
    Landau510TripleR155to232Bridge.join_fast 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 154 4 4 9971215081 10316929602 20288144683 Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S0.val Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S1.val rfl
  have h_1 : Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 162 8 = 21636369451 :=
    Landau510TripleR155to232Bridge.join_fast 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 162 4 4 10653929983 10982439468 21636369451 Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S2.val Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S3.val rfl
  have h_2 : Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 170 8 = 22917181449 :=
    Landau510TripleR155to232Bridge.join_fast 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 170 4 4 11302528255 11614653194 22917181449 Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S4.val Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S5.val rfl
  have h_3 : Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 178 8 = 24134215708 :=
    Landau510TripleR155to232Bridge.join_fast 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 178 4 4 11918839006 12215376702 24134215708 Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S6.val Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S7.val rfl
  have h_4 : Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 186 8 = 25290614981 :=
    Landau510TripleR155to232Bridge.join_fast 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 186 4 4 12504411037 12786203944 25290614981 Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S8.val Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S9.val rfl
  have h_5 : Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 194 8 = 26389808603 :=
    Landau510TripleR155to232Bridge.join_fast 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 194 4 4 13060967472 13328841131 26389808603 Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S10.val Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S11.val rfl
  have h_6 : Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 202 8 = 27434808852 :=
    Landau510TripleR155to232Bridge.join_fast 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 202 4 4 13590040866 13844767986 27434808852 Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S12.val Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S13.val rfl
  have h_7 : Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 210 8 = 28428753418 :=
    Landau510TripleR155to232Bridge.join_fast 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 210 4 4 14093214433 14335538985 28428753418 Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S14.val Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S15.val rfl
  have h_8 : Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 218 8 = 29374406902 :=
    Landau510TripleR155to232Bridge.join_fast 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 218 4 4 14571897098 14802509804 29374406902 Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S16.val Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S17.val rfl
  have h_9 : Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 226 6 = 22623900199 :=
    Landau510TripleR155to232Bridge.join_fast 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 226 3 3 11249824993 11374075206 22623900199 Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S18.val Conjectures.EmberEdisonNumberTheory.Landau510TripleR155to232.S19.val rfl
  exact ⟨h_0, h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9⟩
