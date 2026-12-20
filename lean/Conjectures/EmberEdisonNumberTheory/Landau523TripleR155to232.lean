import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.Bridge
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S0
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S1
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S2
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S3
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S4
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S5
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S6
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S7
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S8
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S9
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S10
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S11
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S12
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S13
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S14
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S15
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S16
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S17
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S18
import Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S19

theorem Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232 :
    (Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 154 8 = 21659464757) ∧
  (Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 162 8 = 23113297338) ∧
  (Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 170 8 = 24491919972) ∧
  (Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 178 8 = 25799477241) ∧
  (Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 186 8 = 27039630123) ∧
  (Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 194 8 = 28216263951) ∧
  (Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 202 8 = 29332843947) ∧
  (Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 210 8 = 30392945671) ∧
  (Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 218 8 = 31399748232) ∧
  (Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 226 6 = 24180276851) := by
  have h_0 : Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 154 8 = 21659464757 :=
    Landau523TripleR155to232Bridge.join_fast 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 154 4 4 10643181559 11016283198 21659464757 Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S0.val Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S1.val rfl
  have h_1 : Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 162 8 = 23113297338 :=
    Landau523TripleR155to232Bridge.join_fast 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 162 4 4 11379756840 11733540498 23113297338 Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S2.val Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S3.val rfl
  have h_2 : Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 170 8 = 24491919972 :=
    Landau523TripleR155to232Bridge.join_fast 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 170 4 4 12078170398 12413749574 24491919972 Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S4.val Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S5.val rfl
  have h_3 : Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 178 8 = 25799477241 :=
    Landau523TripleR155to232Bridge.join_fast 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 178 4 4 12740574599 13058902642 25799477241 Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S6.val Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S7.val rfl
  have h_4 : Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 186 8 = 27039630123 :=
    Landau523TripleR155to232Bridge.join_fast 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 186 4 4 13368836245 13670793878 27039630123 Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S8.val Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S9.val rfl
  have h_5 : Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 194 8 = 28216263951 :=
    Landau523TripleR155to232Bridge.join_fast 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 194 4 4 13964870788 14251393163 28216263951 Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S10.val Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S11.val rfl
  have h_6 : Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 202 8 = 29332843947 :=
    Landau523TripleR155to232Bridge.join_fast 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 202 4 4 14530451420 14802392527 29332843947 Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S12.val Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S13.val rfl
  have h_7 : Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 210 8 = 30392945671 :=
    Landau523TripleR155to232Bridge.join_fast 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 210 4 4 15067356209 15325589462 30392945671 Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S14.val Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S15.val rfl
  have h_8 : Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 218 8 = 31399748232 :=
    Landau523TripleR155to232Bridge.join_fast 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 218 4 4 15577221451 15822526781 31399748232 Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S16.val Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S17.val rfl
  have h_9 : Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 226 6 = 24180276851 :=
    Landau523TripleR155to232Bridge.join_fast 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 226 3 3 12024154791 12156122060 24180276851 Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S18.val Conjectures.EmberEdisonNumberTheory.Landau523TripleR155to232.S19.val rfl
  exact ⟨h_0, h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9⟩
