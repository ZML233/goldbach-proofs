import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.Bridge
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S0
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S1
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S2
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S3
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S4
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S5
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S6
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S7
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S8
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S9
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S10
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S11
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S12
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S13
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S14
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S15
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S16
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S17
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S18
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S19
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S20
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S21
import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S22

theorem Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299 :
    (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 232 6 = 23111811768) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 238 6 = 23579403062) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 244 6 = 23975091895) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 250 6 = 24370858849) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 256 6 = 24796878334) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 262 6 = 25189445320) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 268 6 = 25517646914) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 274 6 = 25821827114) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 280 6 = 26102976846) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 286 6 = 26362026193) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 292 6 = 26599848041) ∧
  (Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 298 1 = 4454985069) := by
  have h_0 : Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 232 6 = 23111811768 :=
    Landau510TripleR233to299Bridge.join_fast 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 232 3 3 11496025623 11615786145 23111811768 Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S0.val Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S1.val rfl
  have h_1 : Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 238 6 = 23579403062 :=
    Landau510TripleR233to299Bridge.join_fast 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 238 3 3 11733343282 11846059780 23579403062 Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S2.val Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S3.val rfl
  have h_2 : Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 244 6 = 23975091895 :=
    Landau510TripleR233to299Bridge.join_fast 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 244 3 3 11940060570 12035031325 23975091895 Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S4.val Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S5.val rfl
  have h_3 : Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 250 6 = 24370858849 :=
    Landau510TripleR233to299Bridge.join_fast 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 250 3 3 12133981187 12236877662 24370858849 Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S6.val Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S7.val rfl
  have h_4 : Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 256 6 = 24796878334 :=
    Landau510TripleR233to299Bridge.join_fast 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 256 3 3 12343426521 12453451813 24796878334 Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S8.val Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S9.val rfl
  have h_5 : Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 262 6 = 25189445320 :=
    Landau510TripleR233to299Bridge.join_fast 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 262 3 3 12552155673 12637289647 25189445320 Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S10.val Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S11.val rfl
  have h_6 : Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 268 6 = 25517646914 :=
    Landau510TripleR233to299Bridge.join_fast 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 268 3 3 12719323558 12798323356 25517646914 Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S12.val Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S13.val rfl
  have h_7 : Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 274 6 = 25821827114 :=
    Landau510TripleR233to299Bridge.join_fast 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 274 3 3 12874352930 12947474184 25821827114 Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S14.val Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S15.val rfl
  have h_8 : Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 280 6 = 26102976846 :=
    Landau510TripleR233to299Bridge.join_fast 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 280 3 3 13017747093 13085229753 26102976846 Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S16.val Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S17.val rfl
  have h_9 : Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 286 6 = 26362026193 :=
    Landau510TripleR233to299Bridge.join_fast 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 286 3 3 13149978458 13212047735 26362026193 Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S18.val Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S19.val rfl
  have h_10 : Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 292 6 = 26599848041 :=
    Landau510TripleR233to299Bridge.join_fast 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 292 3 3 13271490406 13328357635 26599848041 Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S20.val Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S21.val rfl
  have h_11 : Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 298 1 = 4454985069 :=
    Landau510TripleR233to299Bridge.single_fast 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 298 1 4454985069 Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.S22.val
  exact ⟨h_0, h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11⟩
