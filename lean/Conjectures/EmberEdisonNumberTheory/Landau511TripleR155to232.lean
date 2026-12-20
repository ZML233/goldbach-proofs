import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.Bridge
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S0
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S1
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S2
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S3
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S4
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S5
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S6
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S7
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S8
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S9
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S10
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S11
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S12
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S13
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S14
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S15
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S16
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S17
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S18
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S19

theorem Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232 :
    (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 154 8 = 20373498256) ∧
  (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 162 8 = 21731623218) ∧
  (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 170 8 = 23021597786) ∧
  (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 178 8 = 24247099498) ∧
  (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 186 8 = 25411313317) ∧
  (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 194 8 = 26517708768) ∧
  (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 202 8 = 27569347803) ∧
  (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 210 8 = 28569423614) ∧
  (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 218 8 = 29520730154) ∧
  (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 226 6 = 22737094874) := by
  have h_0 : Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 154 8 = 20373498256 :=
    Landau511TripleR155to232Bridge.join_fast 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 154 4 4 10012580349 10360917907 20373498256 Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S0.val Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S1.val rfl
  have h_1 : Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 162 8 = 21731623218 :=
    Landau511TripleR155to232Bridge.join_fast 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 162 4 4 10700358534 11031264684 21731623218 Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S2.val Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S3.val rfl
  have h_2 : Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 170 8 = 23021597786 :=
    Landau511TripleR155to232Bridge.join_fast 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 170 4 4 11353645190 11667952596 23021597786 Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S4.val Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S5.val rfl
  have h_3 : Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 178 8 = 24247099498 :=
    Landau511TripleR155to232Bridge.join_fast 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 178 4 4 11974275999 12272823499 24247099498 Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S6.val Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S7.val rfl
  have h_4 : Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 186 8 = 25411313317 :=
    Landau511TripleR155to232Bridge.join_fast 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 186 4 4 12563832626 12847480691 25411313317 Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S8.val Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S9.val rfl
  have h_5 : Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 194 8 = 26517708768 :=
    Landau511TripleR155to232Bridge.join_fast 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 194 4 4 13124059690 13393649078 26517708768 Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S10.val Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S11.val rfl
  have h_6 : Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 202 8 = 27569347803 :=
    Landau511TripleR155to232Bridge.join_fast 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 202 4 4 13656519747 13912828056 27569347803 Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S12.val Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S13.val rfl
  have h_7 : Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 210 8 = 28569423614 :=
    Landau511TripleR155to232Bridge.join_fast 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 210 4 4 14162818684 14406604930 28569423614 Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S14.val Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S15.val rfl
  have h_8 : Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 218 8 = 29520730154 :=
    Landau511TripleR155to232Bridge.join_fast 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 218 4 4 14644381811 14876348343 29520730154 Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S16.val Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S17.val rfl
  have h_9 : Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 226 6 = 22737094874 :=
    Landau511TripleR155to232Bridge.join_fast 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 226 3 3 11306071243 11431023631 22737094874 Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S18.val Conjectures.EmberEdisonNumberTheory.Landau511TripleR155to232.S19.val rfl
  exact ⟨h_0, h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9⟩
