import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.Bridge
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S0
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S1
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S2
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S3
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S4
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S5
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S6
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S7
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S8
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S9
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S10
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S11
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S12
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S13
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S14
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S15
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S16
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S17
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S18
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S19
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S20
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S21
import Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S22

theorem Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299 :
    (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 232 6 = 23227784978) ∧
  (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 238 6 = 23697897205) ∧
  (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 244 6 = 24093520050) ∧
  (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 250 6 = 24488219634) ∧
  (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 256 6 = 24913320308) ∧
  (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 262 6 = 25317879130) ∧
  (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 268 6 = 25647725118) ∧
  (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 274 6 = 25953133456) ∧
  (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 280 6 = 26235412794) ∧
  (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 286 6 = 26495498519) ∧
  (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 292 6 = 26734268450) ∧
  (Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 298 1 = 4477474705) := by
  have h_0 : Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 232 6 = 23227784978 :=
    Landau511TripleR233to299Bridge.join_fast 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 232 3 3 11553682045 11674102933 23227784978 Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S0.val Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S1.val rfl
  have h_1 : Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 238 6 = 23697897205 :=
    Landau511TripleR233to299Bridge.join_fast 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 238 3 3 11792334395 11905562810 23697897205 Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S2.val Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S3.val rfl
  have h_2 : Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 244 6 = 24093520050 :=
    Landau511TripleR233to299Bridge.join_fast 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 244 3 3 11999390882 12094129168 24093520050 Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S4.val Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S5.val rfl
  have h_3 : Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 250 6 = 24488219634 :=
    Landau511TripleR233to299Bridge.join_fast 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 250 3 3 12192796681 12295422953 24488219634 Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S6.val Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S7.val rfl
  have h_4 : Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 256 6 = 24913320308 :=
    Landau511TripleR233to299Bridge.join_fast 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 256 3 3 12401733241 12511587067 24913320308 Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S8.val Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S9.val rfl
  have h_5 : Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 262 6 = 25317879130 :=
    Landau511TripleR233to299Bridge.join_fast 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 262 3 3 12616043266 12701835864 25317879130 Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S10.val Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S11.val rfl
  have h_6 : Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 268 6 = 25647725118 :=
    Landau511TripleR233to299Bridge.join_fast 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 268 3 3 12784202768 12863522350 25647725118 Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S12.val Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S13.val rfl
  have h_7 : Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 274 6 = 25953133456 :=
    Landau511TripleR233to299Bridge.join_fast 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 274 3 3 12939858871 13013274585 25953133456 Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S14.val Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S15.val rfl
  have h_8 : Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 280 6 = 26235412794 :=
    Landau511TripleR233to299Bridge.join_fast 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 280 3 3 13083829812 13151582982 26235412794 Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S16.val Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S17.val rfl
  have h_9 : Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 286 6 = 26495498519 :=
    Landau511TripleR233to299Bridge.join_fast 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 286 3 3 13216590704 13278907815 26495498519 Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S18.val Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S19.val rfl
  have h_10 : Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 292 6 = 26734268450 :=
    Landau511TripleR233to299Bridge.join_fast 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 292 3 3 13338587435 13395681015 26734268450 Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S20.val Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S21.val rfl
  have h_11 : Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 298 1 = 4477474705 :=
    Landau511TripleR233to299Bridge.single_fast 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 298 1 4477474705 Conjectures.EmberEdisonNumberTheory.Landau511TripleR233to299.S22.val
  exact ⟨h_0, h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11⟩
