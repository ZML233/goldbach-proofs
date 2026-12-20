import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Basic
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.HighGap
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.HighCount

namespace BuchstabSwitchingK2.FiniteSlabs
namespace K2Combined

set_option maxRecDepth 16384 in
theorem scan18_24 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c24] 272 TrajT1Hi.g_272 TrajT1Hi.c_272 [(272, 24)] = true := by
  decide +kernel

theorem check18_24 : CellOK chunk18 Chunk18Internal.c24 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g272 High.c272 scan18_24
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_25 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c25] 279 TrajT1Hi.g_279 TrajT1Hi.c_279 [(279, 25)] = true := by
  decide +kernel

theorem check18_25 : CellOK chunk18 Chunk18Internal.c25 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g279 High.c279 scan18_25
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_26 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c26] 286 TrajT1Hi.g_286 TrajT1Hi.c_286 [(286, 26)] = true := by
  decide +kernel

theorem check18_26 : CellOK chunk18 Chunk18Internal.c26 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g286 High.c286 scan18_26
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_27 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c27] 293 TrajT1Hi.g_293 TrajT1Hi.c_293 [(293, 27)] = true := by
  decide +kernel

theorem check18_27 : CellOK chunk18 Chunk18Internal.c27 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g293 High.c293 scan18_27
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_28 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c28] 301 TrajT1Hi.g_301 TrajT1Hi.c_301 [(301, 28)] = true := by
  decide +kernel

theorem check18_28 : CellOK chunk18 Chunk18Internal.c28 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g301 High.c301 scan18_28
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_29 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c29] 308 TrajT1Hi.g_308 TrajT1Hi.c_308 [(308, 29)] = true := by
  decide +kernel

theorem check18_29 : CellOK chunk18 Chunk18Internal.c29 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g308 High.c308 scan18_29
    (by decide) (by decide)

end K2Combined
end BuchstabSwitchingK2.FiniteSlabs
