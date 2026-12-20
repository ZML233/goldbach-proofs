import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Basic
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.HighGap
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.HighCount

namespace BuchstabSwitchingK2.FiniteSlabs
namespace K2Combined

set_option maxRecDepth 16384 in
theorem scan18_30 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c30] 315 TrajT1Hi.g_315 TrajT1Hi.c_315 [(315, 30)] = true := by
  decide +kernel

theorem check18_30 : CellOK chunk18 Chunk18Internal.c30 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g315 High.c315 scan18_30
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_31 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c31] 322 TrajT1Hi.g_322 TrajT1Hi.c_322 [(322, 31)] = true := by
  decide +kernel

theorem check18_31 : CellOK chunk18 Chunk18Internal.c31 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g322 High.c322 scan18_31
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_32 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c32] 329 TrajT1Hi.g_329 TrajT1Hi.c_329 [(329, 32)] = true := by
  decide +kernel

theorem check18_32 : CellOK chunk18 Chunk18Internal.c32 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g329 High.c329 scan18_32
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_33 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c33] 337 TrajT1Hi.g_337 TrajT1Hi.c_337 [(337, 33)] = true := by
  decide +kernel

theorem check18_33 : CellOK chunk18 Chunk18Internal.c33 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g337 High.c337 scan18_33
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_34 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c34] 344 TrajT1Hi.g_344 TrajT1Hi.c_344 [(344, 34)] = true := by
  decide +kernel

theorem check18_34 : CellOK chunk18 Chunk18Internal.c34 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g344 High.c344 scan18_34
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_35 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c35] 348 TrajT1Hi.g_348 TrajT1Hi.c_348 [(348, 35)] = true := by
  decide +kernel

theorem check18_35 : CellOK chunk18 Chunk18Internal.c35 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g348 High.c348 scan18_35
    (by decide) (by decide)

end K2Combined
end BuchstabSwitchingK2.FiniteSlabs
