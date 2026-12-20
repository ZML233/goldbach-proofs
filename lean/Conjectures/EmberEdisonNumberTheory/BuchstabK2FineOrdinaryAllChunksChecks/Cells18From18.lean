import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Basic
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.HighGap
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.HighCount

namespace BuchstabSwitchingK2.FiniteSlabs
namespace K2Combined

set_option maxRecDepth 16384 in
theorem scan18_18 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c18] 241 TrajT1Hi.g_241 TrajT1Hi.c_241 [(241, 18)] = true := by
  decide +kernel

theorem check18_18 : CellOK chunk18 Chunk18Internal.c18 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g241 High.c241 scan18_18
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_19 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c19] 246 TrajT1Hi.g_246 TrajT1Hi.c_246 [(246, 19)] = true := by
  decide +kernel

theorem check18_19 : CellOK chunk18 Chunk18Internal.c19 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g246 High.c246 scan18_19
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_20 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c20] 251 TrajT1Hi.g_251 TrajT1Hi.c_251 [(251, 20)] = true := by
  decide +kernel

theorem check18_20 : CellOK chunk18 Chunk18Internal.c20 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g251 High.c251 scan18_20
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_21 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c21] 256 TrajT1Hi.g_256 TrajT1Hi.c_256 [(256, 21)] = true := by
  decide +kernel

theorem check18_21 : CellOK chunk18 Chunk18Internal.c21 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g256 High.c256 scan18_21
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_22 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c22] 261 TrajT1Hi.g_261 TrajT1Hi.c_261 [(261, 22)] = true := by
  decide +kernel

theorem check18_22 : CellOK chunk18 Chunk18Internal.c22 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g261 High.c261 scan18_22
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_23 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c23] 267 TrajT1Hi.g_267 TrajT1Hi.c_267 [(267, 23)] = true := by
  decide +kernel

theorem check18_23 : CellOK chunk18 Chunk18Internal.c23 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g267 High.c267 scan18_23
    (by decide) (by decide)

end K2Combined
end BuchstabSwitchingK2.FiniteSlabs
