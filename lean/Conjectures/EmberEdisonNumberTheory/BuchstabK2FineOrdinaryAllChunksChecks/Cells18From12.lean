import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Basic
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.HighGap
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.HighCount

namespace BuchstabSwitchingK2.FiniteSlabs
namespace K2Combined

set_option maxRecDepth 16384 in
theorem scan18_12 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c12] 210 TrajT1Hi.g_210 TrajT1Hi.c_210 [(210, 12)] = true := by
  decide +kernel

theorem check18_12 : CellOK chunk18 Chunk18Internal.c12 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g210 High.c210 scan18_12
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_13 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c13] 215 TrajT1Hi.g_215 TrajT1Hi.c_215 [(215, 13)] = true := by
  decide +kernel

theorem check18_13 : CellOK chunk18 Chunk18Internal.c13 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g215 High.c215 scan18_13
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_14 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c14] 220 TrajT1Hi.g_220 TrajT1Hi.c_220 [(220, 14)] = true := by
  decide +kernel

theorem check18_14 : CellOK chunk18 Chunk18Internal.c14 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g220 High.c220 scan18_14
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_15 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c15] 225 TrajT1Hi.g_225 TrajT1Hi.c_225 [(225, 15)] = true := by
  decide +kernel

theorem check18_15 : CellOK chunk18 Chunk18Internal.c15 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g225 High.c225 scan18_15
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_16 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c16] 230 TrajT1Hi.g_230 TrajT1Hi.c_230 [(230, 16)] = true := by
  decide +kernel

theorem check18_16 : CellOK chunk18 Chunk18Internal.c16 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g230 High.c230 scan18_16
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_17 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c17] 235 TrajT1Hi.g_235 TrajT1Hi.c_235 [(235, 17)] = true := by
  decide +kernel

theorem check18_17 : CellOK chunk18 Chunk18Internal.c17 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g235 High.c235 scan18_17
    (by decide) (by decide)

end K2Combined
end BuchstabSwitchingK2.FiniteSlabs
