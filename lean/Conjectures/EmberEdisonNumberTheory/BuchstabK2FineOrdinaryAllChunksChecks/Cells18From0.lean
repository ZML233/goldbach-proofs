import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Basic
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.HighGap
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.HighCount

namespace BuchstabSwitchingK2.FiniteSlabs
namespace K2Combined

set_option maxRecDepth 16384 in
theorem scan18_0 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c0] 166 TrajT1Hi.g_166 TrajT1Hi.c_166 [(166, 0)] = true := by
  decide +kernel

theorem check18_0 : CellOK chunk18 Chunk18Internal.c0 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g166 High.c166 scan18_0
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_1 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c1] 170 TrajT1Hi.g_170 TrajT1Hi.c_170 [(170, 1)] = true := by
  decide +kernel

theorem check18_1 : CellOK chunk18 Chunk18Internal.c1 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g170 High.c170 scan18_1
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_2 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c2] 173 TrajT1Hi.g_173 TrajT1Hi.c_173 [(173, 2)] = true := by
  decide +kernel

theorem check18_2 : CellOK chunk18 Chunk18Internal.c2 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g173 High.c173 scan18_2
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_3 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c3] 177 TrajT1Hi.g_177 TrajT1Hi.c_177 [(177, 3)] = true := by
  decide +kernel

theorem check18_3 : CellOK chunk18 Chunk18Internal.c3 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g177 High.c177 scan18_3
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_4 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c4] 180 TrajT1Hi.g_180 TrajT1Hi.c_180 [(180, 4)] = true := by
  decide +kernel

theorem check18_4 : CellOK chunk18 Chunk18Internal.c4 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g180 High.c180 scan18_4
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_5 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c5] 184 TrajT1Hi.g_184 TrajT1Hi.c_184 [(184, 5)] = true := by
  decide +kernel

theorem check18_5 : CellOK chunk18 Chunk18Internal.c5 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g184 High.c184 scan18_5
    (by decide) (by decide)

end K2Combined
end BuchstabSwitchingK2.FiniteSlabs
