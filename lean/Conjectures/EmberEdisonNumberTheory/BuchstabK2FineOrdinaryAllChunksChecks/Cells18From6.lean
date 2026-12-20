import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Basic
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.HighGap
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.HighCount

namespace BuchstabSwitchingK2.FiniteSlabs
namespace K2Combined

set_option maxRecDepth 16384 in
theorem scan18_6 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c6] 187 TrajT1Hi.g_187 TrajT1Hi.c_187 [(187, 6)] = true := by
  decide +kernel

theorem check18_6 : CellOK chunk18 Chunk18Internal.c6 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g187 High.c187 scan18_6
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_7 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c7] 191 TrajT1Hi.g_191 TrajT1Hi.c_191 [(191, 7)] = true := by
  decide +kernel

theorem check18_7 : CellOK chunk18 Chunk18Internal.c7 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g191 High.c191 scan18_7
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_8 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c8] 194 TrajT1Hi.g_194 TrajT1Hi.c_194 [(194, 8)] = true := by
  decide +kernel

theorem check18_8 : CellOK chunk18 Chunk18Internal.c8 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g194 High.c194 scan18_8
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_9 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c9] 197 TrajT1Hi.g_197 TrajT1Hi.c_197 [(197, 9)] = true := by
  decide +kernel

theorem check18_9 : CellOK chunk18 Chunk18Internal.c9 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g197 High.c197 scan18_9
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_10 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c10] 201 TrajT1Hi.g_201 TrajT1Hi.c_201 [(201, 10)] = true := by
  decide +kernel

theorem check18_10 : CellOK chunk18 Chunk18Internal.c10 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g201 High.c201 scan18_10
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan18_11 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab
    1 1962 WeightMode.linear [Chunk18Internal.c11] 204 TrajT1Hi.g_204 TrajT1Hi.c_204 [(204, 11)] = true := by
  decide +kernel

theorem check18_11 : CellOK chunk18 Chunk18Internal.c11 :=
  fromCheckpoint chunk18 noPruned_ch18 High.g204 High.c204 scan18_11
    (by decide) (by decide)

end K2Combined
end BuchstabSwitchingK2.FiniteSlabs
