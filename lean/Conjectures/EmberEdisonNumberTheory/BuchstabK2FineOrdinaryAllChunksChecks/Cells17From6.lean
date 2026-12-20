import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Basic
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.LowGap
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.LowCount

namespace BuchstabSwitchingK2.FiniteSlabs
namespace K2Combined

set_option maxRecDepth 16384 in
theorem scan17_6 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c6] 97 TrajT1Lo.g_97 TrajT1Lo.c_97 [(97, 6)] = true := by
  decide +kernel

theorem check17_6 : CellOK chunk17 Chunk17Internal.c6 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g97 Low.c97 scan17_6
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_7 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c7] 99 TrajT1Lo.g_99 TrajT1Lo.c_99 [(99, 7)] = true := by
  decide +kernel

theorem check17_7 : CellOK chunk17 Chunk17Internal.c7 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g99 Low.c99 scan17_7
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_8 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c8] 100 TrajT1Lo.g_100 TrajT1Lo.c_100 [(100, 8)] = true := by
  decide +kernel

theorem check17_8 : CellOK chunk17 Chunk17Internal.c8 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g100 Low.c100 scan17_8
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_9 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c9] 102 TrajT1Lo.g_102 TrajT1Lo.c_102 [(102, 9)] = true := by
  decide +kernel

theorem check17_9 : CellOK chunk17 Chunk17Internal.c9 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g102 Low.c102 scan17_9
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_10 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c10] 103 TrajT1Lo.g_103 TrajT1Lo.c_103 [(103, 10)] = true := by
  decide +kernel

theorem check17_10 : CellOK chunk17 Chunk17Internal.c10 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g103 Low.c103 scan17_10
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_11 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c11] 105 TrajT1Lo.g_105 TrajT1Lo.c_105 [(105, 11)] = true := by
  decide +kernel

theorem check17_11 : CellOK chunk17 Chunk17Internal.c11 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g105 Low.c105 scan17_11
    (by decide) (by decide)

end K2Combined
end BuchstabSwitchingK2.FiniteSlabs
