import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Basic
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.LowGap
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.LowCount

namespace BuchstabSwitchingK2.FiniteSlabs
namespace K2Combined

set_option maxRecDepth 16384 in
theorem scan17_12 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c12] 106 TrajT1Lo.g_106 TrajT1Lo.c_106 [(106, 12)] = true := by
  decide +kernel

theorem check17_12 : CellOK chunk17 Chunk17Internal.c12 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g106 Low.c106 scan17_12
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_13 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c13] 109 TrajT1Lo.g_109 TrajT1Lo.c_109 [(109, 13)] = true := by
  decide +kernel

theorem check17_13 : CellOK chunk17 Chunk17Internal.c13 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g109 Low.c109 scan17_13
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_14 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c14] 111 TrajT1Lo.g_111 TrajT1Lo.c_111 [(111, 14)] = true := by
  decide +kernel

theorem check17_14 : CellOK chunk17 Chunk17Internal.c14 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g111 Low.c111 scan17_14
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_15 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c15] 113 TrajT1Lo.g_113 TrajT1Lo.c_113 [(113, 15)] = true := by
  decide +kernel

theorem check17_15 : CellOK chunk17 Chunk17Internal.c15 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g113 Low.c113 scan17_15
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_16 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c16] 116 TrajT1Lo.g_116 TrajT1Lo.c_116 [(116, 16)] = true := by
  decide +kernel

theorem check17_16 : CellOK chunk17 Chunk17Internal.c16 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g116 Low.c116 scan17_16
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_17 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c17] 118 TrajT1Lo.g_118 TrajT1Lo.c_118 [(118, 17)] = true := by
  decide +kernel

theorem check17_17 : CellOK chunk17 Chunk17Internal.c17 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g118 Low.c118 scan17_17
    (by decide) (by decide)

end K2Combined
end BuchstabSwitchingK2.FiniteSlabs
