import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Basic
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.LowGap
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.LowCount

namespace BuchstabSwitchingK2.FiniteSlabs
namespace K2Combined

set_option maxRecDepth 16384 in
theorem scan17_0 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c0] 88 TrajT1Lo.g_88 TrajT1Lo.c_88 [(88, 0)] = true := by
  decide +kernel

theorem check17_0 : CellOK chunk17 Chunk17Internal.c0 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g88 Low.c88 scan17_0
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_1 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c1] 90 TrajT1Lo.g_90 TrajT1Lo.c_90 [(90, 1)] = true := by
  decide +kernel

theorem check17_1 : CellOK chunk17 Chunk17Internal.c1 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g90 Low.c90 scan17_1
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_2 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c2] 91 TrajT1Lo.g_91 TrajT1Lo.c_91 [(91, 2)] = true := by
  decide +kernel

theorem check17_2 : CellOK chunk17 Chunk17Internal.c2 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g91 Low.c91 scan17_2
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_3 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c3] 93 TrajT1Lo.g_93 TrajT1Lo.c_93 [(93, 3)] = true := by
  decide +kernel

theorem check17_3 : CellOK chunk17 Chunk17Internal.c3 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g93 Low.c93 scan17_3
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_4 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c4] 94 TrajT1Lo.g_94 TrajT1Lo.c_94 [(94, 4)] = true := by
  decide +kernel

theorem check17_4 : CellOK chunk17 Chunk17Internal.c4 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g94 Low.c94 scan17_4
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_5 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c5] 96 TrajT1Lo.g_96 TrajT1Lo.c_96 [(96, 5)] = true := by
  decide +kernel

theorem check17_5 : CellOK chunk17 Chunk17Internal.c5 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g96 Low.c96 scan17_5
    (by decide) (by decide)

end K2Combined
end BuchstabSwitchingK2.FiniteSlabs
