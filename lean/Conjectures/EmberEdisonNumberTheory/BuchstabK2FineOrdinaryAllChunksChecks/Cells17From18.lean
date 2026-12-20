import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Basic
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.LowGap
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.LowCount

namespace BuchstabSwitchingK2.FiniteSlabs
namespace K2Combined

set_option maxRecDepth 16384 in
theorem scan17_18 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c18] 120 TrajT1Lo.g_120 TrajT1Lo.c_120 [(120, 18)] = true := by
  decide +kernel

theorem check17_18 : CellOK chunk17 Chunk17Internal.c18 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g120 Low.c120 scan17_18
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_19 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c19] 123 TrajT1Lo.g_123 TrajT1Lo.c_123 [(123, 19)] = true := by
  decide +kernel

theorem check17_19 : CellOK chunk17 Chunk17Internal.c19 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g123 Low.c123 scan17_19
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_20 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c20] 125 TrajT1Lo.g_125 TrajT1Lo.c_125 [(125, 20)] = true := by
  decide +kernel

theorem check17_20 : CellOK chunk17 Chunk17Internal.c20 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g125 Low.c125 scan17_20
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_21 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c21] 127 TrajT1Lo.g_127 TrajT1Lo.c_127 [(127, 21)] = true := by
  decide +kernel

theorem check17_21 : CellOK chunk17 Chunk17Internal.c21 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g127 Low.c127 scan17_21
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_22 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c22] 129 TrajT1Lo.g_129 TrajT1Lo.c_129 [(129, 22)] = true := by
  decide +kernel

theorem check17_22 : CellOK chunk17 Chunk17Internal.c22 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g129 Low.c129 scan17_22
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_23 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c23] 132 TrajT1Lo.g_132 TrajT1Lo.c_132 [(132, 23)] = true := by
  decide +kernel

theorem check17_23 : CellOK chunk17 Chunk17Internal.c23 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g132 Low.c132 scan17_23
    (by decide) (by decide)

end K2Combined
end BuchstabSwitchingK2.FiniteSlabs
