import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Basic
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.LowGap
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.LowCount

namespace BuchstabSwitchingK2.FiniteSlabs
namespace K2Combined

set_option maxRecDepth 16384 in
theorem scan17_30 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c30] 149 TrajT1Lo.g_149 TrajT1Lo.c_149 [(149, 30)] = true := by
  decide +kernel

theorem check17_30 : CellOK chunk17 Chunk17Internal.c30 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g149 Low.c149 scan17_30
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_31 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c31] 153 TrajT1Lo.g_153 TrajT1Lo.c_153 [(153, 31)] = true := by
  decide +kernel

theorem check17_31 : CellOK chunk17 Chunk17Internal.c31 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g153 Low.c153 scan17_31
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_32 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c32] 156 TrajT1Lo.g_156 TrajT1Lo.c_156 [(156, 32)] = true := by
  decide +kernel

theorem check17_32 : CellOK chunk17 Chunk17Internal.c32 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g156 Low.c156 scan17_32
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_33 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c33] 159 TrajT1Lo.g_159 TrajT1Lo.c_159 [(159, 33)] = true := by
  decide +kernel

theorem check17_33 : CellOK chunk17 Chunk17Internal.c33 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g159 Low.c159 scan17_33
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_34 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c34] 163 TrajT1Lo.g_163 TrajT1Lo.c_163 [(163, 34)] = true := by
  decide +kernel

theorem check17_34 : CellOK chunk17 Chunk17Internal.c34 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g163 Low.c163 scan17_34
    (by decide) (by decide)

end K2Combined
end BuchstabSwitchingK2.FiniteSlabs
