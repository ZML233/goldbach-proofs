import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Basic
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.LowGap
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.LowCount

namespace BuchstabSwitchingK2.FiniteSlabs
namespace K2Combined

set_option maxRecDepth 16384 in
theorem scan17_24 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c24] 134 TrajT1Lo.g_134 TrajT1Lo.c_134 [(134, 24)] = true := by
  decide +kernel

theorem check17_24 : CellOK chunk17 Chunk17Internal.c24 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g134 Low.c134 scan17_24
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_25 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c25] 136 TrajT1Lo.g_136 TrajT1Lo.c_136 [(136, 25)] = true := by
  decide +kernel

theorem check17_25 : CellOK chunk17 Chunk17Internal.c25 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g136 Low.c136 scan17_25
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_26 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c26] 139 TrajT1Lo.g_139 TrajT1Lo.c_139 [(139, 26)] = true := by
  decide +kernel

theorem check17_26 : CellOK chunk17 Chunk17Internal.c26 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g139 Low.c139 scan17_26
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_27 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c27] 141 TrajT1Lo.g_141 TrajT1Lo.c_141 [(141, 27)] = true := by
  decide +kernel

theorem check17_27 : CellOK chunk17 Chunk17Internal.c27 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g141 Low.c141 scan17_27
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_28 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c28] 143 TrajT1Lo.g_143 TrajT1Lo.c_143 [(143, 28)] = true := by
  decide +kernel

theorem check17_28 : CellOK chunk17 Chunk17Internal.c28 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g143 Low.c143 scan17_28
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan17_29 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c29] 146 TrajT1Lo.g_146 TrajT1Lo.c_146 [(146, 29)] = true := by
  decide +kernel

theorem check17_29 : CellOK chunk17 Chunk17Internal.c29 :=
  fromCheckpoint chunk17 noPruned_ch17 Low.g146 Low.c146 scan17_29
    (by decide) (by decide)

end K2Combined
end BuchstabSwitchingK2.FiniteSlabs
