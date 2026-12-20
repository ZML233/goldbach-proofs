import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Basic
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.LowGap
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.LowCount
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CCheckpoints001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GCheckpoints001.Archive

namespace BuchstabSwitchingK2.FiniteSlabs
namespace K2Combined

set_option maxRecDepth 16384 in
theorem scan16_85 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
    2 961 WeightMode.linear [Chunk16Internal.c85] 167 TrajT2.g_167 TrajT2.c_167 [(167, 252)] = true := by
  decide +kernel

theorem check16_85 : CellOK chunk16 Chunk16Internal.c85 :=
  fromCheckpoint chunk16 noPruned_ch16 TrajT2.g_167_eq TrajT2.c_167_eq scan16_85
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan16_86 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
    2 961 WeightMode.linear [Chunk16Internal.c86] 168 TrajT2.g_168 TrajT2.c_168 [(168, 253)] = true := by
  decide +kernel

theorem check16_86 : CellOK chunk16 Chunk16Internal.c86 :=
  fromCheckpoint chunk16 noPruned_ch16 TrajT2.g_168_eq TrajT2.c_168_eq scan16_86
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan16_87 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
    2 961 WeightMode.linear [Chunk16Internal.c87] 170 TrajT2.g_170 TrajT2.c_170 [(170, 254)] = true := by
  decide +kernel

theorem check16_87 : CellOK chunk16 Chunk16Internal.c87 :=
  fromCheckpoint chunk16 noPruned_ch16 TrajT2.g_170_eq TrajT2.c_170_eq scan16_87
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan16_88 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk16.dpTab
    1 919 WeightMode.linear [Chunk16Internal.c88] 86 TrajT1Lo.g_86 TrajT1Lo.c_86 [(86, 255)] = true := by
  decide +kernel

theorem check16_88 : CellOK chunk16 Chunk16Internal.c88 :=
  fromCheckpoint chunk16 noPruned_ch16 Low.g86 Low.c86 scan16_88
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan16_89 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk16.dpTab
    1 919 WeightMode.linear [Chunk16Internal.c89] 87 TrajT1Lo.g_87 TrajT1Lo.c_87 [(87, 256)] = true := by
  decide +kernel

theorem check16_89 : CellOK chunk16 Chunk16Internal.c89 :=
  fromCheckpoint chunk16 noPruned_ch16 Low.g87 Low.c87 scan16_89
    (by decide) (by decide)

end K2Combined
end BuchstabSwitchingK2.FiniteSlabs
