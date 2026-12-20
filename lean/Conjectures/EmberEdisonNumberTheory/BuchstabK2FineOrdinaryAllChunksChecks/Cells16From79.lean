import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Basic
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.LowGap
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.LowCount
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CCheckpoints001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GCheckpoints001.Archive

namespace BuchstabSwitchingK2.FiniteSlabs
namespace K2Combined

set_option maxRecDepth 16384 in
theorem scan16_79 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
    2 961 WeightMode.linear [Chunk16Internal.c79] 155 TrajT2.g_155 TrajT2.c_155 [(155, 246)] = true := by
  decide +kernel

theorem check16_79 : CellOK chunk16 Chunk16Internal.c79 :=
  fromCheckpoint chunk16 noPruned_ch16 TrajT2.g_155_eq TrajT2.c_155_eq scan16_79
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan16_80 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
    2 961 WeightMode.linear [Chunk16Internal.c80] 157 TrajT2.g_157 TrajT2.c_157 [(157, 247)] = true := by
  decide +kernel

theorem check16_80 : CellOK chunk16 Chunk16Internal.c80 :=
  fromCheckpoint chunk16 noPruned_ch16 TrajT2.g_157_eq TrajT2.c_157_eq scan16_80
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan16_81 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
    2 961 WeightMode.linear [Chunk16Internal.c81] 159 TrajT2.g_159 TrajT2.c_159 [(159, 248)] = true := by
  decide +kernel

theorem check16_81 : CellOK chunk16 Chunk16Internal.c81 :=
  fromCheckpoint chunk16 noPruned_ch16 TrajT2.g_159_eq TrajT2.c_159_eq scan16_81
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan16_82 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
    2 961 WeightMode.linear [Chunk16Internal.c82] 161 TrajT2.g_161 TrajT2.c_161 [(161, 249)] = true := by
  decide +kernel

theorem check16_82 : CellOK chunk16 Chunk16Internal.c82 :=
  fromCheckpoint chunk16 noPruned_ch16 TrajT2.g_161_eq TrajT2.c_161_eq scan16_82
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan16_83 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
    2 961 WeightMode.linear [Chunk16Internal.c83] 163 TrajT2.g_163 TrajT2.c_163 [(163, 250)] = true := by
  decide +kernel

theorem check16_83 : CellOK chunk16 Chunk16Internal.c83 :=
  fromCheckpoint chunk16 noPruned_ch16 TrajT2.g_163_eq TrajT2.c_163_eq scan16_83
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan16_84 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
    2 961 WeightMode.linear [Chunk16Internal.c84] 165 TrajT2.g_165 TrajT2.c_165 [(165, 251)] = true := by
  decide +kernel

theorem check16_84 : CellOK chunk16 Chunk16Internal.c84 :=
  fromCheckpoint chunk16 noPruned_ch16 TrajT2.g_165_eq TrajT2.c_165_eq scan16_84
    (by decide) (by decide)

end K2Combined
end BuchstabSwitchingK2.FiniteSlabs
