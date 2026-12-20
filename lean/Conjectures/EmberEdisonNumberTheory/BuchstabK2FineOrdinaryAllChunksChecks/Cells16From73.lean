import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.Basic
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.LowGap
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.LowCount
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CCheckpoints001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GCheckpoints001.Archive

namespace BuchstabSwitchingK2.FiniteSlabs
namespace K2Combined

set_option maxRecDepth 16384 in
theorem scan16_73 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
    2 961 WeightMode.linear [Chunk16Internal.c73] 144 TrajT2.g_144 TrajT2.c_144 [(144, 240)] = true := by
  decide +kernel

theorem check16_73 : CellOK chunk16 Chunk16Internal.c73 :=
  fromCheckpoint chunk16 noPruned_ch16 TrajT2.g_144_eq TrajT2.c_144_eq scan16_73
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan16_74 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
    2 961 WeightMode.linear [Chunk16Internal.c74] 145 TrajT2.g_145 TrajT2.c_145 [(145, 241)] = true := by
  decide +kernel

theorem check16_74 : CellOK chunk16 Chunk16Internal.c74 :=
  fromCheckpoint chunk16 noPruned_ch16 TrajT2.g_145_eq TrajT2.c_145_eq scan16_74
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan16_75 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
    2 961 WeightMode.linear [Chunk16Internal.c75] 147 TrajT2.g_147 TrajT2.c_147 [(147, 242)] = true := by
  decide +kernel

theorem check16_75 : CellOK chunk16 Chunk16Internal.c75 :=
  fromCheckpoint chunk16 noPruned_ch16 TrajT2.g_147_eq TrajT2.c_147_eq scan16_75
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan16_76 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
    2 961 WeightMode.linear [Chunk16Internal.c76] 149 TrajT2.g_149 TrajT2.c_149 [(149, 243)] = true := by
  decide +kernel

theorem check16_76 : CellOK chunk16 Chunk16Internal.c76 :=
  fromCheckpoint chunk16 noPruned_ch16 TrajT2.g_149_eq TrajT2.c_149_eq scan16_76
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan16_77 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
    2 961 WeightMode.linear [Chunk16Internal.c77] 151 TrajT2.g_151 TrajT2.c_151 [(151, 244)] = true := by
  decide +kernel

theorem check16_77 : CellOK chunk16 Chunk16Internal.c77 :=
  fromCheckpoint chunk16 noPruned_ch16 TrajT2.g_151_eq TrajT2.c_151_eq scan16_77
    (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem scan16_78 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
    2 961 WeightMode.linear [Chunk16Internal.c78] 153 TrajT2.g_153 TrajT2.c_153 [(153, 245)] = true := by
  decide +kernel

theorem check16_78 : CellOK chunk16 Chunk16Internal.c78 :=
  fromCheckpoint chunk16 noPruned_ch16 TrajT2.g_153_eq TrajT2.c_153_eq scan16_78
    (by decide) (by decide)

end K2Combined
end BuchstabSwitchingK2.FiniteSlabs
