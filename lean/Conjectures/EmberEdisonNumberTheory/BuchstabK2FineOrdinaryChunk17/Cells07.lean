import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17.Common
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17.Gap
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17.Count

namespace BuchstabSwitchingK2.FiniteSlabs
namespace Ordinary17
open TrajT1Lo

set_option maxRecDepth 16384 in
theorem sweep7 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c7] 99 g_99 c_99 [(99, 7)] = true := by
  decide +kernel

theorem cell7 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c7 :=
  certify g99 c99 sweep7 (by decide)

set_option maxRecDepth 16384 in
theorem sweep8 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c8] 100 g_100 c_100 [(100, 8)] = true := by
  decide +kernel

theorem cell8 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c8 :=
  certify g100 c100 sweep8 (by decide)

set_option maxRecDepth 16384 in
theorem sweep9 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c9] 102 g_102 c_102 [(102, 9)] = true := by
  decide +kernel

theorem cell9 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c9 :=
  certify g102 c102 sweep9 (by decide)

set_option maxRecDepth 16384 in
theorem sweep10 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c10] 103 g_103 c_103 [(103, 10)] = true := by
  decide +kernel

theorem cell10 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c10 :=
  certify g103 c103 sweep10 (by decide)

set_option maxRecDepth 16384 in
theorem sweep11 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c11] 105 g_105 c_105 [(105, 11)] = true := by
  decide +kernel

theorem cell11 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c11 :=
  certify g105 c105 sweep11 (by decide)

set_option maxRecDepth 16384 in
theorem sweep12 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c12] 106 g_106 c_106 [(106, 12)] = true := by
  decide +kernel

theorem cell12 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c12 :=
  certify g106 c106 sweep12 (by decide)

set_option maxRecDepth 16384 in
theorem sweep13 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c13] 109 g_109 c_109 [(109, 13)] = true := by
  decide +kernel

theorem cell13 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c13 :=
  certify g109 c109 sweep13 (by decide)

end Ordinary17
end BuchstabSwitchingK2.FiniteSlabs
