import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17.Common
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17.Gap
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17.Count

namespace BuchstabSwitchingK2.FiniteSlabs
namespace Ordinary17
open TrajT1Lo

set_option maxRecDepth 16384 in
theorem sweep21 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c21] 127 g_127 c_127 [(127, 21)] = true := by
  decide +kernel

theorem cell21 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c21 :=
  certify g127 c127 sweep21 (by decide)

set_option maxRecDepth 16384 in
theorem sweep22 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c22] 129 g_129 c_129 [(129, 22)] = true := by
  decide +kernel

theorem cell22 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c22 :=
  certify g129 c129 sweep22 (by decide)

set_option maxRecDepth 16384 in
theorem sweep23 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c23] 132 g_132 c_132 [(132, 23)] = true := by
  decide +kernel

theorem cell23 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c23 :=
  certify g132 c132 sweep23 (by decide)

set_option maxRecDepth 16384 in
theorem sweep24 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c24] 134 g_134 c_134 [(134, 24)] = true := by
  decide +kernel

theorem cell24 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c24 :=
  certify g134 c134 sweep24 (by decide)

set_option maxRecDepth 16384 in
theorem sweep25 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c25] 136 g_136 c_136 [(136, 25)] = true := by
  decide +kernel

theorem cell25 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c25 :=
  certify g136 c136 sweep25 (by decide)

set_option maxRecDepth 16384 in
theorem sweep26 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c26] 139 g_139 c_139 [(139, 26)] = true := by
  decide +kernel

theorem cell26 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c26 :=
  certify g139 c139 sweep26 (by decide)

set_option maxRecDepth 16384 in
theorem sweep27 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c27] 141 g_141 c_141 [(141, 27)] = true := by
  decide +kernel

theorem cell27 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c27 :=
  certify g141 c141 sweep27 (by decide)

end Ordinary17
end BuchstabSwitchingK2.FiniteSlabs
