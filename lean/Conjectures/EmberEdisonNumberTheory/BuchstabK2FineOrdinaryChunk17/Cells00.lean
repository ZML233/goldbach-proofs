import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17.Common
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17.Gap
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17.Count

namespace BuchstabSwitchingK2.FiniteSlabs
namespace Ordinary17
open TrajT1Lo

set_option maxRecDepth 16384 in
theorem sweep0 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c0] 88 g_88 c_88 [(88, 0)] = true := by
  decide +kernel

theorem cell0 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c0 :=
  certify g88 c88 sweep0 (by decide)

set_option maxRecDepth 16384 in
theorem sweep1 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c1] 90 g_90 c_90 [(90, 1)] = true := by
  decide +kernel

theorem cell1 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c1 :=
  certify g90 c90 sweep1 (by decide)

set_option maxRecDepth 16384 in
theorem sweep2 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c2] 91 g_91 c_91 [(91, 2)] = true := by
  decide +kernel

theorem cell2 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c2 :=
  certify g91 c91 sweep2 (by decide)

set_option maxRecDepth 16384 in
theorem sweep3 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c3] 93 g_93 c_93 [(93, 3)] = true := by
  decide +kernel

theorem cell3 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c3 :=
  certify g93 c93 sweep3 (by decide)

set_option maxRecDepth 16384 in
theorem sweep4 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c4] 94 g_94 c_94 [(94, 4)] = true := by
  decide +kernel

theorem cell4 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c4 :=
  certify g94 c94 sweep4 (by decide)

set_option maxRecDepth 16384 in
theorem sweep5 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c5] 96 g_96 c_96 [(96, 5)] = true := by
  decide +kernel

theorem cell5 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c5 :=
  certify g96 c96 sweep5 (by decide)

set_option maxRecDepth 16384 in
theorem sweep6 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c6] 97 g_97 c_97 [(97, 6)] = true := by
  decide +kernel

theorem cell6 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c6 :=
  certify g97 c97 sweep6 (by decide)

end Ordinary17
end BuchstabSwitchingK2.FiniteSlabs
