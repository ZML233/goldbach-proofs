import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17.Common
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17.Gap
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17.Count

namespace BuchstabSwitchingK2.FiniteSlabs
namespace Ordinary17
open TrajT1Lo

set_option maxRecDepth 16384 in
theorem sweep14 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c14] 111 g_111 c_111 [(111, 14)] = true := by
  decide +kernel

theorem cell14 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c14 :=
  certify g111 c111 sweep14 (by decide)

set_option maxRecDepth 16384 in
theorem sweep15 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c15] 113 g_113 c_113 [(113, 15)] = true := by
  decide +kernel

theorem cell15 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c15 :=
  certify g113 c113 sweep15 (by decide)

set_option maxRecDepth 16384 in
theorem sweep16 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c16] 116 g_116 c_116 [(116, 16)] = true := by
  decide +kernel

theorem cell16 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c16 :=
  certify g116 c116 sweep16 (by decide)

set_option maxRecDepth 16384 in
theorem sweep17 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c17] 118 g_118 c_118 [(118, 17)] = true := by
  decide +kernel

theorem cell17 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c17 :=
  certify g118 c118 sweep17 (by decide)

set_option maxRecDepth 16384 in
theorem sweep18 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c18] 120 g_120 c_120 [(120, 18)] = true := by
  decide +kernel

theorem cell18 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c18 :=
  certify g120 c120 sweep18 (by decide)

set_option maxRecDepth 16384 in
theorem sweep19 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c19] 123 g_123 c_123 [(123, 19)] = true := by
  decide +kernel

theorem cell19 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c19 :=
  certify g123 c123 sweep19 (by decide)

set_option maxRecDepth 16384 in
theorem sweep20 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c20] 125 g_125 c_125 [(125, 20)] = true := by
  decide +kernel

theorem cell20 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c20 :=
  certify g125 c125 sweep20 (by decide)

end Ordinary17
end BuchstabSwitchingK2.FiniteSlabs
