import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17.Common
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17.Gap
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk17.Count

namespace BuchstabSwitchingK2.FiniteSlabs
namespace Ordinary17
open TrajT1Lo

set_option maxRecDepth 16384 in
theorem sweep28 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c28] 143 g_143 c_143 [(143, 28)] = true := by
  decide +kernel

theorem cell28 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c28 :=
  certify g143 c143 sweep28 (by decide)

set_option maxRecDepth 16384 in
theorem sweep29 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c29] 146 g_146 c_146 [(146, 29)] = true := by
  decide +kernel

theorem cell29 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c29 :=
  certify g146 c146 sweep29 (by decide)

set_option maxRecDepth 16384 in
theorem sweep30 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c30] 149 g_149 c_149 [(149, 30)] = true := by
  decide +kernel

theorem cell30 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c30 :=
  certify g149 c149 sweep30 (by decide)

set_option maxRecDepth 16384 in
theorem sweep31 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c31] 153 g_153 c_153 [(153, 31)] = true := by
  decide +kernel

theorem cell31 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c31 :=
  certify g153 c153 sweep31 (by decide)

set_option maxRecDepth 16384 in
theorem sweep32 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c32] 156 g_156 c_156 [(156, 32)] = true := by
  decide +kernel

theorem cell32 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c32 :=
  certify g156 c156 sweep32 (by decide)

set_option maxRecDepth 16384 in
theorem sweep33 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c33] 159 g_159 c_159 [(159, 33)] = true := by
  decide +kernel

theorem cell33 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c33 :=
  certify g159 c159 sweep33 (by decide)

set_option maxRecDepth 16384 in
theorem sweep34 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab
    1 919 WeightMode.linear [Chunk17Internal.c34] 163 g_163 c_163 [(163, 34)] = true := by
  decide +kernel

theorem cell34 : ∀ tml, OrdCellCertOK sharedGridsExt chunk17.dpTab tml Chunk17Internal.c34 :=
  certify g163 c163 sweep34 (by decide)

end Ordinary17
end BuchstabSwitchingK2.FiniteSlabs
