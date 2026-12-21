import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.MomReqsDataB
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.Mom1S2C3B
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.Mom1S2S3

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem mom1S2Step4_chk :
    checkMomTailSeg 1 0 false 2 1812 181 423
      (mUnpackL mom1S2C3B0) (mUnpackL mom1S2C3B1)
      (mUnpackL mom1S2C3D0) (mUnpackL mom1S2C3D1) reqs_t_1_0F_2 = true := by
  decide +kernel

theorem ok_t_1_0F_2 :
    ∃ fin : Nat × Nat × Nat × Nat,
      runMomTag .t_1_0F_2 = some fin ∧
      ∀ k ≤ (momSpecOfTag .t_1_0F_2).1, ∀ tgt, reqs_t_1_0F_2.get k = some tgt →
        let (si, fp, prim, sn) := momParamsOfTag .t_1_0F_2
        (momEvalPowAt si fp prim sn k fin.1 fin.2.2.1).1.leSciHi tgt.1 = true ∧
        (momEvalPowAt si fp prim sn k fin.1 fin.2.2.1).2.leSciHi tgt.2 = true := by
  obtain ⟨fin, h4, hreqs⟩ := checkMomTailSeg_sound mom1S2Step4_chk
  have h12 := mMomBind_add 1 1812 2 (mkMMasks 1813) mom1S2Step1 mom1S2Step2 (n := 60) rfl rfl
  have h123 := mMomBind_add 1 1812 2 (mkMMasks 1813) h12 mom1S2Step3 (n := 180) rfl rfl
  have h1234 := mMomBind_add 1 1812 2 (mkMMasks 1813) h123 h4 (n := 603) rfl rfl
  exact ⟨fin, h1234, hreqs⟩

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
