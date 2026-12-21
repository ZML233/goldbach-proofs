import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.MomReqsDataB
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.Mom1S4C3B
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.Mom1S4S3

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem mom1S4Step4_chk :
    checkMomTailSeg 1 0 false 4 1812 181 423
      (mUnpackL mom1S4C3B0) (mUnpackL mom1S4C3B1)
      (mUnpackL mom1S4C3D0) (mUnpackL mom1S4C3D1) reqs_t_1_0F_4 = true := by
  decide +kernel

theorem ok_t_1_0F_4 :
    ∃ fin : Nat × Nat × Nat × Nat,
      runMomTag .t_1_0F_4 = some fin ∧
      ∀ k ≤ (momSpecOfTag .t_1_0F_4).1, ∀ tgt, reqs_t_1_0F_4.get k = some tgt →
        let (si, fp, prim, sn) := momParamsOfTag .t_1_0F_4
        (momEvalPowAt si fp prim sn k fin.1 fin.2.2.1).1.leSciHi tgt.1 = true ∧
        (momEvalPowAt si fp prim sn k fin.1 fin.2.2.1).2.leSciHi tgt.2 = true := by
  obtain ⟨fin, h4, hreqs⟩ := checkMomTailSeg_sound mom1S4Step4_chk
  have h12 := mMomBind_add 1 1812 4 (mkMMasks 1813) mom1S4Step1 mom1S4Step2 (n := 60) rfl rfl
  have h123 := mMomBind_add 1 1812 4 (mkMMasks 1813) h12 mom1S4Step3 (n := 180) rfl rfl
  have h1234 := mMomBind_add 1 1812 4 (mkMMasks 1813) h123 h4 (n := 603) rfl rfl
  exact ⟨fin, h1234, hreqs⟩

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
