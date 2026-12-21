import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.MomReqsDataB

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem chk_t_2_0F_4 : checkMomTagDirect .t_2_0F_4 reqs_t_2_0F_4 = true := by decide +kernel
theorem ok_t_2_0F_4 :
    ∃ fin : Nat × Nat × Nat × Nat,
      runMomTag .t_2_0F_4 = some fin ∧
      ∀ k ≤ (momSpecOfTag .t_2_0F_4).1, ∀ tgt, reqs_t_2_0F_4.get k = some tgt →
        let (si, fp, prim, sn) := momParamsOfTag .t_2_0F_4
        (momEvalPowAt si fp prim sn k fin.1 fin.2.2.1).1.leSciHi tgt.1 = true ∧
        (momEvalPowAt si fp prim sn k fin.1 fin.2.2.1).2.leSciHi tgt.2 = true :=
  checkMomTagDirect_sound chk_t_2_0F_4

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
