import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.MomReqsDataA

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem chk_t_8_19F_0 : checkMomTagDirect .t_8_19F_0 reqs_t_8_19F_0 = true := by decide +kernel
theorem ok_t_8_19F_0 :
    ∃ fin : Nat × Nat × Nat × Nat,
      runMomTag .t_8_19F_0 = some fin ∧
      ∀ k ≤ (momSpecOfTag .t_8_19F_0).1, ∀ tgt, reqs_t_8_19F_0.get k = some tgt →
        let (si, fp, prim, sn) := momParamsOfTag .t_8_19F_0
        (momEvalPowAt si fp prim sn k fin.1 fin.2.2.1).1.leSciHi tgt.1 = true ∧
        (momEvalPowAt si fp prim sn k fin.1 fin.2.2.1).2.leSciHi tgt.2 = true :=
  checkMomTagDirect_sound chk_t_8_19F_0

private theorem chk_t_8_19F_2 : checkMomTagDirect .t_8_19F_2 reqs_t_8_19F_2 = true := by decide +kernel
theorem ok_t_8_19F_2 :
    ∃ fin : Nat × Nat × Nat × Nat,
      runMomTag .t_8_19F_2 = some fin ∧
      ∀ k ≤ (momSpecOfTag .t_8_19F_2).1, ∀ tgt, reqs_t_8_19F_2.get k = some tgt →
        let (si, fp, prim, sn) := momParamsOfTag .t_8_19F_2
        (momEvalPowAt si fp prim sn k fin.1 fin.2.2.1).1.leSciHi tgt.1 = true ∧
        (momEvalPowAt si fp prim sn k fin.1 fin.2.2.1).2.leSciHi tgt.2 = true :=
  checkMomTagDirect_sound chk_t_8_19F_2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
