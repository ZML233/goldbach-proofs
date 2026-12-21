import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.MomReqsDataA

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem chk_t_16_47T_0 : checkMomTagDirect .t_16_47T_0 reqs_t_16_47T_0 = true := by decide +kernel
theorem ok_t_16_47T_0 :
    ∃ fin : Nat × Nat × Nat × Nat,
      runMomTag .t_16_47T_0 = some fin ∧
      ∀ k ≤ (momSpecOfTag .t_16_47T_0).1, ∀ tgt, reqs_t_16_47T_0.get k = some tgt →
        let (si, fp, prim, sn) := momParamsOfTag .t_16_47T_0
        (momEvalPowAt si fp prim sn k fin.1 fin.2.2.1).1.leSciHi tgt.1 = true ∧
        (momEvalPowAt si fp prim sn k fin.1 fin.2.2.1).2.leSciHi tgt.2 = true :=
  checkMomTagDirect_sound chk_t_16_47T_0

private theorem chk_t_16_47T_1 : checkMomTagDirect .t_16_47T_1 reqs_t_16_47T_1 = true := by decide +kernel
theorem ok_t_16_47T_1 :
    ∃ fin : Nat × Nat × Nat × Nat,
      runMomTag .t_16_47T_1 = some fin ∧
      ∀ k ≤ (momSpecOfTag .t_16_47T_1).1, ∀ tgt, reqs_t_16_47T_1.get k = some tgt →
        let (si, fp, prim, sn) := momParamsOfTag .t_16_47T_1
        (momEvalPowAt si fp prim sn k fin.1 fin.2.2.1).1.leSciHi tgt.1 = true ∧
        (momEvalPowAt si fp prim sn k fin.1 fin.2.2.1).2.leSciHi tgt.2 = true :=
  checkMomTagDirect_sound chk_t_16_47T_1

private theorem chk_t_16_47T_2 : checkMomTagDirect .t_16_47T_2 reqs_t_16_47T_2 = true := by decide +kernel
theorem ok_t_16_47T_2 :
    ∃ fin : Nat × Nat × Nat × Nat,
      runMomTag .t_16_47T_2 = some fin ∧
      ∀ k ≤ (momSpecOfTag .t_16_47T_2).1, ∀ tgt, reqs_t_16_47T_2.get k = some tgt →
        let (si, fp, prim, sn) := momParamsOfTag .t_16_47T_2
        (momEvalPowAt si fp prim sn k fin.1 fin.2.2.1).1.leSciHi tgt.1 = true ∧
        (momEvalPowAt si fp prim sn k fin.1 fin.2.2.1).2.leSciHi tgt.2 = true :=
  checkMomTagDirect_sound chk_t_16_47T_2

private theorem chk_t_16_47T_3 : checkMomTagDirect .t_16_47T_3 reqs_t_16_47T_3 = true := by decide +kernel
theorem ok_t_16_47T_3 :
    ∃ fin : Nat × Nat × Nat × Nat,
      runMomTag .t_16_47T_3 = some fin ∧
      ∀ k ≤ (momSpecOfTag .t_16_47T_3).1, ∀ tgt, reqs_t_16_47T_3.get k = some tgt →
        let (si, fp, prim, sn) := momParamsOfTag .t_16_47T_3
        (momEvalPowAt si fp prim sn k fin.1 fin.2.2.1).1.leSciHi tgt.1 = true ∧
        (momEvalPowAt si fp prim sn k fin.1 fin.2.2.1).2.leSciHi tgt.2 = true :=
  checkMomTagDirect_sound chk_t_16_47T_3

private theorem chk_t_16_47T_4 : checkMomTagDirect .t_16_47T_4 reqs_t_16_47T_4 = true := by decide +kernel
theorem ok_t_16_47T_4 :
    ∃ fin : Nat × Nat × Nat × Nat,
      runMomTag .t_16_47T_4 = some fin ∧
      ∀ k ≤ (momSpecOfTag .t_16_47T_4).1, ∀ tgt, reqs_t_16_47T_4.get k = some tgt →
        let (si, fp, prim, sn) := momParamsOfTag .t_16_47T_4
        (momEvalPowAt si fp prim sn k fin.1 fin.2.2.1).1.leSciHi tgt.1 = true ∧
        (momEvalPowAt si fp prim sn k fin.1 fin.2.2.1).2.leSciHi tgt.2 = true :=
  checkMomTagDirect_sound chk_t_16_47T_4

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
