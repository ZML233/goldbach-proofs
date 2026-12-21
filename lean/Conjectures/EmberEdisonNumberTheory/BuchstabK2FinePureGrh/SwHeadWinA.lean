import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.SwHeadBaseB
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedMassDecomp.BuchstabSwitchingK2.FiniteSlabs.SwAuditData

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditData

set_option maxRecDepth 32768 in
theorem check_16_47_T_s0_0 : checkWin5 (step16T false true) 0 50
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s0_50 : checkWin5 (step16T false true) 50 25
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s0_75 : checkWin5 (step16T false true) 75 25
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s0_100 : checkWin5 (step16T false true) 100 25
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s0_125 : checkWin5 (step16T false true) 125 25
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

theorem BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.swHeadWin01 :
  (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkWin5 (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.step16T false true) 0 50
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_1_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_2_r0.toList
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_3_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_4_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_pr.toList = true) ∧
  (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkWin5 (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.step16T false true) 50 25
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_1_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_2_r0.toList
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_3_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_4_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_pr.toList = true) ∧
  (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkWin5 (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.step16T false true) 75 25
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_1_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_2_r0.toList
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_3_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_4_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_pr.toList = true) ∧
  (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkWin5 (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.step16T false true) 100 25
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_1_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_2_r0.toList
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_3_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_4_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_pr.toList = true) ∧
  (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkWin5 (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.step16T false true) 125 25
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_1_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_2_r0.toList
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_3_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_4_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_pr.toList = true) := by
  exact ⟨BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.check_16_47_T_s0_0, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.check_16_47_T_s0_50, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.check_16_47_T_s0_75, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.check_16_47_T_s0_100, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.check_16_47_T_s0_125⟩

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditData

set_option maxRecDepth 32768 in
theorem check_16_47_T_s0_150 : checkWin5 (step16T false true) 150 16
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s0_166 : checkWin5 (step16T false true) 166 16
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s0_182 : checkWin5 (step16T false true) 182 16
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s0_198 : checkWin5 (step16T false true) 198 16
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s0_214 : checkWin5 (step16T false true) 214 16
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

theorem BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.swHeadWin02 :
  (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkWin5 (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.step16T false true) 150 16
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_1_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_2_r0.toList
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_3_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_4_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_pr.toList = true) ∧
  (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkWin5 (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.step16T false true) 166 16
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_1_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_2_r0.toList
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_3_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_4_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_pr.toList = true) ∧
  (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkWin5 (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.step16T false true) 182 16
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_1_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_2_r0.toList
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_3_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_4_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_pr.toList = true) ∧
  (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkWin5 (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.step16T false true) 198 16
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_1_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_2_r0.toList
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_3_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_4_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_pr.toList = true) ∧
  (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkWin5 (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.step16T false true) 214 16
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_1_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_2_r0.toList
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_3_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_4_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_pr.toList = true) := by
  exact ⟨BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.check_16_47_T_s0_150, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.check_16_47_T_s0_166, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.check_16_47_T_s0_182, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.check_16_47_T_s0_198, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.check_16_47_T_s0_214⟩

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditData

set_option maxRecDepth 32768 in
theorem check_16_47_T_s0_230 : checkWin5 (step16T false true) 230 15
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s0_245 : checkWin5 (step16T false true) 245 15
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s0_260 : checkWin5 (step16T false true) 260 15
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s0_275 : checkWin5 (step16T false true) 275 16
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

theorem BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.swHeadWin03 :
  (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkWin5 (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.step16T false true) 230 15
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_1_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_2_r0.toList
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_3_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_4_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_pr.toList = true) ∧
  (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkWin5 (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.step16T false true) 245 15
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_1_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_2_r0.toList
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_3_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_4_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_pr.toList = true) ∧
  (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkWin5 (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.step16T false true) 260 15
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_1_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_2_r0.toList
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_3_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_4_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_pr.toList = true) ∧
  (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkWin5 (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.step16T false true) 275 16
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_1_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_2_r0.toList
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_3_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_4_r0.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_pr.toList = true) := by
  exact ⟨BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.check_16_47_T_s0_230, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.check_16_47_T_s0_245, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.check_16_47_T_s0_260, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.check_16_47_T_s0_275⟩

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditData

set_option maxRecDepth 32768 in
theorem check_16_47_T_s1_0 : checkWin5 (step16T true false) 0 50
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s1_50 : checkWin5 (step16T true false) 50 25
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s1_75 : checkWin5 (step16T true false) 75 25
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s1_100 : checkWin5 (step16T true false) 100 25
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s1_125 : checkWin5 (step16T true false) 125 25
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

theorem BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.swHeadWin04 :
  (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkWin5 (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.step16T true false) 0 50
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_1_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_2_r1.toList
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_3_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_4_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_pr.toList = true) ∧
  (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkWin5 (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.step16T true false) 50 25
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_1_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_2_r1.toList
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_3_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_4_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_pr.toList = true) ∧
  (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkWin5 (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.step16T true false) 75 25
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_1_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_2_r1.toList
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_3_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_4_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_pr.toList = true) ∧
  (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkWin5 (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.step16T true false) 100 25
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_1_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_2_r1.toList
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_3_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_4_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_pr.toList = true) ∧
  (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkWin5 (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.step16T true false) 125 25
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_1_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_2_r1.toList
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_3_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_4_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_pr.toList = true) := by
  exact ⟨BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.check_16_47_T_s1_0, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.check_16_47_T_s1_50, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.check_16_47_T_s1_75, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.check_16_47_T_s1_100, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.check_16_47_T_s1_125⟩

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditData

set_option maxRecDepth 32768 in
theorem check_16_47_T_s1_150 : checkWin5 (step16T true false) 150 16
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s1_166 : checkWin5 (step16T true false) 166 16
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s1_182 : checkWin5 (step16T true false) 182 16
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s1_198 : checkWin5 (step16T true false) 198 16
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s1_214 : checkWin5 (step16T true false) 214 16
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

theorem BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.swHeadWin05 :
  (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkWin5 (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.step16T true false) 150 16
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_1_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_2_r1.toList
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_3_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_4_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_pr.toList = true) ∧
  (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkWin5 (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.step16T true false) 166 16
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_1_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_2_r1.toList
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_3_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_4_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_pr.toList = true) ∧
  (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkWin5 (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.step16T true false) 182 16
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_1_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_2_r1.toList
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_3_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_4_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_pr.toList = true) ∧
  (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkWin5 (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.step16T true false) 198 16
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_1_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_2_r1.toList
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_3_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_4_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_pr.toList = true) ∧
  (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkWin5 (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.step16T true false) 214 16
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_1_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_2_r1.toList
    BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_3_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_4_r1.toList BuchstabSwitchingK2.FiniteSlabs.SwAuditData.hd_16_47_T_0_pr.toList = true) := by
  exact ⟨BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.check_16_47_T_s1_150, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.check_16_47_T_s1_166, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.check_16_47_T_s1_182, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.check_16_47_T_s1_198, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.check_16_47_T_s1_214⟩
