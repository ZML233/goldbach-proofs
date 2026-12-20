import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCData003.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps002.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps003.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps004.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps005.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps006.Archive

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo

set_option maxRecDepth 16384 in
private theorem cState0 : runCountDp18 (bins18For 1) 0 919 = c_0 :=
  rfl
set_option maxRecDepth 16384 in
private theorem cState3 : runCountDp18 (bins18For 1) 3 919 = c_3 :=
  runCountDp18_step (by decide) cState0 cstep_3
set_option maxRecDepth 16384 in
private theorem cRow4_0 : addCountBin18.loopR c_3 4 1 cpref_4_0 c_3 = cr_4_0 :=
  crstep_4_0
set_option maxRecDepth 16384 in
private theorem cRow4_1 : addCountBin18.loopR c_3 4 1 cpref_4_1 c_3 = c_4 :=
  cnt_loopR_step cRow4_0 crstep_4_1
set_option maxRecDepth 16384 in
private theorem cState4 : runCountDp18 (bins18For 1) 4 919 = c_4 :=
  runCountDp18_oneBin_of_loopR cState3 cnonempty_4 crmax_4 ccoeffs_4 cRow4_1
set_option maxRecDepth 16384 in
private theorem cRow5_0 : addCountBin18.loopR c_4 5 1 cpref_5_0 c_4 = cr_5_0 :=
  crstep_5_0
set_option maxRecDepth 16384 in
private theorem cRow5_1 : addCountBin18.loopR c_4 5 1 cpref_5_1 c_4 = cr_5_1 :=
  cnt_loopR_step cRow5_0 crstep_5_1
set_option maxRecDepth 16384 in
private theorem cRow5_2 : addCountBin18.loopR c_4 5 1 cpref_5_2 c_4 = c_5 :=
  cnt_loopR_step cRow5_1 crstep_5_2
set_option maxRecDepth 16384 in
private theorem cState5 : runCountDp18 (bins18For 1) 5 919 = c_5 :=
  runCountDp18_oneBin_of_loopR cState4 cnonempty_5 crmax_5 ccoeffs_5 cRow5_2
set_option maxRecDepth 16384 in
private theorem cRow6_0 : addCountBin18.loopR c_5 6 1 cpref_6_0 c_5 = cr_6_0 :=
  crstep_6_0
set_option maxRecDepth 16384 in
private theorem cRow6_1 : addCountBin18.loopR c_5 6 1 cpref_6_1 c_5 = cr_6_1 :=
  cnt_loopR_step cRow6_0 crstep_6_1
set_option maxRecDepth 16384 in
private theorem cRow6_2 : addCountBin18.loopR c_5 6 1 cpref_6_2 c_5 = cr_6_2 :=
  cnt_loopR_step cRow6_1 crstep_6_2
set_option maxRecDepth 16384 in
private theorem cRow6_3 : addCountBin18.loopR c_5 6 1 cpref_6_3 c_5 = cr_6_3 :=
  cnt_loopR_step cRow6_2 crstep_6_3
set_option maxRecDepth 16384 in
private theorem cRow6_4 : addCountBin18.loopR c_5 6 1 cpref_6_4 c_5 = cr_6_4 :=
  cnt_loopR_step cRow6_3 crstep_6_4
set_option maxRecDepth 16384 in
private theorem cRow6_5 : addCountBin18.loopR c_5 6 1 cpref_6_5 c_5 = c_6 :=
  cnt_loopR_step cRow6_4 crstep_6_5
set_option maxRecDepth 16384 in
private theorem cState6 : runCountDp18 (bins18For 1) 6 919 = c_6 :=
  runCountDp18_oneBin_of_loopR cState5 cnonempty_6 crmax_6 ccoeffs_6 cRow6_5
set_option maxRecDepth 16384 in
private theorem cRow7_0 : addCountBin18.loopR c_6 7 1 cpref_7_0 c_6 = cr_7_0 :=
  crstep_7_0
set_option maxRecDepth 16384 in
private theorem cRow7_1 : addCountBin18.loopR c_6 7 1 cpref_7_1 c_6 = cr_7_1 :=
  cnt_loopR_step cRow7_0 crstep_7_1
set_option maxRecDepth 16384 in
private theorem cRow7_2 : addCountBin18.loopR c_6 7 1 cpref_7_2 c_6 = cr_7_2 :=
  cnt_loopR_step cRow7_1 crstep_7_2
set_option maxRecDepth 16384 in
private theorem cRow7_3 : addCountBin18.loopR c_6 7 1 cpref_7_3 c_6 = cr_7_3 :=
  cnt_loopR_step cRow7_2 crstep_7_3
set_option maxRecDepth 16384 in
private theorem cRow7_4 : addCountBin18.loopR c_6 7 1 cpref_7_4 c_6 = cr_7_4 :=
  cnt_loopR_step cRow7_3 crstep_7_4
set_option maxRecDepth 16384 in
private theorem cRow7_5 : addCountBin18.loopR c_6 7 1 cpref_7_5 c_6 = cr_7_5 :=
  cnt_loopR_step cRow7_4 crstep_7_5
set_option maxRecDepth 16384 in
private theorem cRow7_6 : addCountBin18.loopR c_6 7 1 cpref_7_6 c_6 = cr_7_6 :=
  cnt_loopR_step cRow7_5 crstep_7_6
set_option maxRecDepth 16384 in
private theorem cRow7_7 : addCountBin18.loopR c_6 7 1 cpref_7_7 c_6 = cr_7_7 :=
  cnt_loopR_step cRow7_6 crstep_7_7
set_option maxRecDepth 16384 in
private theorem cRow7_8 : addCountBin18.loopR c_6 7 1 cpref_7_8 c_6 = c_7 :=
  cnt_loopR_step cRow7_7 crstep_7_8
set_option maxRecDepth 16384 in
private theorem cState7 : runCountDp18 (bins18For 1) 7 919 = c_7 :=
  runCountDp18_oneBin_of_loopR cState6 cnonempty_7 crmax_7 ccoeffs_7 cRow7_8
set_option maxRecDepth 16384 in
private theorem cRow8_0 : addCountBin18.loopR c_7 8 1 cpref_8_0 c_7 = cr_8_0 :=
  crstep_8_0
set_option maxRecDepth 16384 in
private theorem cRow8_1 : addCountBin18.loopR c_7 8 1 cpref_8_1 c_7 = cr_8_1 :=
  cnt_loopR_step cRow8_0 crstep_8_1
set_option maxRecDepth 16384 in
private theorem cRow8_2 : addCountBin18.loopR c_7 8 1 cpref_8_2 c_7 = cr_8_2 :=
  cnt_loopR_step cRow8_1 crstep_8_2
set_option maxRecDepth 16384 in
private theorem cRow8_3 : addCountBin18.loopR c_7 8 1 cpref_8_3 c_7 = cr_8_3 :=
  cnt_loopR_step cRow8_2 crstep_8_3
set_option maxRecDepth 16384 in
private theorem cRow8_4 : addCountBin18.loopR c_7 8 1 cpref_8_4 c_7 = cr_8_4 :=
  cnt_loopR_step cRow8_3 crstep_8_4
set_option maxRecDepth 16384 in
private theorem cRow8_5 : addCountBin18.loopR c_7 8 1 cpref_8_5 c_7 = cr_8_5 :=
  cnt_loopR_step cRow8_4 crstep_8_5
set_option maxRecDepth 16384 in
private theorem cRow8_6 : addCountBin18.loopR c_7 8 1 cpref_8_6 c_7 = cr_8_6 :=
  cnt_loopR_step cRow8_5 crstep_8_6
set_option maxRecDepth 16384 in
private theorem cRow8_7 : addCountBin18.loopR c_7 8 1 cpref_8_7 c_7 = c_8 :=
  cnt_loopR_step cRow8_6 crstep_8_7
set_option maxRecDepth 16384 in
private theorem cState8 : runCountDp18 (bins18For 1) 8 919 = c_8 :=
  runCountDp18_oneBin_of_loopR cState7 cnonempty_8 crmax_8 ccoeffs_8 cRow8_7
set_option maxRecDepth 16384 in
private theorem cRow9_0 : addCountBin18.loopR c_8 9 1 cpref_9_0 c_8 = cr_9_0 :=
  crstep_9_0
set_option maxRecDepth 16384 in
private theorem cRow9_1 : addCountBin18.loopR c_8 9 1 cpref_9_1 c_8 = cr_9_1 :=
  cnt_loopR_step cRow9_0 crstep_9_1
set_option maxRecDepth 16384 in
private theorem cRow9_2 : addCountBin18.loopR c_8 9 1 cpref_9_2 c_8 = cr_9_2 :=
  cnt_loopR_step cRow9_1 crstep_9_2
set_option maxRecDepth 16384 in
private theorem cRow9_3 : addCountBin18.loopR c_8 9 1 cpref_9_3 c_8 = cr_9_3 :=
  cnt_loopR_step cRow9_2 crstep_9_3
set_option maxRecDepth 16384 in
private theorem cRow9_4 : addCountBin18.loopR c_8 9 1 cpref_9_4 c_8 = cr_9_4 :=
  cnt_loopR_step cRow9_3 crstep_9_4
set_option maxRecDepth 16384 in
private theorem cRow9_5 : addCountBin18.loopR c_8 9 1 cpref_9_5 c_8 = cr_9_5 :=
  cnt_loopR_step cRow9_4 crstep_9_5
set_option maxRecDepth 16384 in
private theorem cRow9_6 : addCountBin18.loopR c_8 9 1 cpref_9_6 c_8 = c_9 :=
  cnt_loopR_step cRow9_5 crstep_9_6
set_option maxRecDepth 16384 in
private theorem cState9 : runCountDp18 (bins18For 1) 9 919 = c_9 :=
  runCountDp18_oneBin_of_loopR cState8 cnonempty_9 crmax_9 ccoeffs_9 cRow9_6
set_option maxRecDepth 16384 in
private theorem cRow10_0 : addCountBin18.loopR c_9 10 1 cpref_10_0 c_9 = cr_10_0 :=
  crstep_10_0
set_option maxRecDepth 16384 in
private theorem cRow10_1 : addCountBin18.loopR c_9 10 1 cpref_10_1 c_9 = cr_10_1 :=
  cnt_loopR_step cRow10_0 crstep_10_1
set_option maxRecDepth 16384 in
private theorem cRow10_2 : addCountBin18.loopR c_9 10 1 cpref_10_2 c_9 = cr_10_2 :=
  cnt_loopR_step cRow10_1 crstep_10_2
set_option maxRecDepth 16384 in
private theorem cRow10_3 : addCountBin18.loopR c_9 10 1 cpref_10_3 c_9 = cr_10_3 :=
  cnt_loopR_step cRow10_2 crstep_10_3
set_option maxRecDepth 16384 in
private theorem cRow10_4 : addCountBin18.loopR c_9 10 1 cpref_10_4 c_9 = cr_10_4 :=
  cnt_loopR_step cRow10_3 crstep_10_4
set_option maxRecDepth 16384 in
private theorem cRow10_5 : addCountBin18.loopR c_9 10 1 cpref_10_5 c_9 = c_10 :=
  cnt_loopR_step cRow10_4 crstep_10_5
set_option maxRecDepth 16384 in
private theorem cState10 : runCountDp18 (bins18For 1) 10 919 = c_10 :=
  runCountDp18_oneBin_of_loopR cState9 cnonempty_10 crmax_10 ccoeffs_10 cRow10_5
set_option maxRecDepth 16384 in
private theorem cRow11_0 : addCountBin18.loopR c_10 11 1 cpref_11_0 c_10 = cr_11_0 :=
  crstep_11_0
set_option maxRecDepth 16384 in
private theorem cRow11_1 : addCountBin18.loopR c_10 11 1 cpref_11_1 c_10 = cr_11_1 :=
  cnt_loopR_step cRow11_0 crstep_11_1
set_option maxRecDepth 16384 in
private theorem cRow11_2 : addCountBin18.loopR c_10 11 1 cpref_11_2 c_10 = cr_11_2 :=
  cnt_loopR_step cRow11_1 crstep_11_2
set_option maxRecDepth 16384 in
private theorem cRow11_3 : addCountBin18.loopR c_10 11 1 cpref_11_3 c_10 = cr_11_3 :=
  cnt_loopR_step cRow11_2 crstep_11_3
set_option maxRecDepth 16384 in
private theorem cRow11_4 : addCountBin18.loopR c_10 11 1 cpref_11_4 c_10 = cr_11_4 :=
  cnt_loopR_step cRow11_3 crstep_11_4
set_option maxRecDepth 16384 in
private theorem cRow11_5 : addCountBin18.loopR c_10 11 1 cpref_11_5 c_10 = c_11 :=
  cnt_loopR_step cRow11_4 crstep_11_5
set_option maxRecDepth 16384 in
private theorem cState11 : runCountDp18 (bins18For 1) 11 919 = c_11 :=
  runCountDp18_oneBin_of_loopR cState10 cnonempty_11 crmax_11 ccoeffs_11 cRow11_5
set_option maxRecDepth 16384 in
private theorem cRow12_0 : addCountBin18.loopR c_11 12 1 cpref_12_0 c_11 = cr_12_0 :=
  crstep_12_0
set_option maxRecDepth 16384 in
private theorem cRow12_1 : addCountBin18.loopR c_11 12 1 cpref_12_1 c_11 = cr_12_1 :=
  cnt_loopR_step cRow12_0 crstep_12_1
set_option maxRecDepth 16384 in
private theorem cRow12_2 : addCountBin18.loopR c_11 12 1 cpref_12_2 c_11 = cr_12_2 :=
  cnt_loopR_step cRow12_1 crstep_12_2
set_option maxRecDepth 16384 in
private theorem cRow12_3 : addCountBin18.loopR c_11 12 1 cpref_12_3 c_11 = cr_12_3 :=
  cnt_loopR_step cRow12_2 crstep_12_3
set_option maxRecDepth 16384 in
private theorem cRow12_4 : addCountBin18.loopR c_11 12 1 cpref_12_4 c_11 = c_12 :=
  cnt_loopR_step cRow12_3 crstep_12_4
set_option maxRecDepth 16384 in
private theorem cState12 : runCountDp18 (bins18For 1) 12 919 = c_12 :=
  runCountDp18_oneBin_of_loopR cState11 cnonempty_12 crmax_12 ccoeffs_12 cRow12_4
set_option maxRecDepth 16384 in
private theorem cRow13_0 : addCountBin18.loopR c_12 13 1 cpref_13_0 c_12 = cr_13_0 :=
  crstep_13_0
set_option maxRecDepth 16384 in
private theorem cRow13_1 : addCountBin18.loopR c_12 13 1 cpref_13_1 c_12 = cr_13_1 :=
  cnt_loopR_step cRow13_0 crstep_13_1
set_option maxRecDepth 16384 in
private theorem cRow13_2 : addCountBin18.loopR c_12 13 1 cpref_13_2 c_12 = cr_13_2 :=
  cnt_loopR_step cRow13_1 crstep_13_2
set_option maxRecDepth 16384 in
private theorem cRow13_3 : addCountBin18.loopR c_12 13 1 cpref_13_3 c_12 = cr_13_3 :=
  cnt_loopR_step cRow13_2 crstep_13_3
set_option maxRecDepth 16384 in
private theorem cRow13_4 : addCountBin18.loopR c_12 13 1 cpref_13_4 c_12 = c_13 :=
  cnt_loopR_step cRow13_3 crstep_13_4
set_option maxRecDepth 16384 in
private theorem cState13 : runCountDp18 (bins18For 1) 13 919 = c_13 :=
  runCountDp18_oneBin_of_loopR cState12 cnonempty_13 crmax_13 ccoeffs_13 cRow13_4
set_option maxRecDepth 16384 in
private theorem cRow14_0 : addCountBin18.loopR c_13 14 1 cpref_14_0 c_13 = cr_14_0 :=
  crstep_14_0
set_option maxRecDepth 16384 in
private theorem cRow14_1 : addCountBin18.loopR c_13 14 1 cpref_14_1 c_13 = cr_14_1 :=
  cnt_loopR_step cRow14_0 crstep_14_1
set_option maxRecDepth 16384 in
private theorem cRow14_2 : addCountBin18.loopR c_13 14 1 cpref_14_2 c_13 = cr_14_2 :=
  cnt_loopR_step cRow14_1 crstep_14_2
set_option maxRecDepth 16384 in
private theorem cRow14_3 : addCountBin18.loopR c_13 14 1 cpref_14_3 c_13 = cr_14_3 :=
  cnt_loopR_step cRow14_2 crstep_14_3
set_option maxRecDepth 16384 in
private theorem cRow14_4 : addCountBin18.loopR c_13 14 1 cpref_14_4 c_13 = c_14 :=
  cnt_loopR_step cRow14_3 crstep_14_4
set_option maxRecDepth 16384 in
private theorem cState14 : runCountDp18 (bins18For 1) 14 919 = c_14 :=
  runCountDp18_oneBin_of_loopR cState13 cnonempty_14 crmax_14 ccoeffs_14 cRow14_4
set_option maxRecDepth 16384 in
private theorem cRow15_0 : addCountBin18.loopR c_14 15 1 cpref_15_0 c_14 = cr_15_0 :=
  crstep_15_0
set_option maxRecDepth 16384 in
private theorem cRow15_1 : addCountBin18.loopR c_14 15 1 cpref_15_1 c_14 = cr_15_1 :=
  cnt_loopR_step cRow15_0 crstep_15_1
set_option maxRecDepth 16384 in
private theorem cRow15_2 : addCountBin18.loopR c_14 15 1 cpref_15_2 c_14 = cr_15_2 :=
  cnt_loopR_step cRow15_1 crstep_15_2
set_option maxRecDepth 16384 in
private theorem cRow15_3 : addCountBin18.loopR c_14 15 1 cpref_15_3 c_14 = c_15 :=
  cnt_loopR_step cRow15_2 crstep_15_3
set_option maxRecDepth 16384 in
private theorem cState15 : runCountDp18 (bins18For 1) 15 919 = c_15 :=
  runCountDp18_oneBin_of_loopR cState14 cnonempty_15 crmax_15 ccoeffs_15 cRow15_3
set_option maxRecDepth 16384 in
private theorem cRow16_0 : addCountBin18.loopR c_15 16 1 cpref_16_0 c_15 = cr_16_0 :=
  crstep_16_0
set_option maxRecDepth 16384 in
private theorem cRow16_1 : addCountBin18.loopR c_15 16 1 cpref_16_1 c_15 = cr_16_1 :=
  cnt_loopR_step cRow16_0 crstep_16_1
set_option maxRecDepth 16384 in
private theorem cRow16_2 : addCountBin18.loopR c_15 16 1 cpref_16_2 c_15 = cr_16_2 :=
  cnt_loopR_step cRow16_1 crstep_16_2
set_option maxRecDepth 16384 in
private theorem cRow16_3 : addCountBin18.loopR c_15 16 1 cpref_16_3 c_15 = c_16 :=
  cnt_loopR_step cRow16_2 crstep_16_3
set_option maxRecDepth 16384 in
private theorem cState16 : runCountDp18 (bins18For 1) 16 919 = c_16 :=
  runCountDp18_oneBin_of_loopR cState15 cnonempty_16 crmax_16 ccoeffs_16 cRow16_3
set_option maxRecDepth 16384 in
private theorem cRow17_0 : addCountBin18.loopR c_16 17 1 cpref_17_0 c_16 = cr_17_0 :=
  crstep_17_0
set_option maxRecDepth 16384 in
private theorem cRow17_1 : addCountBin18.loopR c_16 17 1 cpref_17_1 c_16 = cr_17_1 :=
  cnt_loopR_step cRow17_0 crstep_17_1
set_option maxRecDepth 16384 in
private theorem cRow17_2 : addCountBin18.loopR c_16 17 1 cpref_17_2 c_16 = cr_17_2 :=
  cnt_loopR_step cRow17_1 crstep_17_2
set_option maxRecDepth 16384 in
private theorem cRow17_3 : addCountBin18.loopR c_16 17 1 cpref_17_3 c_16 = c_17 :=
  cnt_loopR_step cRow17_2 crstep_17_3
set_option maxRecDepth 16384 in
private theorem cState17 : runCountDp18 (bins18For 1) 17 919 = c_17 :=
  runCountDp18_oneBin_of_loopR cState16 cnonempty_17 crmax_17 ccoeffs_17 cRow17_3
set_option maxRecDepth 16384 in
private theorem cRow18_0 : addCountBin18.loopR c_17 18 1 cpref_18_0 c_17 = cr_18_0 :=
  crstep_18_0
set_option maxRecDepth 16384 in
private theorem cRow18_1 : addCountBin18.loopR c_17 18 1 cpref_18_1 c_17 = cr_18_1 :=
  cnt_loopR_step cRow18_0 crstep_18_1
set_option maxRecDepth 16384 in
private theorem cRow18_2 : addCountBin18.loopR c_17 18 1 cpref_18_2 c_17 = cr_18_2 :=
  cnt_loopR_step cRow18_1 crstep_18_2
set_option maxRecDepth 16384 in
private theorem cRow18_3 : addCountBin18.loopR c_17 18 1 cpref_18_3 c_17 = c_18 :=
  cnt_loopR_step cRow18_2 crstep_18_3
set_option maxRecDepth 16384 in
private theorem cState18 : runCountDp18 (bins18For 1) 18 919 = c_18 :=
  runCountDp18_oneBin_of_loopR cState17 cnonempty_18 crmax_18 ccoeffs_18 cRow18_3
set_option maxRecDepth 16384 in
private theorem cRow19_0 : addCountBin18.loopR c_18 19 1 cpref_19_0 c_18 = cr_19_0 :=
  crstep_19_0
set_option maxRecDepth 16384 in
private theorem cRow19_1 : addCountBin18.loopR c_18 19 1 cpref_19_1 c_18 = cr_19_1 :=
  cnt_loopR_step cRow19_0 crstep_19_1
set_option maxRecDepth 16384 in
private theorem cRow19_2 : addCountBin18.loopR c_18 19 1 cpref_19_2 c_18 = cr_19_2 :=
  cnt_loopR_step cRow19_1 crstep_19_2
set_option maxRecDepth 16384 in
private theorem cRow19_3 : addCountBin18.loopR c_18 19 1 cpref_19_3 c_18 = c_19 :=
  cnt_loopR_step cRow19_2 crstep_19_3
set_option maxRecDepth 16384 in
private theorem cState19 : runCountDp18 (bins18For 1) 19 919 = c_19 :=
  runCountDp18_oneBin_of_loopR cState18 cnonempty_19 crmax_19 ccoeffs_19 cRow19_3
set_option maxRecDepth 16384 in
private theorem cRow20_0 : addCountBin18.loopR c_19 20 1 cpref_20_0 c_19 = cr_20_0 :=
  crstep_20_0
set_option maxRecDepth 16384 in
private theorem cRow20_1 : addCountBin18.loopR c_19 20 1 cpref_20_1 c_19 = cr_20_1 :=
  cnt_loopR_step cRow20_0 crstep_20_1
set_option maxRecDepth 16384 in
private theorem cRow20_2 : addCountBin18.loopR c_19 20 1 cpref_20_2 c_19 = c_20 :=
  cnt_loopR_step cRow20_1 crstep_20_2
set_option maxRecDepth 16384 in
private theorem cState20 : runCountDp18 (bins18For 1) 20 919 = c_20 :=
  runCountDp18_oneBin_of_loopR cState19 cnonempty_20 crmax_20 ccoeffs_20 cRow20_2
set_option maxRecDepth 16384 in
private theorem cRow21_0 : addCountBin18.loopR c_20 21 1 cpref_21_0 c_20 = cr_21_0 :=
  crstep_21_0
set_option maxRecDepth 16384 in
private theorem cRow21_1 : addCountBin18.loopR c_20 21 1 cpref_21_1 c_20 = cr_21_1 :=
  cnt_loopR_step cRow21_0 crstep_21_1
set_option maxRecDepth 16384 in
private theorem cRow21_2 : addCountBin18.loopR c_20 21 1 cpref_21_2 c_20 = c_21 :=
  cnt_loopR_step cRow21_1 crstep_21_2
set_option maxRecDepth 16384 in
private theorem cState21 : runCountDp18 (bins18For 1) 21 919 = c_21 :=
  runCountDp18_oneBin_of_loopR cState20 cnonempty_21 crmax_21 ccoeffs_21 cRow21_2
set_option maxRecDepth 16384 in
private theorem cRow22_0 : addCountBin18.loopR c_21 22 1 cpref_22_0 c_21 = cr_22_0 :=
  crstep_22_0
set_option maxRecDepth 16384 in
private theorem cRow22_1 : addCountBin18.loopR c_21 22 1 cpref_22_1 c_21 = cr_22_1 :=
  cnt_loopR_step cRow22_0 crstep_22_1
set_option maxRecDepth 16384 in
private theorem cRow22_2 : addCountBin18.loopR c_21 22 1 cpref_22_2 c_21 = c_22 :=
  cnt_loopR_step cRow22_1 crstep_22_2
set_option maxRecDepth 16384 in
private theorem cState22 : runCountDp18 (bins18For 1) 22 919 = c_22 :=
  runCountDp18_oneBin_of_loopR cState21 cnonempty_22 crmax_22 ccoeffs_22 cRow22_2
set_option maxRecDepth 16384 in
private theorem cRow23_0 : addCountBin18.loopR c_22 23 1 cpref_23_0 c_22 = cr_23_0 :=
  crstep_23_0
set_option maxRecDepth 16384 in
private theorem cRow23_1 : addCountBin18.loopR c_22 23 1 cpref_23_1 c_22 = cr_23_1 :=
  cnt_loopR_step cRow23_0 crstep_23_1
set_option maxRecDepth 16384 in
private theorem cRow23_2 : addCountBin18.loopR c_22 23 1 cpref_23_2 c_22 = c_23 :=
  cnt_loopR_step cRow23_1 crstep_23_2
set_option maxRecDepth 16384 in
private theorem cState23 : runCountDp18 (bins18For 1) 23 919 = c_23 :=
  runCountDp18_oneBin_of_loopR cState22 cnonempty_23 crmax_23 ccoeffs_23 cRow23_2
set_option maxRecDepth 16384 in
private theorem cRow24_0 : addCountBin18.loopR c_23 24 1 cpref_24_0 c_23 = cr_24_0 :=
  crstep_24_0
set_option maxRecDepth 16384 in
private theorem cRow24_1 : addCountBin18.loopR c_23 24 1 cpref_24_1 c_23 = cr_24_1 :=
  cnt_loopR_step cRow24_0 crstep_24_1
set_option maxRecDepth 16384 in
private theorem cRow24_2 : addCountBin18.loopR c_23 24 1 cpref_24_2 c_23 = c_24 :=
  cnt_loopR_step cRow24_1 crstep_24_2
set_option maxRecDepth 16384 in
private theorem cState24 : runCountDp18 (bins18For 1) 24 919 = c_24 :=
  runCountDp18_oneBin_of_loopR cState23 cnonempty_24 crmax_24 ccoeffs_24 cRow24_2
set_option maxRecDepth 16384 in
private theorem cRow25_0 : addCountBin18.loopR c_24 25 1 cpref_25_0 c_24 = cr_25_0 :=
  crstep_25_0
set_option maxRecDepth 16384 in
private theorem cRow25_1 : addCountBin18.loopR c_24 25 1 cpref_25_1 c_24 = cr_25_1 :=
  cnt_loopR_step cRow25_0 crstep_25_1
set_option maxRecDepth 16384 in
private theorem cRow25_2 : addCountBin18.loopR c_24 25 1 cpref_25_2 c_24 = c_25 :=
  cnt_loopR_step cRow25_1 crstep_25_2
set_option maxRecDepth 16384 in
private theorem cState25 : runCountDp18 (bins18For 1) 25 919 = c_25 :=
  runCountDp18_oneBin_of_loopR cState24 cnonempty_25 crmax_25 ccoeffs_25 cRow25_2
set_option maxRecDepth 16384 in
private theorem cRow26_0 : addCountBin18.loopR c_25 26 1 cpref_26_0 c_25 = cr_26_0 :=
  crstep_26_0
set_option maxRecDepth 16384 in
private theorem cRow26_1 : addCountBin18.loopR c_25 26 1 cpref_26_1 c_25 = cr_26_1 :=
  cnt_loopR_step cRow26_0 crstep_26_1
set_option maxRecDepth 16384 in
private theorem cRow26_2 : addCountBin18.loopR c_25 26 1 cpref_26_2 c_25 = c_26 :=
  cnt_loopR_step cRow26_1 crstep_26_2
set_option maxRecDepth 16384 in
private theorem cState26 : runCountDp18 (bins18For 1) 26 919 = c_26 :=
  runCountDp18_oneBin_of_loopR cState25 cnonempty_26 crmax_26 ccoeffs_26 cRow26_2
set_option maxRecDepth 16384 in
private theorem cRow27_0 : addCountBin18.loopR c_26 27 1 cpref_27_0 c_26 = cr_27_0 :=
  crstep_27_0
set_option maxRecDepth 16384 in
private theorem cRow27_1 : addCountBin18.loopR c_26 27 1 cpref_27_1 c_26 = cr_27_1 :=
  cnt_loopR_step cRow27_0 crstep_27_1
set_option maxRecDepth 16384 in
private theorem cRow27_2 : addCountBin18.loopR c_26 27 1 cpref_27_2 c_26 = c_27 :=
  cnt_loopR_step cRow27_1 crstep_27_2
set_option maxRecDepth 16384 in
private theorem cState27 : runCountDp18 (bins18For 1) 27 919 = c_27 :=
  runCountDp18_oneBin_of_loopR cState26 cnonempty_27 crmax_27 ccoeffs_27 cRow27_2
set_option maxRecDepth 16384 in
private theorem cRow28_0 : addCountBin18.loopR c_27 28 1 cpref_28_0 c_27 = cr_28_0 :=
  crstep_28_0
set_option maxRecDepth 16384 in
private theorem cRow28_1 : addCountBin18.loopR c_27 28 1 cpref_28_1 c_27 = c_28 :=
  cnt_loopR_step cRow28_0 crstep_28_1
set_option maxRecDepth 16384 in
private theorem cState28 : runCountDp18 (bins18For 1) 28 919 = c_28 :=
  runCountDp18_oneBin_of_loopR cState27 cnonempty_28 crmax_28 ccoeffs_28 cRow28_1
set_option maxRecDepth 16384 in
private theorem cRow29_0 : addCountBin18.loopR c_28 29 1 cpref_29_0 c_28 = cr_29_0 :=
  crstep_29_0
set_option maxRecDepth 16384 in
private theorem cRow29_1 : addCountBin18.loopR c_28 29 1 cpref_29_1 c_28 = c_29 :=
  cnt_loopR_step cRow29_0 crstep_29_1
set_option maxRecDepth 16384 in
private theorem cState29 : runCountDp18 (bins18For 1) 29 919 = c_29 :=
  runCountDp18_oneBin_of_loopR cState28 cnonempty_29 crmax_29 ccoeffs_29 cRow29_1
set_option maxRecDepth 16384 in
private theorem cRow30_0 : addCountBin18.loopR c_29 30 1 cpref_30_0 c_29 = cr_30_0 :=
  crstep_30_0
set_option maxRecDepth 16384 in
private theorem cRow30_1 : addCountBin18.loopR c_29 30 1 cpref_30_1 c_29 = c_30 :=
  cnt_loopR_step cRow30_0 crstep_30_1
set_option maxRecDepth 16384 in
private theorem cState30 : runCountDp18 (bins18For 1) 30 919 = c_30 :=
  runCountDp18_oneBin_of_loopR cState29 cnonempty_30 crmax_30 ccoeffs_30 cRow30_1
set_option maxRecDepth 16384 in
private theorem cRow31_0 : addCountBin18.loopR c_30 31 1 cpref_31_0 c_30 = cr_31_0 :=
  crstep_31_0
set_option maxRecDepth 16384 in
private theorem cRow31_1 : addCountBin18.loopR c_30 31 1 cpref_31_1 c_30 = c_31 :=
  cnt_loopR_step cRow31_0 crstep_31_1
set_option maxRecDepth 16384 in
private theorem cState31 : runCountDp18 (bins18For 1) 31 919 = c_31 :=
  runCountDp18_oneBin_of_loopR cState30 cnonempty_31 crmax_31 ccoeffs_31 cRow31_1
set_option maxRecDepth 16384 in
private theorem cRow32_0 : addCountBin18.loopR c_31 32 1 cpref_32_0 c_31 = cr_32_0 :=
  crstep_32_0
set_option maxRecDepth 16384 in
private theorem cRow32_1 : addCountBin18.loopR c_31 32 1 cpref_32_1 c_31 = c_32 :=
  cnt_loopR_step cRow32_0 crstep_32_1
set_option maxRecDepth 16384 in
private theorem cState32 : runCountDp18 (bins18For 1) 32 919 = c_32 :=
  runCountDp18_oneBin_of_loopR cState31 cnonempty_32 crmax_32 ccoeffs_32 cRow32_1
set_option maxRecDepth 16384 in
private theorem cRow33_0 : addCountBin18.loopR c_32 33 1 cpref_33_0 c_32 = cr_33_0 :=
  crstep_33_0
set_option maxRecDepth 16384 in
private theorem cRow33_1 : addCountBin18.loopR c_32 33 1 cpref_33_1 c_32 = c_33 :=
  cnt_loopR_step cRow33_0 crstep_33_1
set_option maxRecDepth 16384 in
private theorem cState33 : runCountDp18 (bins18For 1) 33 919 = c_33 :=
  runCountDp18_oneBin_of_loopR cState32 cnonempty_33 crmax_33 ccoeffs_33 cRow33_1
set_option maxRecDepth 16384 in
private theorem cRow34_0 : addCountBin18.loopR c_33 34 1 cpref_34_0 c_33 = cr_34_0 :=
  crstep_34_0
set_option maxRecDepth 16384 in
private theorem cRow34_1 : addCountBin18.loopR c_33 34 1 cpref_34_1 c_33 = c_34 :=
  cnt_loopR_step cRow34_0 crstep_34_1
set_option maxRecDepth 16384 in
private theorem cState34 : runCountDp18 (bins18For 1) 34 919 = c_34 :=
  runCountDp18_oneBin_of_loopR cState33 cnonempty_34 crmax_34 ccoeffs_34 cRow34_1
set_option maxRecDepth 16384 in
private theorem cRow35_0 : addCountBin18.loopR c_34 35 1 cpref_35_0 c_34 = cr_35_0 :=
  crstep_35_0
set_option maxRecDepth 16384 in
private theorem cRow35_1 : addCountBin18.loopR c_34 35 1 cpref_35_1 c_34 = c_35 :=
  cnt_loopR_step cRow35_0 crstep_35_1
set_option maxRecDepth 16384 in
private theorem cState35 : runCountDp18 (bins18For 1) 35 919 = c_35 :=
  runCountDp18_oneBin_of_loopR cState34 cnonempty_35 crmax_35 ccoeffs_35 cRow35_1
set_option maxRecDepth 16384 in
private theorem cRow36_0 : addCountBin18.loopR c_35 36 1 cpref_36_0 c_35 = cr_36_0 :=
  crstep_36_0
set_option maxRecDepth 16384 in
private theorem cRow36_1 : addCountBin18.loopR c_35 36 1 cpref_36_1 c_35 = c_36 :=
  cnt_loopR_step cRow36_0 crstep_36_1
set_option maxRecDepth 16384 in
private theorem cState36 : runCountDp18 (bins18For 1) 36 919 = c_36 :=
  runCountDp18_oneBin_of_loopR cState35 cnonempty_36 crmax_36 ccoeffs_36 cRow36_1
set_option maxRecDepth 16384 in
private theorem cRow37_0 : addCountBin18.loopR c_36 37 1 cpref_37_0 c_36 = cr_37_0 :=
  crstep_37_0
set_option maxRecDepth 16384 in
private theorem cRow37_1 : addCountBin18.loopR c_36 37 1 cpref_37_1 c_36 = c_37 :=
  cnt_loopR_step cRow37_0 crstep_37_1
set_option maxRecDepth 16384 in
private theorem cState37 : runCountDp18 (bins18For 1) 37 919 = c_37 :=
  runCountDp18_oneBin_of_loopR cState36 cnonempty_37 crmax_37 ccoeffs_37 cRow37_1
set_option maxRecDepth 16384 in
private theorem cRow38_0 : addCountBin18.loopR c_37 38 1 cpref_38_0 c_37 = cr_38_0 :=
  crstep_38_0
set_option maxRecDepth 16384 in
private theorem cRow38_1 : addCountBin18.loopR c_37 38 1 cpref_38_1 c_37 = c_38 :=
  cnt_loopR_step cRow38_0 crstep_38_1
set_option maxRecDepth 16384 in
private theorem cState38 : runCountDp18 (bins18For 1) 38 919 = c_38 :=
  runCountDp18_oneBin_of_loopR cState37 cnonempty_38 crmax_38 ccoeffs_38 cRow38_1
set_option maxRecDepth 16384 in
private theorem cRow39_0 : addCountBin18.loopR c_38 39 1 cpref_39_0 c_38 = cr_39_0 :=
  crstep_39_0
set_option maxRecDepth 16384 in
private theorem cRow39_1 : addCountBin18.loopR c_38 39 1 cpref_39_1 c_38 = c_39 :=
  cnt_loopR_step cRow39_0 crstep_39_1
set_option maxRecDepth 16384 in
private theorem cState39 : runCountDp18 (bins18For 1) 39 919 = c_39 :=
  runCountDp18_oneBin_of_loopR cState38 cnonempty_39 crmax_39 ccoeffs_39 cRow39_1
set_option maxRecDepth 16384 in
private theorem cRow40_0 : addCountBin18.loopR c_39 40 1 cpref_40_0 c_39 = cr_40_0 :=
  crstep_40_0
set_option maxRecDepth 16384 in
private theorem cRow40_1 : addCountBin18.loopR c_39 40 1 cpref_40_1 c_39 = c_40 :=
  cnt_loopR_step cRow40_0 crstep_40_1
set_option maxRecDepth 16384 in
private theorem cState40 : runCountDp18 (bins18For 1) 40 919 = c_40 :=
  runCountDp18_oneBin_of_loopR cState39 cnonempty_40 crmax_40 ccoeffs_40 cRow40_1
set_option maxRecDepth 16384 in
private theorem cRow41_0 : addCountBin18.loopR c_40 41 1 cpref_41_0 c_40 = cr_41_0 :=
  crstep_41_0
set_option maxRecDepth 16384 in
private theorem cRow41_1 : addCountBin18.loopR c_40 41 1 cpref_41_1 c_40 = c_41 :=
  cnt_loopR_step cRow41_0 crstep_41_1
set_option maxRecDepth 16384 in
private theorem cState41 : runCountDp18 (bins18For 1) 41 919 = c_41 :=
  runCountDp18_oneBin_of_loopR cState40 cnonempty_41 crmax_41 ccoeffs_41 cRow41_1
set_option maxRecDepth 16384 in
private theorem cRow42_0 : addCountBin18.loopR c_41 42 1 cpref_42_0 c_41 = cr_42_0 :=
  crstep_42_0
set_option maxRecDepth 16384 in
private theorem cRow42_1 : addCountBin18.loopR c_41 42 1 cpref_42_1 c_41 = c_42 :=
  cnt_loopR_step cRow42_0 crstep_42_1
set_option maxRecDepth 16384 in
private theorem cState42 : runCountDp18 (bins18For 1) 42 919 = c_42 :=
  runCountDp18_oneBin_of_loopR cState41 cnonempty_42 crmax_42 ccoeffs_42 cRow42_1
set_option maxRecDepth 16384 in
private theorem cRow43_0 : addCountBin18.loopR c_42 43 1 cpref_43_0 c_42 = cr_43_0 :=
  crstep_43_0
set_option maxRecDepth 16384 in
private theorem cRow43_1 : addCountBin18.loopR c_42 43 1 cpref_43_1 c_42 = c_43 :=
  cnt_loopR_step cRow43_0 crstep_43_1
set_option maxRecDepth 16384 in
private theorem cState43 : runCountDp18 (bins18For 1) 43 919 = c_43 :=
  runCountDp18_oneBin_of_loopR cState42 cnonempty_43 crmax_43 ccoeffs_43 cRow43_1
set_option maxRecDepth 16384 in
private theorem cRow44_0 : addCountBin18.loopR c_43 44 1 cpref_44_0 c_43 = cr_44_0 :=
  crstep_44_0
set_option maxRecDepth 16384 in
private theorem cRow44_1 : addCountBin18.loopR c_43 44 1 cpref_44_1 c_43 = c_44 :=
  cnt_loopR_step cRow44_0 crstep_44_1
set_option maxRecDepth 16384 in
private theorem cState44 : runCountDp18 (bins18For 1) 44 919 = c_44 :=
  runCountDp18_oneBin_of_loopR cState43 cnonempty_44 crmax_44 ccoeffs_44 cRow44_1
set_option maxRecDepth 16384 in
private theorem cRow45_0 : addCountBin18.loopR c_44 45 1 cpref_45_0 c_44 = cr_45_0 :=
  crstep_45_0
set_option maxRecDepth 16384 in
private theorem cRow45_1 : addCountBin18.loopR c_44 45 1 cpref_45_1 c_44 = c_45 :=
  cnt_loopR_step cRow45_0 crstep_45_1
set_option maxRecDepth 16384 in
private theorem cState45 : runCountDp18 (bins18For 1) 45 919 = c_45 :=
  runCountDp18_oneBin_of_loopR cState44 cnonempty_45 crmax_45 ccoeffs_45 cRow45_1
set_option maxRecDepth 16384 in
private theorem cRow46_0 : addCountBin18.loopR c_45 46 1 cpref_46_0 c_45 = cr_46_0 :=
  crstep_46_0
set_option maxRecDepth 16384 in
private theorem cRow46_1 : addCountBin18.loopR c_45 46 1 cpref_46_1 c_45 = c_46 :=
  cnt_loopR_step cRow46_0 crstep_46_1
set_option maxRecDepth 16384 in
private theorem cState46 : runCountDp18 (bins18For 1) 46 919 = c_46 :=
  runCountDp18_oneBin_of_loopR cState45 cnonempty_46 crmax_46 ccoeffs_46 cRow46_1
set_option maxRecDepth 16384 in
private theorem cRow47_0 : addCountBin18.loopR c_46 47 1 cpref_47_0 c_46 = cr_47_0 :=
  crstep_47_0
set_option maxRecDepth 16384 in
private theorem cRow47_1 : addCountBin18.loopR c_46 47 1 cpref_47_1 c_46 = c_47 :=
  cnt_loopR_step cRow47_0 crstep_47_1
set_option maxRecDepth 16384 in
private theorem cState47 : runCountDp18 (bins18For 1) 47 919 = c_47 :=
  runCountDp18_oneBin_of_loopR cState46 cnonempty_47 crmax_47 ccoeffs_47 cRow47_1
set_option maxRecDepth 16384 in
private theorem cRow48_0 : addCountBin18.loopR c_47 48 1 cpref_48_0 c_47 = cr_48_0 :=
  crstep_48_0
set_option maxRecDepth 16384 in
private theorem cRow48_1 : addCountBin18.loopR c_47 48 1 cpref_48_1 c_47 = c_48 :=
  cnt_loopR_step cRow48_0 crstep_48_1
set_option maxRecDepth 16384 in
private theorem cState48 : runCountDp18 (bins18For 1) 48 919 = c_48 :=
  runCountDp18_oneBin_of_loopR cState47 cnonempty_48 crmax_48 ccoeffs_48 cRow48_1
set_option maxRecDepth 16384 in
private theorem cState49 : runCountDp18 (bins18For 1) 49 919 = c_49 :=
  runCountDp18_step (by decide) cState48 cstep_49
set_option maxRecDepth 16384 in
private theorem cState50 : runCountDp18 (bins18For 1) 50 919 = c_50 :=
  runCountDp18_step (by decide) cState49 cstep_50
set_option maxRecDepth 16384 in
private theorem cState51 : runCountDp18 (bins18For 1) 51 919 = c_51 :=
  runCountDp18_step (by decide) cState50 cstep_51
set_option maxRecDepth 16384 in
private theorem cState52 : runCountDp18 (bins18For 1) 52 919 = c_52 :=
  runCountDp18_step (by decide) cState51 cstep_52
set_option maxRecDepth 16384 in
private theorem cState53 : runCountDp18 (bins18For 1) 53 919 = c_53 :=
  runCountDp18_step (by decide) cState52 cstep_53
set_option maxRecDepth 16384 in
private theorem cState54 : runCountDp18 (bins18For 1) 54 919 = c_54 :=
  runCountDp18_step (by decide) cState53 cstep_54
set_option maxRecDepth 16384 in
private theorem cState55 : runCountDp18 (bins18For 1) 55 919 = c_55 :=
  runCountDp18_step (by decide) cState54 cstep_55
set_option maxRecDepth 16384 in
private theorem cState56 : runCountDp18 (bins18For 1) 56 919 = c_56 :=
  runCountDp18_step (by decide) cState55 cstep_56
set_option maxRecDepth 16384 in
private theorem cState57 : runCountDp18 (bins18For 1) 57 919 = c_57 :=
  runCountDp18_step (by decide) cState56 cstep_57
set_option maxRecDepth 16384 in
private theorem cState58 : runCountDp18 (bins18For 1) 58 919 = c_58 :=
  runCountDp18_step (by decide) cState57 cstep_58
set_option maxRecDepth 16384 in
private theorem cState59 : runCountDp18 (bins18For 1) 59 919 = c_59 :=
  runCountDp18_step (by decide) cState58 cstep_59
set_option maxRecDepth 16384 in
private theorem cState60 : runCountDp18 (bins18For 1) 60 919 = c_60 :=
  runCountDp18_step (by decide) cState59 cstep_60
set_option maxRecDepth 16384 in
private theorem cState61 : runCountDp18 (bins18For 1) 61 919 = c_61 :=
  runCountDp18_step (by decide) cState60 cstep_61
set_option maxRecDepth 16384 in
private theorem cState62 : runCountDp18 (bins18For 1) 62 919 = c_62 :=
  runCountDp18_step (by decide) cState61 cstep_62
set_option maxRecDepth 16384 in
private theorem cState63 : runCountDp18 (bins18For 1) 63 919 = c_63 :=
  runCountDp18_step (by decide) cState62 cstep_63
set_option maxRecDepth 16384 in
private theorem cState64 : runCountDp18 (bins18For 1) 64 919 = c_64 :=
  runCountDp18_step (by decide) cState63 cstep_64
set_option maxRecDepth 16384 in
private theorem cState65 : runCountDp18 (bins18For 1) 65 919 = c_65 :=
  runCountDp18_step (by decide) cState64 cstep_65
set_option maxRecDepth 16384 in
private theorem cState66 : runCountDp18 (bins18For 1) 66 919 = c_66 :=
  runCountDp18_step (by decide) cState65 cstep_66
set_option maxRecDepth 16384 in
private theorem cState67 : runCountDp18 (bins18For 1) 67 919 = c_67 :=
  runCountDp18_step (by decide) cState66 cstep_67
set_option maxRecDepth 16384 in
private theorem cState68 : runCountDp18 (bins18For 1) 68 919 = c_68 :=
  runCountDp18_step (by decide) cState67 cstep_68
set_option maxRecDepth 16384 in
private theorem cState69 : runCountDp18 (bins18For 1) 69 919 = c_69 :=
  runCountDp18_step (by decide) cState68 cstep_69
set_option maxRecDepth 16384 in
private theorem cState70 : runCountDp18 (bins18For 1) 70 919 = c_70 :=
  runCountDp18_step (by decide) cState69 cstep_70
set_option maxRecDepth 16384 in
private theorem cState71 : runCountDp18 (bins18For 1) 71 919 = c_71 :=
  runCountDp18_step (by decide) cState70 cstep_71
set_option maxRecDepth 16384 in
private theorem cState72 : runCountDp18 (bins18For 1) 72 919 = c_72 :=
  runCountDp18_step (by decide) cState71 cstep_72
set_option maxRecDepth 16384 in
private theorem cState73 : runCountDp18 (bins18For 1) 73 919 = c_73 :=
  runCountDp18_step (by decide) cState72 cstep_73
set_option maxRecDepth 16384 in
private theorem cState74 : runCountDp18 (bins18For 1) 74 919 = c_74 :=
  runCountDp18_step (by decide) cState73 cstep_74
set_option maxRecDepth 16384 in
private theorem cState75 : runCountDp18 (bins18For 1) 75 919 = c_75 :=
  runCountDp18_step (by decide) cState74 cstep_75
set_option maxRecDepth 16384 in
private theorem cState76 : runCountDp18 (bins18For 1) 76 919 = c_76 :=
  runCountDp18_step (by decide) cState75 cstep_76
set_option maxRecDepth 16384 in
private theorem cState77 : runCountDp18 (bins18For 1) 77 919 = c_77 :=
  runCountDp18_step (by decide) cState76 cstep_77
set_option maxRecDepth 16384 in
private theorem cState78 : runCountDp18 (bins18For 1) 78 919 = c_78 :=
  runCountDp18_step (by decide) cState77 cstep_78
set_option maxRecDepth 16384 in
private theorem cState79 : runCountDp18 (bins18For 1) 79 919 = c_79 :=
  runCountDp18_step (by decide) cState78 cstep_79
set_option maxRecDepth 16384 in
private theorem cState80 : runCountDp18 (bins18For 1) 80 919 = c_80 :=
  runCountDp18_step (by decide) cState79 cstep_80
set_option maxRecDepth 16384 in
private theorem cState81 : runCountDp18 (bins18For 1) 81 919 = c_81 :=
  runCountDp18_step (by decide) cState80 cstep_81
set_option maxRecDepth 16384 in
private theorem cState83 : runCountDp18 (bins18For 1) 83 919 = c_83 :=
  runCountDp18_step (by decide) cState81 cstep_83
set_option maxRecDepth 16384 in
private theorem cState85 : runCountDp18 (bins18For 1) 85 919 = c_85 :=
  runCountDp18_step (by decide) cState83 cstep_85
set_option maxRecDepth 16384 in
private theorem cState86 : runCountDp18 (bins18For 1) 86 919 = c_86 :=
  runCountDp18_step (by decide) cState85 cstep_86
set_option maxRecDepth 16384 in
private theorem cState87 : runCountDp18 (bins18For 1) 87 919 = c_87 :=
  runCountDp18_step (by decide) cState86 cstep_87

set_option maxRecDepth 16384 in
private theorem cState88 : runCountDp18 (bins18For 1) 88 919 = c_88 :=
  runCountDp18_step (by decide) cState87 cstep_88
set_option maxRecDepth 16384 in
private theorem cState90 : runCountDp18 (bins18For 1) 90 919 = c_90 :=
  runCountDp18_step (by decide) cState88 cstep_90
set_option maxRecDepth 16384 in
private theorem cState91 : runCountDp18 (bins18For 1) 91 919 = c_91 :=
  runCountDp18_step (by decide) cState90 cstep_91
set_option maxRecDepth 16384 in
private theorem cState93 : runCountDp18 (bins18For 1) 93 919 = c_93 :=
  runCountDp18_step (by decide) cState91 cstep_93
set_option maxRecDepth 16384 in
private theorem cState94 : runCountDp18 (bins18For 1) 94 919 = c_94 :=
  runCountDp18_step (by decide) cState93 cstep_94
set_option maxRecDepth 16384 in
private theorem cState96 : runCountDp18 (bins18For 1) 96 919 = c_96 :=
  runCountDp18_step (by decide) cState94 cstep_96
set_option maxRecDepth 16384 in
private theorem cState97 : runCountDp18 (bins18For 1) 97 919 = c_97 :=
  runCountDp18_step (by decide) cState96 cstep_97
set_option maxRecDepth 16384 in
private theorem cState99 : runCountDp18 (bins18For 1) 99 919 = c_99 :=
  runCountDp18_step (by decide) cState97 cstep_99
set_option maxRecDepth 16384 in
private theorem cState100 : runCountDp18 (bins18For 1) 100 919 = c_100 :=
  runCountDp18_step (by decide) cState99 cstep_100
set_option maxRecDepth 16384 in
private theorem cState102 : runCountDp18 (bins18For 1) 102 919 = c_102 :=
  runCountDp18_step (by decide) cState100 cstep_102
set_option maxRecDepth 16384 in
private theorem cState103 : runCountDp18 (bins18For 1) 103 919 = c_103 :=
  runCountDp18_step (by decide) cState102 cstep_103
set_option maxRecDepth 16384 in
private theorem cState105 : runCountDp18 (bins18For 1) 105 919 = c_105 :=
  runCountDp18_step (by decide) cState103 cstep_105
set_option maxRecDepth 16384 in
private theorem cState106 : runCountDp18 (bins18For 1) 106 919 = c_106 :=
  runCountDp18_step (by decide) cState105 cstep_106
set_option maxRecDepth 16384 in
private theorem cState108 : runCountDp18 (bins18For 1) 108 919 = c_108 :=
  runCountDp18_step (by decide) cState106 cstep_108
set_option maxRecDepth 16384 in
private theorem cState109 : runCountDp18 (bins18For 1) 109 919 = c_109 :=
  runCountDp18_step (by decide) cState108 cstep_109
set_option maxRecDepth 16384 in
private theorem cState111 : runCountDp18 (bins18For 1) 111 919 = c_111 :=
  runCountDp18_step (by decide) cState109 cstep_111
set_option maxRecDepth 16384 in
private theorem cState113 : runCountDp18 (bins18For 1) 113 919 = c_113 :=
  runCountDp18_step (by decide) cState111 cstep_113
set_option maxRecDepth 16384 in
private theorem cState116 : runCountDp18 (bins18For 1) 116 919 = c_116 :=
  runCountDp18_step (by decide) cState113 cstep_116
set_option maxRecDepth 16384 in
private theorem cState118 : runCountDp18 (bins18For 1) 118 919 = c_118 :=
  runCountDp18_step (by decide) cState116 cstep_118
set_option maxRecDepth 16384 in
private theorem cState120 : runCountDp18 (bins18For 1) 120 919 = c_120 :=
  runCountDp18_step (by decide) cState118 cstep_120
set_option maxRecDepth 16384 in
private theorem cState123 : runCountDp18 (bins18For 1) 123 919 = c_123 :=
  runCountDp18_step (by decide) cState120 cstep_123
set_option maxRecDepth 16384 in
private theorem cState125 : runCountDp18 (bins18For 1) 125 919 = c_125 :=
  runCountDp18_step (by decide) cState123 cstep_125
set_option maxRecDepth 16384 in
private theorem cState127 : runCountDp18 (bins18For 1) 127 919 = c_127 :=
  runCountDp18_step (by decide) cState125 cstep_127
set_option maxRecDepth 16384 in
private theorem cState129 : runCountDp18 (bins18For 1) 129 919 = c_129 :=
  runCountDp18_step (by decide) cState127 cstep_129
set_option maxRecDepth 16384 in
private theorem cState132 : runCountDp18 (bins18For 1) 132 919 = c_132 :=
  runCountDp18_step (by decide) cState129 cstep_132
set_option maxRecDepth 16384 in
private theorem cState134 : runCountDp18 (bins18For 1) 134 919 = c_134 :=
  runCountDp18_step (by decide) cState132 cstep_134
set_option maxRecDepth 16384 in
private theorem cState136 : runCountDp18 (bins18For 1) 136 919 = c_136 :=
  runCountDp18_step (by decide) cState134 cstep_136
set_option maxRecDepth 16384 in
private theorem cState139 : runCountDp18 (bins18For 1) 139 919 = c_139 :=
  runCountDp18_step (by decide) cState136 cstep_139
set_option maxRecDepth 16384 in
private theorem cState141 : runCountDp18 (bins18For 1) 141 919 = c_141 :=
  runCountDp18_step (by decide) cState139 cstep_141
set_option maxRecDepth 16384 in
private theorem cState143 : runCountDp18 (bins18For 1) 143 919 = c_143 :=
  runCountDp18_step (by decide) cState141 cstep_143
set_option maxRecDepth 16384 in
private theorem cState146 : runCountDp18 (bins18For 1) 146 919 = c_146 :=
  runCountDp18_step (by decide) cState143 cstep_146
set_option maxRecDepth 16384 in
private theorem cState149 : runCountDp18 (bins18For 1) 149 919 = c_149 :=
  runCountDp18_step (by decide) cState146 cstep_149
set_option maxRecDepth 16384 in
private theorem cState153 : runCountDp18 (bins18For 1) 153 919 = c_153 :=
  runCountDp18_step (by decide) cState149 cstep_153
set_option maxRecDepth 16384 in
private theorem cState156 : runCountDp18 (bins18For 1) 156 919 = c_156 :=
  runCountDp18_step (by decide) cState153 cstep_156
set_option maxRecDepth 16384 in
private theorem cState159 : runCountDp18 (bins18For 1) 159 919 = c_159 :=
  runCountDp18_step (by decide) cState156 cstep_159
set_option maxRecDepth 16384 in
private theorem cState163 : runCountDp18 (bins18For 1) 163 919 = c_163 :=
  runCountDp18_step (by decide) cState159 cstep_163

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCCheckpoints001 :
  (runCountDp18 (bins18For 1) 163 919 = c_163) := by
  exact cState163
