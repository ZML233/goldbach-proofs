import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps002.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps003.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps004.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps005.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps006.Archive

namespace BuchstabSwitchingK2.FiniteSlabs
namespace K2Combined.Low
open TrajT1Lo

set_option maxRecDepth 16384 in
theorem c0 : runCountDp18 (bins18For 1) 0 919 = c_0 :=
  rfl

set_option maxRecDepth 16384 in
theorem c3 : runCountDp18 (bins18For 1) 3 919 = c_3 :=
  runCountDp18_step (by decide) c0 cstep_3

set_option maxRecDepth 16384 in
theorem cSeg4_0 : addCountBin18.loopR c_3 4 1 cpref_4_0 c_3 = cr_4_0 :=
  crstep_4_0

set_option maxRecDepth 16384 in
theorem cSeg4_1 : addCountBin18.loopR c_3 4 1 cpref_4_1 c_3 = c_4 :=
  cnt_loopR_step cSeg4_0 crstep_4_1

set_option maxRecDepth 16384 in
theorem c4 : runCountDp18 (bins18For 1) 4 919 = c_4 :=
  runCountDp18_oneBin_of_loopR c3 cnonempty_4 crmax_4 ccoeffs_4 cSeg4_1

set_option maxRecDepth 16384 in
theorem cSeg5_0 : addCountBin18.loopR c_4 5 1 cpref_5_0 c_4 = cr_5_0 :=
  crstep_5_0

set_option maxRecDepth 16384 in
theorem cSeg5_1 : addCountBin18.loopR c_4 5 1 cpref_5_1 c_4 = cr_5_1 :=
  cnt_loopR_step cSeg5_0 crstep_5_1

set_option maxRecDepth 16384 in
theorem cSeg5_2 : addCountBin18.loopR c_4 5 1 cpref_5_2 c_4 = c_5 :=
  cnt_loopR_step cSeg5_1 crstep_5_2

set_option maxRecDepth 16384 in
theorem c5 : runCountDp18 (bins18For 1) 5 919 = c_5 :=
  runCountDp18_oneBin_of_loopR c4 cnonempty_5 crmax_5 ccoeffs_5 cSeg5_2

set_option maxRecDepth 16384 in
theorem cSeg6_0 : addCountBin18.loopR c_5 6 1 cpref_6_0 c_5 = cr_6_0 :=
  crstep_6_0

set_option maxRecDepth 16384 in
theorem cSeg6_1 : addCountBin18.loopR c_5 6 1 cpref_6_1 c_5 = cr_6_1 :=
  cnt_loopR_step cSeg6_0 crstep_6_1

set_option maxRecDepth 16384 in
theorem cSeg6_2 : addCountBin18.loopR c_5 6 1 cpref_6_2 c_5 = cr_6_2 :=
  cnt_loopR_step cSeg6_1 crstep_6_2

set_option maxRecDepth 16384 in
theorem cSeg6_3 : addCountBin18.loopR c_5 6 1 cpref_6_3 c_5 = cr_6_3 :=
  cnt_loopR_step cSeg6_2 crstep_6_3

set_option maxRecDepth 16384 in
theorem cSeg6_4 : addCountBin18.loopR c_5 6 1 cpref_6_4 c_5 = cr_6_4 :=
  cnt_loopR_step cSeg6_3 crstep_6_4

set_option maxRecDepth 16384 in
theorem cSeg6_5 : addCountBin18.loopR c_5 6 1 cpref_6_5 c_5 = c_6 :=
  cnt_loopR_step cSeg6_4 crstep_6_5

set_option maxRecDepth 16384 in
theorem c6 : runCountDp18 (bins18For 1) 6 919 = c_6 :=
  runCountDp18_oneBin_of_loopR c5 cnonempty_6 crmax_6 ccoeffs_6 cSeg6_5

set_option maxRecDepth 16384 in
theorem cSeg7_0 : addCountBin18.loopR c_6 7 1 cpref_7_0 c_6 = cr_7_0 :=
  crstep_7_0

set_option maxRecDepth 16384 in
theorem cSeg7_1 : addCountBin18.loopR c_6 7 1 cpref_7_1 c_6 = cr_7_1 :=
  cnt_loopR_step cSeg7_0 crstep_7_1

set_option maxRecDepth 16384 in
theorem cSeg7_2 : addCountBin18.loopR c_6 7 1 cpref_7_2 c_6 = cr_7_2 :=
  cnt_loopR_step cSeg7_1 crstep_7_2

set_option maxRecDepth 16384 in
theorem cSeg7_3 : addCountBin18.loopR c_6 7 1 cpref_7_3 c_6 = cr_7_3 :=
  cnt_loopR_step cSeg7_2 crstep_7_3

set_option maxRecDepth 16384 in
theorem cSeg7_4 : addCountBin18.loopR c_6 7 1 cpref_7_4 c_6 = cr_7_4 :=
  cnt_loopR_step cSeg7_3 crstep_7_4

set_option maxRecDepth 16384 in
theorem cSeg7_5 : addCountBin18.loopR c_6 7 1 cpref_7_5 c_6 = cr_7_5 :=
  cnt_loopR_step cSeg7_4 crstep_7_5

set_option maxRecDepth 16384 in
theorem cSeg7_6 : addCountBin18.loopR c_6 7 1 cpref_7_6 c_6 = cr_7_6 :=
  cnt_loopR_step cSeg7_5 crstep_7_6

set_option maxRecDepth 16384 in
theorem cSeg7_7 : addCountBin18.loopR c_6 7 1 cpref_7_7 c_6 = cr_7_7 :=
  cnt_loopR_step cSeg7_6 crstep_7_7

set_option maxRecDepth 16384 in
theorem cSeg7_8 : addCountBin18.loopR c_6 7 1 cpref_7_8 c_6 = c_7 :=
  cnt_loopR_step cSeg7_7 crstep_7_8

set_option maxRecDepth 16384 in
theorem c7 : runCountDp18 (bins18For 1) 7 919 = c_7 :=
  runCountDp18_oneBin_of_loopR c6 cnonempty_7 crmax_7 ccoeffs_7 cSeg7_8

set_option maxRecDepth 16384 in
theorem cSeg8_0 : addCountBin18.loopR c_7 8 1 cpref_8_0 c_7 = cr_8_0 :=
  crstep_8_0

set_option maxRecDepth 16384 in
theorem cSeg8_1 : addCountBin18.loopR c_7 8 1 cpref_8_1 c_7 = cr_8_1 :=
  cnt_loopR_step cSeg8_0 crstep_8_1

set_option maxRecDepth 16384 in
theorem cSeg8_2 : addCountBin18.loopR c_7 8 1 cpref_8_2 c_7 = cr_8_2 :=
  cnt_loopR_step cSeg8_1 crstep_8_2

set_option maxRecDepth 16384 in
theorem cSeg8_3 : addCountBin18.loopR c_7 8 1 cpref_8_3 c_7 = cr_8_3 :=
  cnt_loopR_step cSeg8_2 crstep_8_3

set_option maxRecDepth 16384 in
theorem cSeg8_4 : addCountBin18.loopR c_7 8 1 cpref_8_4 c_7 = cr_8_4 :=
  cnt_loopR_step cSeg8_3 crstep_8_4

set_option maxRecDepth 16384 in
theorem cSeg8_5 : addCountBin18.loopR c_7 8 1 cpref_8_5 c_7 = cr_8_5 :=
  cnt_loopR_step cSeg8_4 crstep_8_5

set_option maxRecDepth 16384 in
theorem cSeg8_6 : addCountBin18.loopR c_7 8 1 cpref_8_6 c_7 = cr_8_6 :=
  cnt_loopR_step cSeg8_5 crstep_8_6

set_option maxRecDepth 16384 in
theorem cSeg8_7 : addCountBin18.loopR c_7 8 1 cpref_8_7 c_7 = c_8 :=
  cnt_loopR_step cSeg8_6 crstep_8_7

set_option maxRecDepth 16384 in
theorem c8 : runCountDp18 (bins18For 1) 8 919 = c_8 :=
  runCountDp18_oneBin_of_loopR c7 cnonempty_8 crmax_8 ccoeffs_8 cSeg8_7

set_option maxRecDepth 16384 in
theorem cSeg9_0 : addCountBin18.loopR c_8 9 1 cpref_9_0 c_8 = cr_9_0 :=
  crstep_9_0

set_option maxRecDepth 16384 in
theorem cSeg9_1 : addCountBin18.loopR c_8 9 1 cpref_9_1 c_8 = cr_9_1 :=
  cnt_loopR_step cSeg9_0 crstep_9_1

set_option maxRecDepth 16384 in
theorem cSeg9_2 : addCountBin18.loopR c_8 9 1 cpref_9_2 c_8 = cr_9_2 :=
  cnt_loopR_step cSeg9_1 crstep_9_2

set_option maxRecDepth 16384 in
theorem cSeg9_3 : addCountBin18.loopR c_8 9 1 cpref_9_3 c_8 = cr_9_3 :=
  cnt_loopR_step cSeg9_2 crstep_9_3

set_option maxRecDepth 16384 in
theorem cSeg9_4 : addCountBin18.loopR c_8 9 1 cpref_9_4 c_8 = cr_9_4 :=
  cnt_loopR_step cSeg9_3 crstep_9_4

set_option maxRecDepth 16384 in
theorem cSeg9_5 : addCountBin18.loopR c_8 9 1 cpref_9_5 c_8 = cr_9_5 :=
  cnt_loopR_step cSeg9_4 crstep_9_5

set_option maxRecDepth 16384 in
theorem cSeg9_6 : addCountBin18.loopR c_8 9 1 cpref_9_6 c_8 = c_9 :=
  cnt_loopR_step cSeg9_5 crstep_9_6

set_option maxRecDepth 16384 in
theorem c9 : runCountDp18 (bins18For 1) 9 919 = c_9 :=
  runCountDp18_oneBin_of_loopR c8 cnonempty_9 crmax_9 ccoeffs_9 cSeg9_6

set_option maxRecDepth 16384 in
theorem cSeg10_0 : addCountBin18.loopR c_9 10 1 cpref_10_0 c_9 = cr_10_0 :=
  crstep_10_0

set_option maxRecDepth 16384 in
theorem cSeg10_1 : addCountBin18.loopR c_9 10 1 cpref_10_1 c_9 = cr_10_1 :=
  cnt_loopR_step cSeg10_0 crstep_10_1

set_option maxRecDepth 16384 in
theorem cSeg10_2 : addCountBin18.loopR c_9 10 1 cpref_10_2 c_9 = cr_10_2 :=
  cnt_loopR_step cSeg10_1 crstep_10_2

set_option maxRecDepth 16384 in
theorem cSeg10_3 : addCountBin18.loopR c_9 10 1 cpref_10_3 c_9 = cr_10_3 :=
  cnt_loopR_step cSeg10_2 crstep_10_3

set_option maxRecDepth 16384 in
theorem cSeg10_4 : addCountBin18.loopR c_9 10 1 cpref_10_4 c_9 = cr_10_4 :=
  cnt_loopR_step cSeg10_3 crstep_10_4

set_option maxRecDepth 16384 in
theorem cSeg10_5 : addCountBin18.loopR c_9 10 1 cpref_10_5 c_9 = c_10 :=
  cnt_loopR_step cSeg10_4 crstep_10_5

set_option maxRecDepth 16384 in
theorem c10 : runCountDp18 (bins18For 1) 10 919 = c_10 :=
  runCountDp18_oneBin_of_loopR c9 cnonempty_10 crmax_10 ccoeffs_10 cSeg10_5

set_option maxRecDepth 16384 in
theorem cSeg11_0 : addCountBin18.loopR c_10 11 1 cpref_11_0 c_10 = cr_11_0 :=
  crstep_11_0

set_option maxRecDepth 16384 in
theorem cSeg11_1 : addCountBin18.loopR c_10 11 1 cpref_11_1 c_10 = cr_11_1 :=
  cnt_loopR_step cSeg11_0 crstep_11_1

set_option maxRecDepth 16384 in
theorem cSeg11_2 : addCountBin18.loopR c_10 11 1 cpref_11_2 c_10 = cr_11_2 :=
  cnt_loopR_step cSeg11_1 crstep_11_2

set_option maxRecDepth 16384 in
theorem cSeg11_3 : addCountBin18.loopR c_10 11 1 cpref_11_3 c_10 = cr_11_3 :=
  cnt_loopR_step cSeg11_2 crstep_11_3

set_option maxRecDepth 16384 in
theorem cSeg11_4 : addCountBin18.loopR c_10 11 1 cpref_11_4 c_10 = cr_11_4 :=
  cnt_loopR_step cSeg11_3 crstep_11_4

set_option maxRecDepth 16384 in
theorem cSeg11_5 : addCountBin18.loopR c_10 11 1 cpref_11_5 c_10 = c_11 :=
  cnt_loopR_step cSeg11_4 crstep_11_5

set_option maxRecDepth 16384 in
theorem c11 : runCountDp18 (bins18For 1) 11 919 = c_11 :=
  runCountDp18_oneBin_of_loopR c10 cnonempty_11 crmax_11 ccoeffs_11 cSeg11_5

set_option maxRecDepth 16384 in
theorem cSeg12_0 : addCountBin18.loopR c_11 12 1 cpref_12_0 c_11 = cr_12_0 :=
  crstep_12_0

set_option maxRecDepth 16384 in
theorem cSeg12_1 : addCountBin18.loopR c_11 12 1 cpref_12_1 c_11 = cr_12_1 :=
  cnt_loopR_step cSeg12_0 crstep_12_1

set_option maxRecDepth 16384 in
theorem cSeg12_2 : addCountBin18.loopR c_11 12 1 cpref_12_2 c_11 = cr_12_2 :=
  cnt_loopR_step cSeg12_1 crstep_12_2

set_option maxRecDepth 16384 in
theorem cSeg12_3 : addCountBin18.loopR c_11 12 1 cpref_12_3 c_11 = cr_12_3 :=
  cnt_loopR_step cSeg12_2 crstep_12_3

set_option maxRecDepth 16384 in
theorem cSeg12_4 : addCountBin18.loopR c_11 12 1 cpref_12_4 c_11 = c_12 :=
  cnt_loopR_step cSeg12_3 crstep_12_4

set_option maxRecDepth 16384 in
theorem c12 : runCountDp18 (bins18For 1) 12 919 = c_12 :=
  runCountDp18_oneBin_of_loopR c11 cnonempty_12 crmax_12 ccoeffs_12 cSeg12_4

set_option maxRecDepth 16384 in
theorem cSeg13_0 : addCountBin18.loopR c_12 13 1 cpref_13_0 c_12 = cr_13_0 :=
  crstep_13_0

set_option maxRecDepth 16384 in
theorem cSeg13_1 : addCountBin18.loopR c_12 13 1 cpref_13_1 c_12 = cr_13_1 :=
  cnt_loopR_step cSeg13_0 crstep_13_1

set_option maxRecDepth 16384 in
theorem cSeg13_2 : addCountBin18.loopR c_12 13 1 cpref_13_2 c_12 = cr_13_2 :=
  cnt_loopR_step cSeg13_1 crstep_13_2

set_option maxRecDepth 16384 in
theorem cSeg13_3 : addCountBin18.loopR c_12 13 1 cpref_13_3 c_12 = cr_13_3 :=
  cnt_loopR_step cSeg13_2 crstep_13_3

set_option maxRecDepth 16384 in
theorem cSeg13_4 : addCountBin18.loopR c_12 13 1 cpref_13_4 c_12 = c_13 :=
  cnt_loopR_step cSeg13_3 crstep_13_4

set_option maxRecDepth 16384 in
theorem c13 : runCountDp18 (bins18For 1) 13 919 = c_13 :=
  runCountDp18_oneBin_of_loopR c12 cnonempty_13 crmax_13 ccoeffs_13 cSeg13_4

set_option maxRecDepth 16384 in
theorem cSeg14_0 : addCountBin18.loopR c_13 14 1 cpref_14_0 c_13 = cr_14_0 :=
  crstep_14_0

set_option maxRecDepth 16384 in
theorem cSeg14_1 : addCountBin18.loopR c_13 14 1 cpref_14_1 c_13 = cr_14_1 :=
  cnt_loopR_step cSeg14_0 crstep_14_1

set_option maxRecDepth 16384 in
theorem cSeg14_2 : addCountBin18.loopR c_13 14 1 cpref_14_2 c_13 = cr_14_2 :=
  cnt_loopR_step cSeg14_1 crstep_14_2

set_option maxRecDepth 16384 in
theorem cSeg14_3 : addCountBin18.loopR c_13 14 1 cpref_14_3 c_13 = cr_14_3 :=
  cnt_loopR_step cSeg14_2 crstep_14_3

set_option maxRecDepth 16384 in
theorem cSeg14_4 : addCountBin18.loopR c_13 14 1 cpref_14_4 c_13 = c_14 :=
  cnt_loopR_step cSeg14_3 crstep_14_4

set_option maxRecDepth 16384 in
theorem c14 : runCountDp18 (bins18For 1) 14 919 = c_14 :=
  runCountDp18_oneBin_of_loopR c13 cnonempty_14 crmax_14 ccoeffs_14 cSeg14_4

set_option maxRecDepth 16384 in
theorem cSeg15_0 : addCountBin18.loopR c_14 15 1 cpref_15_0 c_14 = cr_15_0 :=
  crstep_15_0

set_option maxRecDepth 16384 in
theorem cSeg15_1 : addCountBin18.loopR c_14 15 1 cpref_15_1 c_14 = cr_15_1 :=
  cnt_loopR_step cSeg15_0 crstep_15_1

set_option maxRecDepth 16384 in
theorem cSeg15_2 : addCountBin18.loopR c_14 15 1 cpref_15_2 c_14 = cr_15_2 :=
  cnt_loopR_step cSeg15_1 crstep_15_2

set_option maxRecDepth 16384 in
theorem cSeg15_3 : addCountBin18.loopR c_14 15 1 cpref_15_3 c_14 = c_15 :=
  cnt_loopR_step cSeg15_2 crstep_15_3

set_option maxRecDepth 16384 in
theorem c15 : runCountDp18 (bins18For 1) 15 919 = c_15 :=
  runCountDp18_oneBin_of_loopR c14 cnonempty_15 crmax_15 ccoeffs_15 cSeg15_3

set_option maxRecDepth 16384 in
theorem cSeg16_0 : addCountBin18.loopR c_15 16 1 cpref_16_0 c_15 = cr_16_0 :=
  crstep_16_0

set_option maxRecDepth 16384 in
theorem cSeg16_1 : addCountBin18.loopR c_15 16 1 cpref_16_1 c_15 = cr_16_1 :=
  cnt_loopR_step cSeg16_0 crstep_16_1

set_option maxRecDepth 16384 in
theorem cSeg16_2 : addCountBin18.loopR c_15 16 1 cpref_16_2 c_15 = cr_16_2 :=
  cnt_loopR_step cSeg16_1 crstep_16_2

set_option maxRecDepth 16384 in
theorem cSeg16_3 : addCountBin18.loopR c_15 16 1 cpref_16_3 c_15 = c_16 :=
  cnt_loopR_step cSeg16_2 crstep_16_3

set_option maxRecDepth 16384 in
theorem c16 : runCountDp18 (bins18For 1) 16 919 = c_16 :=
  runCountDp18_oneBin_of_loopR c15 cnonempty_16 crmax_16 ccoeffs_16 cSeg16_3

set_option maxRecDepth 16384 in
theorem cSeg17_0 : addCountBin18.loopR c_16 17 1 cpref_17_0 c_16 = cr_17_0 :=
  crstep_17_0

set_option maxRecDepth 16384 in
theorem cSeg17_1 : addCountBin18.loopR c_16 17 1 cpref_17_1 c_16 = cr_17_1 :=
  cnt_loopR_step cSeg17_0 crstep_17_1

set_option maxRecDepth 16384 in
theorem cSeg17_2 : addCountBin18.loopR c_16 17 1 cpref_17_2 c_16 = cr_17_2 :=
  cnt_loopR_step cSeg17_1 crstep_17_2

set_option maxRecDepth 16384 in
theorem cSeg17_3 : addCountBin18.loopR c_16 17 1 cpref_17_3 c_16 = c_17 :=
  cnt_loopR_step cSeg17_2 crstep_17_3

set_option maxRecDepth 16384 in
theorem c17 : runCountDp18 (bins18For 1) 17 919 = c_17 :=
  runCountDp18_oneBin_of_loopR c16 cnonempty_17 crmax_17 ccoeffs_17 cSeg17_3

set_option maxRecDepth 16384 in
theorem cSeg18_0 : addCountBin18.loopR c_17 18 1 cpref_18_0 c_17 = cr_18_0 :=
  crstep_18_0

set_option maxRecDepth 16384 in
theorem cSeg18_1 : addCountBin18.loopR c_17 18 1 cpref_18_1 c_17 = cr_18_1 :=
  cnt_loopR_step cSeg18_0 crstep_18_1

set_option maxRecDepth 16384 in
theorem cSeg18_2 : addCountBin18.loopR c_17 18 1 cpref_18_2 c_17 = cr_18_2 :=
  cnt_loopR_step cSeg18_1 crstep_18_2

set_option maxRecDepth 16384 in
theorem cSeg18_3 : addCountBin18.loopR c_17 18 1 cpref_18_3 c_17 = c_18 :=
  cnt_loopR_step cSeg18_2 crstep_18_3

set_option maxRecDepth 16384 in
theorem c18 : runCountDp18 (bins18For 1) 18 919 = c_18 :=
  runCountDp18_oneBin_of_loopR c17 cnonempty_18 crmax_18 ccoeffs_18 cSeg18_3

set_option maxRecDepth 16384 in
theorem cSeg19_0 : addCountBin18.loopR c_18 19 1 cpref_19_0 c_18 = cr_19_0 :=
  crstep_19_0

set_option maxRecDepth 16384 in
theorem cSeg19_1 : addCountBin18.loopR c_18 19 1 cpref_19_1 c_18 = cr_19_1 :=
  cnt_loopR_step cSeg19_0 crstep_19_1

set_option maxRecDepth 16384 in
theorem cSeg19_2 : addCountBin18.loopR c_18 19 1 cpref_19_2 c_18 = cr_19_2 :=
  cnt_loopR_step cSeg19_1 crstep_19_2

set_option maxRecDepth 16384 in
theorem cSeg19_3 : addCountBin18.loopR c_18 19 1 cpref_19_3 c_18 = c_19 :=
  cnt_loopR_step cSeg19_2 crstep_19_3

set_option maxRecDepth 16384 in
theorem c19 : runCountDp18 (bins18For 1) 19 919 = c_19 :=
  runCountDp18_oneBin_of_loopR c18 cnonempty_19 crmax_19 ccoeffs_19 cSeg19_3

set_option maxRecDepth 16384 in
theorem cSeg20_0 : addCountBin18.loopR c_19 20 1 cpref_20_0 c_19 = cr_20_0 :=
  crstep_20_0

set_option maxRecDepth 16384 in
theorem cSeg20_1 : addCountBin18.loopR c_19 20 1 cpref_20_1 c_19 = cr_20_1 :=
  cnt_loopR_step cSeg20_0 crstep_20_1

set_option maxRecDepth 16384 in
theorem cSeg20_2 : addCountBin18.loopR c_19 20 1 cpref_20_2 c_19 = c_20 :=
  cnt_loopR_step cSeg20_1 crstep_20_2

set_option maxRecDepth 16384 in
theorem c20 : runCountDp18 (bins18For 1) 20 919 = c_20 :=
  runCountDp18_oneBin_of_loopR c19 cnonempty_20 crmax_20 ccoeffs_20 cSeg20_2

set_option maxRecDepth 16384 in
theorem cSeg21_0 : addCountBin18.loopR c_20 21 1 cpref_21_0 c_20 = cr_21_0 :=
  crstep_21_0

set_option maxRecDepth 16384 in
theorem cSeg21_1 : addCountBin18.loopR c_20 21 1 cpref_21_1 c_20 = cr_21_1 :=
  cnt_loopR_step cSeg21_0 crstep_21_1

set_option maxRecDepth 16384 in
theorem cSeg21_2 : addCountBin18.loopR c_20 21 1 cpref_21_2 c_20 = c_21 :=
  cnt_loopR_step cSeg21_1 crstep_21_2

set_option maxRecDepth 16384 in
theorem c21 : runCountDp18 (bins18For 1) 21 919 = c_21 :=
  runCountDp18_oneBin_of_loopR c20 cnonempty_21 crmax_21 ccoeffs_21 cSeg21_2

set_option maxRecDepth 16384 in
theorem cSeg22_0 : addCountBin18.loopR c_21 22 1 cpref_22_0 c_21 = cr_22_0 :=
  crstep_22_0

set_option maxRecDepth 16384 in
theorem cSeg22_1 : addCountBin18.loopR c_21 22 1 cpref_22_1 c_21 = cr_22_1 :=
  cnt_loopR_step cSeg22_0 crstep_22_1

set_option maxRecDepth 16384 in
theorem cSeg22_2 : addCountBin18.loopR c_21 22 1 cpref_22_2 c_21 = c_22 :=
  cnt_loopR_step cSeg22_1 crstep_22_2

set_option maxRecDepth 16384 in
theorem c22 : runCountDp18 (bins18For 1) 22 919 = c_22 :=
  runCountDp18_oneBin_of_loopR c21 cnonempty_22 crmax_22 ccoeffs_22 cSeg22_2

set_option maxRecDepth 16384 in
theorem cSeg23_0 : addCountBin18.loopR c_22 23 1 cpref_23_0 c_22 = cr_23_0 :=
  crstep_23_0

set_option maxRecDepth 16384 in
theorem cSeg23_1 : addCountBin18.loopR c_22 23 1 cpref_23_1 c_22 = cr_23_1 :=
  cnt_loopR_step cSeg23_0 crstep_23_1

set_option maxRecDepth 16384 in
theorem cSeg23_2 : addCountBin18.loopR c_22 23 1 cpref_23_2 c_22 = c_23 :=
  cnt_loopR_step cSeg23_1 crstep_23_2

set_option maxRecDepth 16384 in
theorem c23 : runCountDp18 (bins18For 1) 23 919 = c_23 :=
  runCountDp18_oneBin_of_loopR c22 cnonempty_23 crmax_23 ccoeffs_23 cSeg23_2

set_option maxRecDepth 16384 in
theorem cSeg24_0 : addCountBin18.loopR c_23 24 1 cpref_24_0 c_23 = cr_24_0 :=
  crstep_24_0

set_option maxRecDepth 16384 in
theorem cSeg24_1 : addCountBin18.loopR c_23 24 1 cpref_24_1 c_23 = cr_24_1 :=
  cnt_loopR_step cSeg24_0 crstep_24_1

set_option maxRecDepth 16384 in
theorem cSeg24_2 : addCountBin18.loopR c_23 24 1 cpref_24_2 c_23 = c_24 :=
  cnt_loopR_step cSeg24_1 crstep_24_2

set_option maxRecDepth 16384 in
theorem c24 : runCountDp18 (bins18For 1) 24 919 = c_24 :=
  runCountDp18_oneBin_of_loopR c23 cnonempty_24 crmax_24 ccoeffs_24 cSeg24_2

set_option maxRecDepth 16384 in
theorem cSeg25_0 : addCountBin18.loopR c_24 25 1 cpref_25_0 c_24 = cr_25_0 :=
  crstep_25_0

set_option maxRecDepth 16384 in
theorem cSeg25_1 : addCountBin18.loopR c_24 25 1 cpref_25_1 c_24 = cr_25_1 :=
  cnt_loopR_step cSeg25_0 crstep_25_1

set_option maxRecDepth 16384 in
theorem cSeg25_2 : addCountBin18.loopR c_24 25 1 cpref_25_2 c_24 = c_25 :=
  cnt_loopR_step cSeg25_1 crstep_25_2

set_option maxRecDepth 16384 in
theorem c25 : runCountDp18 (bins18For 1) 25 919 = c_25 :=
  runCountDp18_oneBin_of_loopR c24 cnonempty_25 crmax_25 ccoeffs_25 cSeg25_2

set_option maxRecDepth 16384 in
theorem cSeg26_0 : addCountBin18.loopR c_25 26 1 cpref_26_0 c_25 = cr_26_0 :=
  crstep_26_0

set_option maxRecDepth 16384 in
theorem cSeg26_1 : addCountBin18.loopR c_25 26 1 cpref_26_1 c_25 = cr_26_1 :=
  cnt_loopR_step cSeg26_0 crstep_26_1

set_option maxRecDepth 16384 in
theorem cSeg26_2 : addCountBin18.loopR c_25 26 1 cpref_26_2 c_25 = c_26 :=
  cnt_loopR_step cSeg26_1 crstep_26_2

set_option maxRecDepth 16384 in
theorem c26 : runCountDp18 (bins18For 1) 26 919 = c_26 :=
  runCountDp18_oneBin_of_loopR c25 cnonempty_26 crmax_26 ccoeffs_26 cSeg26_2

set_option maxRecDepth 16384 in
theorem cSeg27_0 : addCountBin18.loopR c_26 27 1 cpref_27_0 c_26 = cr_27_0 :=
  crstep_27_0

set_option maxRecDepth 16384 in
theorem cSeg27_1 : addCountBin18.loopR c_26 27 1 cpref_27_1 c_26 = cr_27_1 :=
  cnt_loopR_step cSeg27_0 crstep_27_1

set_option maxRecDepth 16384 in
theorem cSeg27_2 : addCountBin18.loopR c_26 27 1 cpref_27_2 c_26 = c_27 :=
  cnt_loopR_step cSeg27_1 crstep_27_2

set_option maxRecDepth 16384 in
theorem c27 : runCountDp18 (bins18For 1) 27 919 = c_27 :=
  runCountDp18_oneBin_of_loopR c26 cnonempty_27 crmax_27 ccoeffs_27 cSeg27_2

set_option maxRecDepth 16384 in
theorem cSeg28_0 : addCountBin18.loopR c_27 28 1 cpref_28_0 c_27 = cr_28_0 :=
  crstep_28_0

set_option maxRecDepth 16384 in
theorem cSeg28_1 : addCountBin18.loopR c_27 28 1 cpref_28_1 c_27 = c_28 :=
  cnt_loopR_step cSeg28_0 crstep_28_1

set_option maxRecDepth 16384 in
theorem c28 : runCountDp18 (bins18For 1) 28 919 = c_28 :=
  runCountDp18_oneBin_of_loopR c27 cnonempty_28 crmax_28 ccoeffs_28 cSeg28_1

set_option maxRecDepth 16384 in
theorem cSeg29_0 : addCountBin18.loopR c_28 29 1 cpref_29_0 c_28 = cr_29_0 :=
  crstep_29_0

set_option maxRecDepth 16384 in
theorem cSeg29_1 : addCountBin18.loopR c_28 29 1 cpref_29_1 c_28 = c_29 :=
  cnt_loopR_step cSeg29_0 crstep_29_1

set_option maxRecDepth 16384 in
theorem c29 : runCountDp18 (bins18For 1) 29 919 = c_29 :=
  runCountDp18_oneBin_of_loopR c28 cnonempty_29 crmax_29 ccoeffs_29 cSeg29_1

set_option maxRecDepth 16384 in
theorem cSeg30_0 : addCountBin18.loopR c_29 30 1 cpref_30_0 c_29 = cr_30_0 :=
  crstep_30_0

set_option maxRecDepth 16384 in
theorem cSeg30_1 : addCountBin18.loopR c_29 30 1 cpref_30_1 c_29 = c_30 :=
  cnt_loopR_step cSeg30_0 crstep_30_1

set_option maxRecDepth 16384 in
theorem c30 : runCountDp18 (bins18For 1) 30 919 = c_30 :=
  runCountDp18_oneBin_of_loopR c29 cnonempty_30 crmax_30 ccoeffs_30 cSeg30_1

set_option maxRecDepth 16384 in
theorem cSeg31_0 : addCountBin18.loopR c_30 31 1 cpref_31_0 c_30 = cr_31_0 :=
  crstep_31_0

set_option maxRecDepth 16384 in
theorem cSeg31_1 : addCountBin18.loopR c_30 31 1 cpref_31_1 c_30 = c_31 :=
  cnt_loopR_step cSeg31_0 crstep_31_1

set_option maxRecDepth 16384 in
theorem c31 : runCountDp18 (bins18For 1) 31 919 = c_31 :=
  runCountDp18_oneBin_of_loopR c30 cnonempty_31 crmax_31 ccoeffs_31 cSeg31_1

set_option maxRecDepth 16384 in
theorem cSeg32_0 : addCountBin18.loopR c_31 32 1 cpref_32_0 c_31 = cr_32_0 :=
  crstep_32_0

set_option maxRecDepth 16384 in
theorem cSeg32_1 : addCountBin18.loopR c_31 32 1 cpref_32_1 c_31 = c_32 :=
  cnt_loopR_step cSeg32_0 crstep_32_1

set_option maxRecDepth 16384 in
theorem c32 : runCountDp18 (bins18For 1) 32 919 = c_32 :=
  runCountDp18_oneBin_of_loopR c31 cnonempty_32 crmax_32 ccoeffs_32 cSeg32_1

set_option maxRecDepth 16384 in
theorem cSeg33_0 : addCountBin18.loopR c_32 33 1 cpref_33_0 c_32 = cr_33_0 :=
  crstep_33_0

set_option maxRecDepth 16384 in
theorem cSeg33_1 : addCountBin18.loopR c_32 33 1 cpref_33_1 c_32 = c_33 :=
  cnt_loopR_step cSeg33_0 crstep_33_1

set_option maxRecDepth 16384 in
theorem c33 : runCountDp18 (bins18For 1) 33 919 = c_33 :=
  runCountDp18_oneBin_of_loopR c32 cnonempty_33 crmax_33 ccoeffs_33 cSeg33_1

set_option maxRecDepth 16384 in
theorem cSeg34_0 : addCountBin18.loopR c_33 34 1 cpref_34_0 c_33 = cr_34_0 :=
  crstep_34_0

set_option maxRecDepth 16384 in
theorem cSeg34_1 : addCountBin18.loopR c_33 34 1 cpref_34_1 c_33 = c_34 :=
  cnt_loopR_step cSeg34_0 crstep_34_1

set_option maxRecDepth 16384 in
theorem c34 : runCountDp18 (bins18For 1) 34 919 = c_34 :=
  runCountDp18_oneBin_of_loopR c33 cnonempty_34 crmax_34 ccoeffs_34 cSeg34_1

set_option maxRecDepth 16384 in
theorem cSeg35_0 : addCountBin18.loopR c_34 35 1 cpref_35_0 c_34 = cr_35_0 :=
  crstep_35_0

set_option maxRecDepth 16384 in
theorem cSeg35_1 : addCountBin18.loopR c_34 35 1 cpref_35_1 c_34 = c_35 :=
  cnt_loopR_step cSeg35_0 crstep_35_1

set_option maxRecDepth 16384 in
theorem c35 : runCountDp18 (bins18For 1) 35 919 = c_35 :=
  runCountDp18_oneBin_of_loopR c34 cnonempty_35 crmax_35 ccoeffs_35 cSeg35_1

set_option maxRecDepth 16384 in
theorem cSeg36_0 : addCountBin18.loopR c_35 36 1 cpref_36_0 c_35 = cr_36_0 :=
  crstep_36_0

set_option maxRecDepth 16384 in
theorem cSeg36_1 : addCountBin18.loopR c_35 36 1 cpref_36_1 c_35 = c_36 :=
  cnt_loopR_step cSeg36_0 crstep_36_1

set_option maxRecDepth 16384 in
theorem c36 : runCountDp18 (bins18For 1) 36 919 = c_36 :=
  runCountDp18_oneBin_of_loopR c35 cnonempty_36 crmax_36 ccoeffs_36 cSeg36_1

set_option maxRecDepth 16384 in
theorem cSeg37_0 : addCountBin18.loopR c_36 37 1 cpref_37_0 c_36 = cr_37_0 :=
  crstep_37_0

set_option maxRecDepth 16384 in
theorem cSeg37_1 : addCountBin18.loopR c_36 37 1 cpref_37_1 c_36 = c_37 :=
  cnt_loopR_step cSeg37_0 crstep_37_1

set_option maxRecDepth 16384 in
theorem c37 : runCountDp18 (bins18For 1) 37 919 = c_37 :=
  runCountDp18_oneBin_of_loopR c36 cnonempty_37 crmax_37 ccoeffs_37 cSeg37_1

set_option maxRecDepth 16384 in
theorem cSeg38_0 : addCountBin18.loopR c_37 38 1 cpref_38_0 c_37 = cr_38_0 :=
  crstep_38_0

set_option maxRecDepth 16384 in
theorem cSeg38_1 : addCountBin18.loopR c_37 38 1 cpref_38_1 c_37 = c_38 :=
  cnt_loopR_step cSeg38_0 crstep_38_1

set_option maxRecDepth 16384 in
theorem c38 : runCountDp18 (bins18For 1) 38 919 = c_38 :=
  runCountDp18_oneBin_of_loopR c37 cnonempty_38 crmax_38 ccoeffs_38 cSeg38_1

set_option maxRecDepth 16384 in
theorem cSeg39_0 : addCountBin18.loopR c_38 39 1 cpref_39_0 c_38 = cr_39_0 :=
  crstep_39_0

set_option maxRecDepth 16384 in
theorem cSeg39_1 : addCountBin18.loopR c_38 39 1 cpref_39_1 c_38 = c_39 :=
  cnt_loopR_step cSeg39_0 crstep_39_1

set_option maxRecDepth 16384 in
theorem c39 : runCountDp18 (bins18For 1) 39 919 = c_39 :=
  runCountDp18_oneBin_of_loopR c38 cnonempty_39 crmax_39 ccoeffs_39 cSeg39_1

set_option maxRecDepth 16384 in
theorem cSeg40_0 : addCountBin18.loopR c_39 40 1 cpref_40_0 c_39 = cr_40_0 :=
  crstep_40_0

set_option maxRecDepth 16384 in
theorem cSeg40_1 : addCountBin18.loopR c_39 40 1 cpref_40_1 c_39 = c_40 :=
  cnt_loopR_step cSeg40_0 crstep_40_1

set_option maxRecDepth 16384 in
theorem c40 : runCountDp18 (bins18For 1) 40 919 = c_40 :=
  runCountDp18_oneBin_of_loopR c39 cnonempty_40 crmax_40 ccoeffs_40 cSeg40_1

set_option maxRecDepth 16384 in
theorem cSeg41_0 : addCountBin18.loopR c_40 41 1 cpref_41_0 c_40 = cr_41_0 :=
  crstep_41_0

set_option maxRecDepth 16384 in
theorem cSeg41_1 : addCountBin18.loopR c_40 41 1 cpref_41_1 c_40 = c_41 :=
  cnt_loopR_step cSeg41_0 crstep_41_1

set_option maxRecDepth 16384 in
theorem c41 : runCountDp18 (bins18For 1) 41 919 = c_41 :=
  runCountDp18_oneBin_of_loopR c40 cnonempty_41 crmax_41 ccoeffs_41 cSeg41_1

set_option maxRecDepth 16384 in
theorem cSeg42_0 : addCountBin18.loopR c_41 42 1 cpref_42_0 c_41 = cr_42_0 :=
  crstep_42_0

set_option maxRecDepth 16384 in
theorem cSeg42_1 : addCountBin18.loopR c_41 42 1 cpref_42_1 c_41 = c_42 :=
  cnt_loopR_step cSeg42_0 crstep_42_1

set_option maxRecDepth 16384 in
theorem c42 : runCountDp18 (bins18For 1) 42 919 = c_42 :=
  runCountDp18_oneBin_of_loopR c41 cnonempty_42 crmax_42 ccoeffs_42 cSeg42_1

set_option maxRecDepth 16384 in
theorem cSeg43_0 : addCountBin18.loopR c_42 43 1 cpref_43_0 c_42 = cr_43_0 :=
  crstep_43_0

set_option maxRecDepth 16384 in
theorem cSeg43_1 : addCountBin18.loopR c_42 43 1 cpref_43_1 c_42 = c_43 :=
  cnt_loopR_step cSeg43_0 crstep_43_1

set_option maxRecDepth 16384 in
theorem c43 : runCountDp18 (bins18For 1) 43 919 = c_43 :=
  runCountDp18_oneBin_of_loopR c42 cnonempty_43 crmax_43 ccoeffs_43 cSeg43_1

set_option maxRecDepth 16384 in
theorem cSeg44_0 : addCountBin18.loopR c_43 44 1 cpref_44_0 c_43 = cr_44_0 :=
  crstep_44_0

set_option maxRecDepth 16384 in
theorem cSeg44_1 : addCountBin18.loopR c_43 44 1 cpref_44_1 c_43 = c_44 :=
  cnt_loopR_step cSeg44_0 crstep_44_1

set_option maxRecDepth 16384 in
theorem c44 : runCountDp18 (bins18For 1) 44 919 = c_44 :=
  runCountDp18_oneBin_of_loopR c43 cnonempty_44 crmax_44 ccoeffs_44 cSeg44_1

set_option maxRecDepth 16384 in
theorem cSeg45_0 : addCountBin18.loopR c_44 45 1 cpref_45_0 c_44 = cr_45_0 :=
  crstep_45_0

set_option maxRecDepth 16384 in
theorem cSeg45_1 : addCountBin18.loopR c_44 45 1 cpref_45_1 c_44 = c_45 :=
  cnt_loopR_step cSeg45_0 crstep_45_1

set_option maxRecDepth 16384 in
theorem c45 : runCountDp18 (bins18For 1) 45 919 = c_45 :=
  runCountDp18_oneBin_of_loopR c44 cnonempty_45 crmax_45 ccoeffs_45 cSeg45_1

set_option maxRecDepth 16384 in
theorem cSeg46_0 : addCountBin18.loopR c_45 46 1 cpref_46_0 c_45 = cr_46_0 :=
  crstep_46_0

set_option maxRecDepth 16384 in
theorem cSeg46_1 : addCountBin18.loopR c_45 46 1 cpref_46_1 c_45 = c_46 :=
  cnt_loopR_step cSeg46_0 crstep_46_1

set_option maxRecDepth 16384 in
theorem c46 : runCountDp18 (bins18For 1) 46 919 = c_46 :=
  runCountDp18_oneBin_of_loopR c45 cnonempty_46 crmax_46 ccoeffs_46 cSeg46_1

set_option maxRecDepth 16384 in
theorem cSeg47_0 : addCountBin18.loopR c_46 47 1 cpref_47_0 c_46 = cr_47_0 :=
  crstep_47_0

set_option maxRecDepth 16384 in
theorem cSeg47_1 : addCountBin18.loopR c_46 47 1 cpref_47_1 c_46 = c_47 :=
  cnt_loopR_step cSeg47_0 crstep_47_1

set_option maxRecDepth 16384 in
theorem c47 : runCountDp18 (bins18For 1) 47 919 = c_47 :=
  runCountDp18_oneBin_of_loopR c46 cnonempty_47 crmax_47 ccoeffs_47 cSeg47_1

set_option maxRecDepth 16384 in
theorem cSeg48_0 : addCountBin18.loopR c_47 48 1 cpref_48_0 c_47 = cr_48_0 :=
  crstep_48_0

set_option maxRecDepth 16384 in
theorem cSeg48_1 : addCountBin18.loopR c_47 48 1 cpref_48_1 c_47 = c_48 :=
  cnt_loopR_step cSeg48_0 crstep_48_1

set_option maxRecDepth 16384 in
theorem c48 : runCountDp18 (bins18For 1) 48 919 = c_48 :=
  runCountDp18_oneBin_of_loopR c47 cnonempty_48 crmax_48 ccoeffs_48 cSeg48_1

set_option maxRecDepth 16384 in
theorem c49 : runCountDp18 (bins18For 1) 49 919 = c_49 :=
  runCountDp18_step (by decide) c48 cstep_49

set_option maxRecDepth 16384 in
theorem c50 : runCountDp18 (bins18For 1) 50 919 = c_50 :=
  runCountDp18_step (by decide) c49 cstep_50

set_option maxRecDepth 16384 in
theorem c51 : runCountDp18 (bins18For 1) 51 919 = c_51 :=
  runCountDp18_step (by decide) c50 cstep_51

set_option maxRecDepth 16384 in
theorem c52 : runCountDp18 (bins18For 1) 52 919 = c_52 :=
  runCountDp18_step (by decide) c51 cstep_52

set_option maxRecDepth 16384 in
theorem c53 : runCountDp18 (bins18For 1) 53 919 = c_53 :=
  runCountDp18_step (by decide) c52 cstep_53

set_option maxRecDepth 16384 in
theorem c54 : runCountDp18 (bins18For 1) 54 919 = c_54 :=
  runCountDp18_step (by decide) c53 cstep_54

set_option maxRecDepth 16384 in
theorem c55 : runCountDp18 (bins18For 1) 55 919 = c_55 :=
  runCountDp18_step (by decide) c54 cstep_55

set_option maxRecDepth 16384 in
theorem c56 : runCountDp18 (bins18For 1) 56 919 = c_56 :=
  runCountDp18_step (by decide) c55 cstep_56

set_option maxRecDepth 16384 in
theorem c57 : runCountDp18 (bins18For 1) 57 919 = c_57 :=
  runCountDp18_step (by decide) c56 cstep_57

set_option maxRecDepth 16384 in
theorem c58 : runCountDp18 (bins18For 1) 58 919 = c_58 :=
  runCountDp18_step (by decide) c57 cstep_58

set_option maxRecDepth 16384 in
theorem c59 : runCountDp18 (bins18For 1) 59 919 = c_59 :=
  runCountDp18_step (by decide) c58 cstep_59

set_option maxRecDepth 16384 in
theorem c60 : runCountDp18 (bins18For 1) 60 919 = c_60 :=
  runCountDp18_step (by decide) c59 cstep_60

set_option maxRecDepth 16384 in
theorem c61 : runCountDp18 (bins18For 1) 61 919 = c_61 :=
  runCountDp18_step (by decide) c60 cstep_61

set_option maxRecDepth 16384 in
theorem c62 : runCountDp18 (bins18For 1) 62 919 = c_62 :=
  runCountDp18_step (by decide) c61 cstep_62

set_option maxRecDepth 16384 in
theorem c63 : runCountDp18 (bins18For 1) 63 919 = c_63 :=
  runCountDp18_step (by decide) c62 cstep_63

set_option maxRecDepth 16384 in
theorem c64 : runCountDp18 (bins18For 1) 64 919 = c_64 :=
  runCountDp18_step (by decide) c63 cstep_64

set_option maxRecDepth 16384 in
theorem c65 : runCountDp18 (bins18For 1) 65 919 = c_65 :=
  runCountDp18_step (by decide) c64 cstep_65

set_option maxRecDepth 16384 in
theorem c66 : runCountDp18 (bins18For 1) 66 919 = c_66 :=
  runCountDp18_step (by decide) c65 cstep_66

set_option maxRecDepth 16384 in
theorem c67 : runCountDp18 (bins18For 1) 67 919 = c_67 :=
  runCountDp18_step (by decide) c66 cstep_67

set_option maxRecDepth 16384 in
theorem c68 : runCountDp18 (bins18For 1) 68 919 = c_68 :=
  runCountDp18_step (by decide) c67 cstep_68

set_option maxRecDepth 16384 in
theorem c69 : runCountDp18 (bins18For 1) 69 919 = c_69 :=
  runCountDp18_step (by decide) c68 cstep_69

set_option maxRecDepth 16384 in
theorem c70 : runCountDp18 (bins18For 1) 70 919 = c_70 :=
  runCountDp18_step (by decide) c69 cstep_70

set_option maxRecDepth 16384 in
theorem c71 : runCountDp18 (bins18For 1) 71 919 = c_71 :=
  runCountDp18_step (by decide) c70 cstep_71

set_option maxRecDepth 16384 in
theorem c72 : runCountDp18 (bins18For 1) 72 919 = c_72 :=
  runCountDp18_step (by decide) c71 cstep_72

set_option maxRecDepth 16384 in
theorem c73 : runCountDp18 (bins18For 1) 73 919 = c_73 :=
  runCountDp18_step (by decide) c72 cstep_73

set_option maxRecDepth 16384 in
theorem c74 : runCountDp18 (bins18For 1) 74 919 = c_74 :=
  runCountDp18_step (by decide) c73 cstep_74

set_option maxRecDepth 16384 in
theorem c75 : runCountDp18 (bins18For 1) 75 919 = c_75 :=
  runCountDp18_step (by decide) c74 cstep_75

set_option maxRecDepth 16384 in
theorem c76 : runCountDp18 (bins18For 1) 76 919 = c_76 :=
  runCountDp18_step (by decide) c75 cstep_76

set_option maxRecDepth 16384 in
theorem c77 : runCountDp18 (bins18For 1) 77 919 = c_77 :=
  runCountDp18_step (by decide) c76 cstep_77

set_option maxRecDepth 16384 in
theorem c78 : runCountDp18 (bins18For 1) 78 919 = c_78 :=
  runCountDp18_step (by decide) c77 cstep_78

set_option maxRecDepth 16384 in
theorem c79 : runCountDp18 (bins18For 1) 79 919 = c_79 :=
  runCountDp18_step (by decide) c78 cstep_79

set_option maxRecDepth 16384 in
theorem c80 : runCountDp18 (bins18For 1) 80 919 = c_80 :=
  runCountDp18_step (by decide) c79 cstep_80

set_option maxRecDepth 16384 in
theorem c81 : runCountDp18 (bins18For 1) 81 919 = c_81 :=
  runCountDp18_step (by decide) c80 cstep_81

set_option maxRecDepth 16384 in
theorem c83 : runCountDp18 (bins18For 1) 83 919 = c_83 :=
  runCountDp18_step (by decide) c81 cstep_83

set_option maxRecDepth 16384 in
theorem c85 : runCountDp18 (bins18For 1) 85 919 = c_85 :=
  runCountDp18_step (by decide) c83 cstep_85

set_option maxRecDepth 16384 in
theorem c86 : runCountDp18 (bins18For 1) 86 919 = c_86 :=
  runCountDp18_step (by decide) c85 cstep_86

set_option maxRecDepth 16384 in
theorem c87 : runCountDp18 (bins18For 1) 87 919 = c_87 :=
  runCountDp18_step (by decide) c86 cstep_87

set_option maxRecDepth 16384 in
theorem c88 : runCountDp18 (bins18For 1) 88 919 = c_88 :=
  runCountDp18_step (by decide) c87 cstep_88

set_option maxRecDepth 16384 in
theorem c90 : runCountDp18 (bins18For 1) 90 919 = c_90 :=
  runCountDp18_step (by decide) c88 cstep_90

set_option maxRecDepth 16384 in
theorem c91 : runCountDp18 (bins18For 1) 91 919 = c_91 :=
  runCountDp18_step (by decide) c90 cstep_91

set_option maxRecDepth 16384 in
theorem c93 : runCountDp18 (bins18For 1) 93 919 = c_93 :=
  runCountDp18_step (by decide) c91 cstep_93

set_option maxRecDepth 16384 in
theorem c94 : runCountDp18 (bins18For 1) 94 919 = c_94 :=
  runCountDp18_step (by decide) c93 cstep_94

set_option maxRecDepth 16384 in
theorem c96 : runCountDp18 (bins18For 1) 96 919 = c_96 :=
  runCountDp18_step (by decide) c94 cstep_96

set_option maxRecDepth 16384 in
theorem c97 : runCountDp18 (bins18For 1) 97 919 = c_97 :=
  runCountDp18_step (by decide) c96 cstep_97

set_option maxRecDepth 16384 in
theorem c99 : runCountDp18 (bins18For 1) 99 919 = c_99 :=
  runCountDp18_step (by decide) c97 cstep_99

set_option maxRecDepth 16384 in
theorem c100 : runCountDp18 (bins18For 1) 100 919 = c_100 :=
  runCountDp18_step (by decide) c99 cstep_100

set_option maxRecDepth 16384 in
theorem c102 : runCountDp18 (bins18For 1) 102 919 = c_102 :=
  runCountDp18_step (by decide) c100 cstep_102

set_option maxRecDepth 16384 in
theorem c103 : runCountDp18 (bins18For 1) 103 919 = c_103 :=
  runCountDp18_step (by decide) c102 cstep_103

set_option maxRecDepth 16384 in
theorem c105 : runCountDp18 (bins18For 1) 105 919 = c_105 :=
  runCountDp18_step (by decide) c103 cstep_105

set_option maxRecDepth 16384 in
theorem c106 : runCountDp18 (bins18For 1) 106 919 = c_106 :=
  runCountDp18_step (by decide) c105 cstep_106

set_option maxRecDepth 16384 in
theorem c108 : runCountDp18 (bins18For 1) 108 919 = c_108 :=
  runCountDp18_step (by decide) c106 cstep_108

set_option maxRecDepth 16384 in
theorem c109 : runCountDp18 (bins18For 1) 109 919 = c_109 :=
  runCountDp18_step (by decide) c108 cstep_109

set_option maxRecDepth 16384 in
theorem c111 : runCountDp18 (bins18For 1) 111 919 = c_111 :=
  runCountDp18_step (by decide) c109 cstep_111

set_option maxRecDepth 16384 in
theorem c113 : runCountDp18 (bins18For 1) 113 919 = c_113 :=
  runCountDp18_step (by decide) c111 cstep_113

set_option maxRecDepth 16384 in
theorem c116 : runCountDp18 (bins18For 1) 116 919 = c_116 :=
  runCountDp18_step (by decide) c113 cstep_116

set_option maxRecDepth 16384 in
theorem c118 : runCountDp18 (bins18For 1) 118 919 = c_118 :=
  runCountDp18_step (by decide) c116 cstep_118

set_option maxRecDepth 16384 in
theorem c120 : runCountDp18 (bins18For 1) 120 919 = c_120 :=
  runCountDp18_step (by decide) c118 cstep_120

set_option maxRecDepth 16384 in
theorem c123 : runCountDp18 (bins18For 1) 123 919 = c_123 :=
  runCountDp18_step (by decide) c120 cstep_123

set_option maxRecDepth 16384 in
theorem c125 : runCountDp18 (bins18For 1) 125 919 = c_125 :=
  runCountDp18_step (by decide) c123 cstep_125

set_option maxRecDepth 16384 in
theorem c127 : runCountDp18 (bins18For 1) 127 919 = c_127 :=
  runCountDp18_step (by decide) c125 cstep_127

set_option maxRecDepth 16384 in
theorem c129 : runCountDp18 (bins18For 1) 129 919 = c_129 :=
  runCountDp18_step (by decide) c127 cstep_129

set_option maxRecDepth 16384 in
theorem c132 : runCountDp18 (bins18For 1) 132 919 = c_132 :=
  runCountDp18_step (by decide) c129 cstep_132

set_option maxRecDepth 16384 in
theorem c134 : runCountDp18 (bins18For 1) 134 919 = c_134 :=
  runCountDp18_step (by decide) c132 cstep_134

set_option maxRecDepth 16384 in
theorem c136 : runCountDp18 (bins18For 1) 136 919 = c_136 :=
  runCountDp18_step (by decide) c134 cstep_136

set_option maxRecDepth 16384 in
theorem c139 : runCountDp18 (bins18For 1) 139 919 = c_139 :=
  runCountDp18_step (by decide) c136 cstep_139

set_option maxRecDepth 16384 in
theorem c141 : runCountDp18 (bins18For 1) 141 919 = c_141 :=
  runCountDp18_step (by decide) c139 cstep_141

set_option maxRecDepth 16384 in
theorem c143 : runCountDp18 (bins18For 1) 143 919 = c_143 :=
  runCountDp18_step (by decide) c141 cstep_143

set_option maxRecDepth 16384 in
theorem c146 : runCountDp18 (bins18For 1) 146 919 = c_146 :=
  runCountDp18_step (by decide) c143 cstep_146

set_option maxRecDepth 16384 in
theorem c149 : runCountDp18 (bins18For 1) 149 919 = c_149 :=
  runCountDp18_step (by decide) c146 cstep_149

set_option maxRecDepth 16384 in
theorem c153 : runCountDp18 (bins18For 1) 153 919 = c_153 :=
  runCountDp18_step (by decide) c149 cstep_153

set_option maxRecDepth 16384 in
theorem c156 : runCountDp18 (bins18For 1) 156 919 = c_156 :=
  runCountDp18_step (by decide) c153 cstep_156

set_option maxRecDepth 16384 in
theorem c159 : runCountDp18 (bins18For 1) 159 919 = c_159 :=
  runCountDp18_step (by decide) c156 cstep_159

set_option maxRecDepth 16384 in
theorem c163 : runCountDp18 (bins18For 1) 163 919 = c_163 :=
  runCountDp18_step (by decide) c159 cstep_163

end K2Combined.Low
end BuchstabSwitchingK2.FiniteSlabs
