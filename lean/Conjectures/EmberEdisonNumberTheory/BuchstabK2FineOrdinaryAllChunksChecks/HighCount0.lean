import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps002.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps003.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps004.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps005.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps006.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps007.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps008.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps009.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps010.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps011.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps012.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps013.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps014.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps015.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps016.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps017.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps018.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps019.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps020.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps021.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps022.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps023.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps024.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps025.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps026.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps027.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps028.Archive

namespace BuchstabSwitchingK2.FiniteSlabs
namespace K2Combined.High
open TrajT1Hi

set_option maxRecDepth 16384 in
theorem c0 : runCountDp18 (bins18For 1) 0 1962 = c_0 :=
  rfl

set_option maxRecDepth 16384 in
theorem c2 : runCountDp18 (bins18For 1) 2 1962 = c_2 :=
  runCountDp18_step (by decide) c0 cstep_2

set_option maxRecDepth 16384 in
theorem cSeg3_0 : addCountBin18.loopR c_2 3 1 cpref_3_0 c_2 = cr_3_0 :=
  crstep_3_0

set_option maxRecDepth 16384 in
theorem cSeg3_1 : addCountBin18.loopR c_2 3 1 cpref_3_1 c_2 = c_3 :=
  cnt_loopR_step cSeg3_0 crstep_3_1

set_option maxRecDepth 16384 in
theorem c3 : runCountDp18 (bins18For 1) 3 1962 = c_3 :=
  runCountDp18_oneBin_of_loopR c2 cnonempty_3 crmax_3 ccoeffs_3 cSeg3_1

set_option maxRecDepth 16384 in
theorem cSeg4_0 : addCountBin18.loopR c_3 4 1 cpref_4_0 c_3 = cr_4_0 :=
  crstep_4_0

set_option maxRecDepth 16384 in
theorem cSeg4_1 : addCountBin18.loopR c_3 4 1 cpref_4_1 c_3 = cr_4_1 :=
  cnt_loopR_step cSeg4_0 crstep_4_1

set_option maxRecDepth 16384 in
theorem cSeg4_2 : addCountBin18.loopR c_3 4 1 cpref_4_2 c_3 = c_4 :=
  cnt_loopR_step cSeg4_1 crstep_4_2

set_option maxRecDepth 16384 in
theorem c4 : runCountDp18 (bins18For 1) 4 1962 = c_4 :=
  runCountDp18_oneBin_of_loopR c3 cnonempty_4 crmax_4 ccoeffs_4 cSeg4_2

set_option maxRecDepth 16384 in
theorem cSeg5_0 : addCountBin18.loopR c_4 5 1 cpref_5_0 c_4 = cr_5_0 :=
  crstep_5_0

set_option maxRecDepth 16384 in
theorem cSeg5_1 : addCountBin18.loopR c_4 5 1 cpref_5_1 c_4 = cr_5_1 :=
  cnt_loopR_step cSeg5_0 crstep_5_1

set_option maxRecDepth 16384 in
theorem cSeg5_2 : addCountBin18.loopR c_4 5 1 cpref_5_2 c_4 = cr_5_2 :=
  cnt_loopR_step cSeg5_1 crstep_5_2

set_option maxRecDepth 16384 in
theorem cSeg5_3 : addCountBin18.loopR c_4 5 1 cpref_5_3 c_4 = cr_5_3 :=
  cnt_loopR_step cSeg5_2 crstep_5_3

set_option maxRecDepth 16384 in
theorem cSeg5_4 : addCountBin18.loopR c_4 5 1 cpref_5_4 c_4 = cr_5_4 :=
  cnt_loopR_step cSeg5_3 crstep_5_4

set_option maxRecDepth 16384 in
theorem cSeg5_5 : addCountBin18.loopR c_4 5 1 cpref_5_5 c_4 = c_5 :=
  cnt_loopR_step cSeg5_4 crstep_5_5

set_option maxRecDepth 16384 in
theorem c5 : runCountDp18 (bins18For 1) 5 1962 = c_5 :=
  runCountDp18_oneBin_of_loopR c4 cnonempty_5 crmax_5 ccoeffs_5 cSeg5_5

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
theorem cSeg6_5 : addCountBin18.loopR c_5 6 1 cpref_6_5 c_5 = cr_6_5 :=
  cnt_loopR_step cSeg6_4 crstep_6_5

set_option maxRecDepth 16384 in
theorem cSeg6_6 : addCountBin18.loopR c_5 6 1 cpref_6_6 c_5 = cr_6_6 :=
  cnt_loopR_step cSeg6_5 crstep_6_6

set_option maxRecDepth 16384 in
theorem cSeg6_7 : addCountBin18.loopR c_5 6 1 cpref_6_7 c_5 = cr_6_7 :=
  cnt_loopR_step cSeg6_6 crstep_6_7

set_option maxRecDepth 16384 in
theorem cSeg6_8 : addCountBin18.loopR c_5 6 1 cpref_6_8 c_5 = cr_6_8 :=
  cnt_loopR_step cSeg6_7 crstep_6_8

set_option maxRecDepth 16384 in
theorem cSeg6_9 : addCountBin18.loopR c_5 6 1 cpref_6_9 c_5 = cr_6_9 :=
  cnt_loopR_step cSeg6_8 crstep_6_9

set_option maxRecDepth 16384 in
theorem cSeg6_10 : addCountBin18.loopR c_5 6 1 cpref_6_10 c_5 = cr_6_10 :=
  cnt_loopR_step cSeg6_9 crstep_6_10

set_option maxRecDepth 16384 in
theorem cSeg6_11 : addCountBin18.loopR c_5 6 1 cpref_6_11 c_5 = cr_6_11 :=
  cnt_loopR_step cSeg6_10 crstep_6_11

set_option maxRecDepth 16384 in
theorem cSeg6_12 : addCountBin18.loopR c_5 6 1 cpref_6_12 c_5 = cr_6_12 :=
  cnt_loopR_step cSeg6_11 crstep_6_12

set_option maxRecDepth 16384 in
theorem cSeg6_13 : addCountBin18.loopR c_5 6 1 cpref_6_13 c_5 = c_6 :=
  cnt_loopR_step cSeg6_12 crstep_6_13

set_option maxRecDepth 16384 in
theorem c6 : runCountDp18 (bins18For 1) 6 1962 = c_6 :=
  runCountDp18_oneBin_of_loopR c5 cnonempty_6 crmax_6 ccoeffs_6 cSeg6_13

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
theorem cSeg7_8 : addCountBin18.loopR c_6 7 1 cpref_7_8 c_6 = cr_7_8 :=
  cnt_loopR_step cSeg7_7 crstep_7_8

set_option maxRecDepth 16384 in
theorem cSeg7_9 : addCountBin18.loopR c_6 7 1 cpref_7_9 c_6 = cr_7_9 :=
  cnt_loopR_step cSeg7_8 crstep_7_9

set_option maxRecDepth 16384 in
theorem cSeg7_10 : addCountBin18.loopR c_6 7 1 cpref_7_10 c_6 = cr_7_10 :=
  cnt_loopR_step cSeg7_9 crstep_7_10

set_option maxRecDepth 16384 in
theorem cSeg7_11 : addCountBin18.loopR c_6 7 1 cpref_7_11 c_6 = cr_7_11 :=
  cnt_loopR_step cSeg7_10 crstep_7_11

set_option maxRecDepth 16384 in
theorem cSeg7_12 : addCountBin18.loopR c_6 7 1 cpref_7_12 c_6 = cr_7_12 :=
  cnt_loopR_step cSeg7_11 crstep_7_12

set_option maxRecDepth 16384 in
theorem cSeg7_13 : addCountBin18.loopR c_6 7 1 cpref_7_13 c_6 = cr_7_13 :=
  cnt_loopR_step cSeg7_12 crstep_7_13

set_option maxRecDepth 16384 in
theorem cSeg7_14 : addCountBin18.loopR c_6 7 1 cpref_7_14 c_6 = cr_7_14 :=
  cnt_loopR_step cSeg7_13 crstep_7_14

set_option maxRecDepth 16384 in
theorem cSeg7_15 : addCountBin18.loopR c_6 7 1 cpref_7_15 c_6 = cr_7_15 :=
  cnt_loopR_step cSeg7_14 crstep_7_15

set_option maxRecDepth 16384 in
theorem cSeg7_16 : addCountBin18.loopR c_6 7 1 cpref_7_16 c_6 = cr_7_16 :=
  cnt_loopR_step cSeg7_15 crstep_7_16

set_option maxRecDepth 16384 in
theorem cSeg7_17 : addCountBin18.loopR c_6 7 1 cpref_7_17 c_6 = cr_7_17 :=
  cnt_loopR_step cSeg7_16 crstep_7_17

set_option maxRecDepth 16384 in
theorem cSeg7_18 : addCountBin18.loopR c_6 7 1 cpref_7_18 c_6 = cr_7_18 :=
  cnt_loopR_step cSeg7_17 crstep_7_18

set_option maxRecDepth 16384 in
theorem cSeg7_19 : addCountBin18.loopR c_6 7 1 cpref_7_19 c_6 = cr_7_19 :=
  cnt_loopR_step cSeg7_18 crstep_7_19

set_option maxRecDepth 16384 in
theorem cSeg7_20 : addCountBin18.loopR c_6 7 1 cpref_7_20 c_6 = cr_7_20 :=
  cnt_loopR_step cSeg7_19 crstep_7_20

set_option maxRecDepth 16384 in
theorem cSeg7_21 : addCountBin18.loopR c_6 7 1 cpref_7_21 c_6 = cr_7_21 :=
  cnt_loopR_step cSeg7_20 crstep_7_21

set_option maxRecDepth 16384 in
theorem cSeg7_22 : addCountBin18.loopR c_6 7 1 cpref_7_22 c_6 = cr_7_22 :=
  cnt_loopR_step cSeg7_21 crstep_7_22

set_option maxRecDepth 16384 in
theorem cSeg7_23 : addCountBin18.loopR c_6 7 1 cpref_7_23 c_6 = cr_7_23 :=
  cnt_loopR_step cSeg7_22 crstep_7_23

set_option maxRecDepth 16384 in
theorem cSeg7_24 : addCountBin18.loopR c_6 7 1 cpref_7_24 c_6 = cr_7_24 :=
  cnt_loopR_step cSeg7_23 crstep_7_24

set_option maxRecDepth 16384 in
theorem cSeg7_25 : addCountBin18.loopR c_6 7 1 cpref_7_25 c_6 = cr_7_25 :=
  cnt_loopR_step cSeg7_24 crstep_7_25

set_option maxRecDepth 16384 in
theorem cSeg7_26 : addCountBin18.loopR c_6 7 1 cpref_7_26 c_6 = c_7 :=
  cnt_loopR_step cSeg7_25 crstep_7_26

set_option maxRecDepth 16384 in
theorem c7 : runCountDp18 (bins18For 1) 7 1962 = c_7 :=
  runCountDp18_oneBin_of_loopR c6 cnonempty_7 crmax_7 ccoeffs_7 cSeg7_26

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
theorem cSeg8_7 : addCountBin18.loopR c_7 8 1 cpref_8_7 c_7 = cr_8_7 :=
  cnt_loopR_step cSeg8_6 crstep_8_7

set_option maxRecDepth 16384 in
theorem cSeg8_8 : addCountBin18.loopR c_7 8 1 cpref_8_8 c_7 = cr_8_8 :=
  cnt_loopR_step cSeg8_7 crstep_8_8

set_option maxRecDepth 16384 in
theorem cSeg8_9 : addCountBin18.loopR c_7 8 1 cpref_8_9 c_7 = cr_8_9 :=
  cnt_loopR_step cSeg8_8 crstep_8_9

set_option maxRecDepth 16384 in
theorem cSeg8_10 : addCountBin18.loopR c_7 8 1 cpref_8_10 c_7 = cr_8_10 :=
  cnt_loopR_step cSeg8_9 crstep_8_10

set_option maxRecDepth 16384 in
theorem cSeg8_11 : addCountBin18.loopR c_7 8 1 cpref_8_11 c_7 = cr_8_11 :=
  cnt_loopR_step cSeg8_10 crstep_8_11

set_option maxRecDepth 16384 in
theorem cSeg8_12 : addCountBin18.loopR c_7 8 1 cpref_8_12 c_7 = cr_8_12 :=
  cnt_loopR_step cSeg8_11 crstep_8_12

set_option maxRecDepth 16384 in
theorem cSeg8_13 : addCountBin18.loopR c_7 8 1 cpref_8_13 c_7 = cr_8_13 :=
  cnt_loopR_step cSeg8_12 crstep_8_13

set_option maxRecDepth 16384 in
theorem cSeg8_14 : addCountBin18.loopR c_7 8 1 cpref_8_14 c_7 = cr_8_14 :=
  cnt_loopR_step cSeg8_13 crstep_8_14

set_option maxRecDepth 16384 in
theorem cSeg8_15 : addCountBin18.loopR c_7 8 1 cpref_8_15 c_7 = cr_8_15 :=
  cnt_loopR_step cSeg8_14 crstep_8_15

set_option maxRecDepth 16384 in
theorem cSeg8_16 : addCountBin18.loopR c_7 8 1 cpref_8_16 c_7 = cr_8_16 :=
  cnt_loopR_step cSeg8_15 crstep_8_16

set_option maxRecDepth 16384 in
theorem cSeg8_17 : addCountBin18.loopR c_7 8 1 cpref_8_17 c_7 = cr_8_17 :=
  cnt_loopR_step cSeg8_16 crstep_8_17

set_option maxRecDepth 16384 in
theorem cSeg8_18 : addCountBin18.loopR c_7 8 1 cpref_8_18 c_7 = cr_8_18 :=
  cnt_loopR_step cSeg8_17 crstep_8_18

set_option maxRecDepth 16384 in
theorem cSeg8_19 : addCountBin18.loopR c_7 8 1 cpref_8_19 c_7 = cr_8_19 :=
  cnt_loopR_step cSeg8_18 crstep_8_19

set_option maxRecDepth 16384 in
theorem cSeg8_20 : addCountBin18.loopR c_7 8 1 cpref_8_20 c_7 = cr_8_20 :=
  cnt_loopR_step cSeg8_19 crstep_8_20

set_option maxRecDepth 16384 in
theorem cSeg8_21 : addCountBin18.loopR c_7 8 1 cpref_8_21 c_7 = cr_8_21 :=
  cnt_loopR_step cSeg8_20 crstep_8_21

set_option maxRecDepth 16384 in
theorem cSeg8_22 : addCountBin18.loopR c_7 8 1 cpref_8_22 c_7 = cr_8_22 :=
  cnt_loopR_step cSeg8_21 crstep_8_22

set_option maxRecDepth 16384 in
theorem cSeg8_23 : addCountBin18.loopR c_7 8 1 cpref_8_23 c_7 = cr_8_23 :=
  cnt_loopR_step cSeg8_22 crstep_8_23

set_option maxRecDepth 16384 in
theorem cSeg8_24 : addCountBin18.loopR c_7 8 1 cpref_8_24 c_7 = cr_8_24 :=
  cnt_loopR_step cSeg8_23 crstep_8_24

set_option maxRecDepth 16384 in
theorem cSeg8_25 : addCountBin18.loopR c_7 8 1 cpref_8_25 c_7 = cr_8_25 :=
  cnt_loopR_step cSeg8_24 crstep_8_25

set_option maxRecDepth 16384 in
theorem cSeg8_26 : addCountBin18.loopR c_7 8 1 cpref_8_26 c_7 = cr_8_26 :=
  cnt_loopR_step cSeg8_25 crstep_8_26

set_option maxRecDepth 16384 in
theorem cSeg8_27 : addCountBin18.loopR c_7 8 1 cpref_8_27 c_7 = cr_8_27 :=
  cnt_loopR_step cSeg8_26 crstep_8_27

set_option maxRecDepth 16384 in
theorem cSeg8_28 : addCountBin18.loopR c_7 8 1 cpref_8_28 c_7 = cr_8_28 :=
  cnt_loopR_step cSeg8_27 crstep_8_28

set_option maxRecDepth 16384 in
theorem cSeg8_29 : addCountBin18.loopR c_7 8 1 cpref_8_29 c_7 = cr_8_29 :=
  cnt_loopR_step cSeg8_28 crstep_8_29

set_option maxRecDepth 16384 in
theorem cSeg8_30 : addCountBin18.loopR c_7 8 1 cpref_8_30 c_7 = cr_8_30 :=
  cnt_loopR_step cSeg8_29 crstep_8_30

set_option maxRecDepth 16384 in
theorem cSeg8_31 : addCountBin18.loopR c_7 8 1 cpref_8_31 c_7 = cr_8_31 :=
  cnt_loopR_step cSeg8_30 crstep_8_31

set_option maxRecDepth 16384 in
theorem cSeg8_32 : addCountBin18.loopR c_7 8 1 cpref_8_32 c_7 = cr_8_32 :=
  cnt_loopR_step cSeg8_31 crstep_8_32

set_option maxRecDepth 16384 in
theorem cSeg8_33 : addCountBin18.loopR c_7 8 1 cpref_8_33 c_7 = cr_8_33 :=
  cnt_loopR_step cSeg8_32 crstep_8_33

set_option maxRecDepth 16384 in
theorem cSeg8_34 : addCountBin18.loopR c_7 8 1 cpref_8_34 c_7 = cr_8_34 :=
  cnt_loopR_step cSeg8_33 crstep_8_34

set_option maxRecDepth 16384 in
theorem cSeg8_35 : addCountBin18.loopR c_7 8 1 cpref_8_35 c_7 = cr_8_35 :=
  cnt_loopR_step cSeg8_34 crstep_8_35

set_option maxRecDepth 16384 in
theorem cSeg8_36 : addCountBin18.loopR c_7 8 1 cpref_8_36 c_7 = cr_8_36 :=
  cnt_loopR_step cSeg8_35 crstep_8_36

set_option maxRecDepth 16384 in
theorem cSeg8_37 : addCountBin18.loopR c_7 8 1 cpref_8_37 c_7 = c_8 :=
  cnt_loopR_step cSeg8_36 crstep_8_37

set_option maxRecDepth 16384 in
theorem c8 : runCountDp18 (bins18For 1) 8 1962 = c_8 :=
  runCountDp18_oneBin_of_loopR c7 cnonempty_8 crmax_8 ccoeffs_8 cSeg8_37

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
theorem cSeg9_6 : addCountBin18.loopR c_8 9 1 cpref_9_6 c_8 = cr_9_6 :=
  cnt_loopR_step cSeg9_5 crstep_9_6

set_option maxRecDepth 16384 in
theorem cSeg9_7 : addCountBin18.loopR c_8 9 1 cpref_9_7 c_8 = cr_9_7 :=
  cnt_loopR_step cSeg9_6 crstep_9_7

set_option maxRecDepth 16384 in
theorem cSeg9_8 : addCountBin18.loopR c_8 9 1 cpref_9_8 c_8 = cr_9_8 :=
  cnt_loopR_step cSeg9_7 crstep_9_8

set_option maxRecDepth 16384 in
theorem cSeg9_9 : addCountBin18.loopR c_8 9 1 cpref_9_9 c_8 = cr_9_9 :=
  cnt_loopR_step cSeg9_8 crstep_9_9

set_option maxRecDepth 16384 in
theorem cSeg9_10 : addCountBin18.loopR c_8 9 1 cpref_9_10 c_8 = cr_9_10 :=
  cnt_loopR_step cSeg9_9 crstep_9_10

set_option maxRecDepth 16384 in
theorem cSeg9_11 : addCountBin18.loopR c_8 9 1 cpref_9_11 c_8 = cr_9_11 :=
  cnt_loopR_step cSeg9_10 crstep_9_11

set_option maxRecDepth 16384 in
theorem cSeg9_12 : addCountBin18.loopR c_8 9 1 cpref_9_12 c_8 = cr_9_12 :=
  cnt_loopR_step cSeg9_11 crstep_9_12

set_option maxRecDepth 16384 in
theorem cSeg9_13 : addCountBin18.loopR c_8 9 1 cpref_9_13 c_8 = cr_9_13 :=
  cnt_loopR_step cSeg9_12 crstep_9_13

set_option maxRecDepth 16384 in
theorem cSeg9_14 : addCountBin18.loopR c_8 9 1 cpref_9_14 c_8 = cr_9_14 :=
  cnt_loopR_step cSeg9_13 crstep_9_14

set_option maxRecDepth 16384 in
theorem cSeg9_15 : addCountBin18.loopR c_8 9 1 cpref_9_15 c_8 = cr_9_15 :=
  cnt_loopR_step cSeg9_14 crstep_9_15

set_option maxRecDepth 16384 in
theorem cSeg9_16 : addCountBin18.loopR c_8 9 1 cpref_9_16 c_8 = cr_9_16 :=
  cnt_loopR_step cSeg9_15 crstep_9_16

set_option maxRecDepth 16384 in
theorem cSeg9_17 : addCountBin18.loopR c_8 9 1 cpref_9_17 c_8 = cr_9_17 :=
  cnt_loopR_step cSeg9_16 crstep_9_17

set_option maxRecDepth 16384 in
theorem cSeg9_18 : addCountBin18.loopR c_8 9 1 cpref_9_18 c_8 = cr_9_18 :=
  cnt_loopR_step cSeg9_17 crstep_9_18

set_option maxRecDepth 16384 in
theorem cSeg9_19 : addCountBin18.loopR c_8 9 1 cpref_9_19 c_8 = cr_9_19 :=
  cnt_loopR_step cSeg9_18 crstep_9_19

set_option maxRecDepth 16384 in
theorem cSeg9_20 : addCountBin18.loopR c_8 9 1 cpref_9_20 c_8 = cr_9_20 :=
  cnt_loopR_step cSeg9_19 crstep_9_20

set_option maxRecDepth 16384 in
theorem cSeg9_21 : addCountBin18.loopR c_8 9 1 cpref_9_21 c_8 = cr_9_21 :=
  cnt_loopR_step cSeg9_20 crstep_9_21

set_option maxRecDepth 16384 in
theorem cSeg9_22 : addCountBin18.loopR c_8 9 1 cpref_9_22 c_8 = cr_9_22 :=
  cnt_loopR_step cSeg9_21 crstep_9_22

set_option maxRecDepth 16384 in
theorem cSeg9_23 : addCountBin18.loopR c_8 9 1 cpref_9_23 c_8 = cr_9_23 :=
  cnt_loopR_step cSeg9_22 crstep_9_23

set_option maxRecDepth 16384 in
theorem cSeg9_24 : addCountBin18.loopR c_8 9 1 cpref_9_24 c_8 = cr_9_24 :=
  cnt_loopR_step cSeg9_23 crstep_9_24

set_option maxRecDepth 16384 in
theorem cSeg9_25 : addCountBin18.loopR c_8 9 1 cpref_9_25 c_8 = cr_9_25 :=
  cnt_loopR_step cSeg9_24 crstep_9_25

set_option maxRecDepth 16384 in
theorem cSeg9_26 : addCountBin18.loopR c_8 9 1 cpref_9_26 c_8 = cr_9_26 :=
  cnt_loopR_step cSeg9_25 crstep_9_26

set_option maxRecDepth 16384 in
theorem cSeg9_27 : addCountBin18.loopR c_8 9 1 cpref_9_27 c_8 = cr_9_27 :=
  cnt_loopR_step cSeg9_26 crstep_9_27

set_option maxRecDepth 16384 in
theorem cSeg9_28 : addCountBin18.loopR c_8 9 1 cpref_9_28 c_8 = cr_9_28 :=
  cnt_loopR_step cSeg9_27 crstep_9_28

set_option maxRecDepth 16384 in
theorem cSeg9_29 : addCountBin18.loopR c_8 9 1 cpref_9_29 c_8 = cr_9_29 :=
  cnt_loopR_step cSeg9_28 crstep_9_29

set_option maxRecDepth 16384 in
theorem cSeg9_30 : addCountBin18.loopR c_8 9 1 cpref_9_30 c_8 = cr_9_30 :=
  cnt_loopR_step cSeg9_29 crstep_9_30

set_option maxRecDepth 16384 in
theorem cSeg9_31 : addCountBin18.loopR c_8 9 1 cpref_9_31 c_8 = cr_9_31 :=
  cnt_loopR_step cSeg9_30 crstep_9_31

set_option maxRecDepth 16384 in
theorem cSeg9_32 : addCountBin18.loopR c_8 9 1 cpref_9_32 c_8 = cr_9_32 :=
  cnt_loopR_step cSeg9_31 crstep_9_32

set_option maxRecDepth 16384 in
theorem cSeg9_33 : addCountBin18.loopR c_8 9 1 cpref_9_33 c_8 = c_9 :=
  cnt_loopR_step cSeg9_32 crstep_9_33

set_option maxRecDepth 16384 in
theorem c9 : runCountDp18 (bins18For 1) 9 1962 = c_9 :=
  runCountDp18_oneBin_of_loopR c8 cnonempty_9 crmax_9 ccoeffs_9 cSeg9_33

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
theorem cSeg10_5 : addCountBin18.loopR c_9 10 1 cpref_10_5 c_9 = cr_10_5 :=
  cnt_loopR_step cSeg10_4 crstep_10_5

set_option maxRecDepth 16384 in
theorem cSeg10_6 : addCountBin18.loopR c_9 10 1 cpref_10_6 c_9 = cr_10_6 :=
  cnt_loopR_step cSeg10_5 crstep_10_6

set_option maxRecDepth 16384 in
theorem cSeg10_7 : addCountBin18.loopR c_9 10 1 cpref_10_7 c_9 = cr_10_7 :=
  cnt_loopR_step cSeg10_6 crstep_10_7

set_option maxRecDepth 16384 in
theorem cSeg10_8 : addCountBin18.loopR c_9 10 1 cpref_10_8 c_9 = cr_10_8 :=
  cnt_loopR_step cSeg10_7 crstep_10_8

set_option maxRecDepth 16384 in
theorem cSeg10_9 : addCountBin18.loopR c_9 10 1 cpref_10_9 c_9 = cr_10_9 :=
  cnt_loopR_step cSeg10_8 crstep_10_9

set_option maxRecDepth 16384 in
theorem cSeg10_10 : addCountBin18.loopR c_9 10 1 cpref_10_10 c_9 = cr_10_10 :=
  cnt_loopR_step cSeg10_9 crstep_10_10

set_option maxRecDepth 16384 in
theorem cSeg10_11 : addCountBin18.loopR c_9 10 1 cpref_10_11 c_9 = cr_10_11 :=
  cnt_loopR_step cSeg10_10 crstep_10_11

set_option maxRecDepth 16384 in
theorem cSeg10_12 : addCountBin18.loopR c_9 10 1 cpref_10_12 c_9 = cr_10_12 :=
  cnt_loopR_step cSeg10_11 crstep_10_12

set_option maxRecDepth 16384 in
theorem cSeg10_13 : addCountBin18.loopR c_9 10 1 cpref_10_13 c_9 = cr_10_13 :=
  cnt_loopR_step cSeg10_12 crstep_10_13

set_option maxRecDepth 16384 in
theorem cSeg10_14 : addCountBin18.loopR c_9 10 1 cpref_10_14 c_9 = cr_10_14 :=
  cnt_loopR_step cSeg10_13 crstep_10_14

set_option maxRecDepth 16384 in
theorem cSeg10_15 : addCountBin18.loopR c_9 10 1 cpref_10_15 c_9 = cr_10_15 :=
  cnt_loopR_step cSeg10_14 crstep_10_15

set_option maxRecDepth 16384 in
theorem cSeg10_16 : addCountBin18.loopR c_9 10 1 cpref_10_16 c_9 = cr_10_16 :=
  cnt_loopR_step cSeg10_15 crstep_10_16

set_option maxRecDepth 16384 in
theorem cSeg10_17 : addCountBin18.loopR c_9 10 1 cpref_10_17 c_9 = cr_10_17 :=
  cnt_loopR_step cSeg10_16 crstep_10_17

set_option maxRecDepth 16384 in
theorem cSeg10_18 : addCountBin18.loopR c_9 10 1 cpref_10_18 c_9 = cr_10_18 :=
  cnt_loopR_step cSeg10_17 crstep_10_18

set_option maxRecDepth 16384 in
theorem cSeg10_19 : addCountBin18.loopR c_9 10 1 cpref_10_19 c_9 = cr_10_19 :=
  cnt_loopR_step cSeg10_18 crstep_10_19

set_option maxRecDepth 16384 in
theorem cSeg10_20 : addCountBin18.loopR c_9 10 1 cpref_10_20 c_9 = cr_10_20 :=
  cnt_loopR_step cSeg10_19 crstep_10_20

set_option maxRecDepth 16384 in
theorem cSeg10_21 : addCountBin18.loopR c_9 10 1 cpref_10_21 c_9 = cr_10_21 :=
  cnt_loopR_step cSeg10_20 crstep_10_21

set_option maxRecDepth 16384 in
theorem cSeg10_22 : addCountBin18.loopR c_9 10 1 cpref_10_22 c_9 = cr_10_22 :=
  cnt_loopR_step cSeg10_21 crstep_10_22

set_option maxRecDepth 16384 in
theorem cSeg10_23 : addCountBin18.loopR c_9 10 1 cpref_10_23 c_9 = cr_10_23 :=
  cnt_loopR_step cSeg10_22 crstep_10_23

set_option maxRecDepth 16384 in
theorem cSeg10_24 : addCountBin18.loopR c_9 10 1 cpref_10_24 c_9 = cr_10_24 :=
  cnt_loopR_step cSeg10_23 crstep_10_24

set_option maxRecDepth 16384 in
theorem cSeg10_25 : addCountBin18.loopR c_9 10 1 cpref_10_25 c_9 = cr_10_25 :=
  cnt_loopR_step cSeg10_24 crstep_10_25

set_option maxRecDepth 16384 in
theorem cSeg10_26 : addCountBin18.loopR c_9 10 1 cpref_10_26 c_9 = cr_10_26 :=
  cnt_loopR_step cSeg10_25 crstep_10_26

set_option maxRecDepth 16384 in
theorem cSeg10_27 : addCountBin18.loopR c_9 10 1 cpref_10_27 c_9 = cr_10_27 :=
  cnt_loopR_step cSeg10_26 crstep_10_27

set_option maxRecDepth 16384 in
theorem cSeg10_28 : addCountBin18.loopR c_9 10 1 cpref_10_28 c_9 = cr_10_28 :=
  cnt_loopR_step cSeg10_27 crstep_10_28

set_option maxRecDepth 16384 in
theorem cSeg10_29 : addCountBin18.loopR c_9 10 1 cpref_10_29 c_9 = c_10 :=
  cnt_loopR_step cSeg10_28 crstep_10_29

set_option maxRecDepth 16384 in
theorem c10 : runCountDp18 (bins18For 1) 10 1962 = c_10 :=
  runCountDp18_oneBin_of_loopR c9 cnonempty_10 crmax_10 ccoeffs_10 cSeg10_29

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
theorem cSeg11_5 : addCountBin18.loopR c_10 11 1 cpref_11_5 c_10 = cr_11_5 :=
  cnt_loopR_step cSeg11_4 crstep_11_5

set_option maxRecDepth 16384 in
theorem cSeg11_6 : addCountBin18.loopR c_10 11 1 cpref_11_6 c_10 = cr_11_6 :=
  cnt_loopR_step cSeg11_5 crstep_11_6

set_option maxRecDepth 16384 in
theorem cSeg11_7 : addCountBin18.loopR c_10 11 1 cpref_11_7 c_10 = cr_11_7 :=
  cnt_loopR_step cSeg11_6 crstep_11_7

set_option maxRecDepth 16384 in
theorem cSeg11_8 : addCountBin18.loopR c_10 11 1 cpref_11_8 c_10 = cr_11_8 :=
  cnt_loopR_step cSeg11_7 crstep_11_8

set_option maxRecDepth 16384 in
theorem cSeg11_9 : addCountBin18.loopR c_10 11 1 cpref_11_9 c_10 = cr_11_9 :=
  cnt_loopR_step cSeg11_8 crstep_11_9

set_option maxRecDepth 16384 in
theorem cSeg11_10 : addCountBin18.loopR c_10 11 1 cpref_11_10 c_10 = cr_11_10 :=
  cnt_loopR_step cSeg11_9 crstep_11_10

set_option maxRecDepth 16384 in
theorem cSeg11_11 : addCountBin18.loopR c_10 11 1 cpref_11_11 c_10 = cr_11_11 :=
  cnt_loopR_step cSeg11_10 crstep_11_11

set_option maxRecDepth 16384 in
theorem cSeg11_12 : addCountBin18.loopR c_10 11 1 cpref_11_12 c_10 = cr_11_12 :=
  cnt_loopR_step cSeg11_11 crstep_11_12

set_option maxRecDepth 16384 in
theorem cSeg11_13 : addCountBin18.loopR c_10 11 1 cpref_11_13 c_10 = cr_11_13 :=
  cnt_loopR_step cSeg11_12 crstep_11_13

set_option maxRecDepth 16384 in
theorem cSeg11_14 : addCountBin18.loopR c_10 11 1 cpref_11_14 c_10 = cr_11_14 :=
  cnt_loopR_step cSeg11_13 crstep_11_14

set_option maxRecDepth 16384 in
theorem cSeg11_15 : addCountBin18.loopR c_10 11 1 cpref_11_15 c_10 = cr_11_15 :=
  cnt_loopR_step cSeg11_14 crstep_11_15

set_option maxRecDepth 16384 in
theorem cSeg11_16 : addCountBin18.loopR c_10 11 1 cpref_11_16 c_10 = cr_11_16 :=
  cnt_loopR_step cSeg11_15 crstep_11_16

set_option maxRecDepth 16384 in
theorem cSeg11_17 : addCountBin18.loopR c_10 11 1 cpref_11_17 c_10 = cr_11_17 :=
  cnt_loopR_step cSeg11_16 crstep_11_17

set_option maxRecDepth 16384 in
theorem cSeg11_18 : addCountBin18.loopR c_10 11 1 cpref_11_18 c_10 = cr_11_18 :=
  cnt_loopR_step cSeg11_17 crstep_11_18

set_option maxRecDepth 16384 in
theorem cSeg11_19 : addCountBin18.loopR c_10 11 1 cpref_11_19 c_10 = cr_11_19 :=
  cnt_loopR_step cSeg11_18 crstep_11_19

set_option maxRecDepth 16384 in
theorem cSeg11_20 : addCountBin18.loopR c_10 11 1 cpref_11_20 c_10 = cr_11_20 :=
  cnt_loopR_step cSeg11_19 crstep_11_20

set_option maxRecDepth 16384 in
theorem cSeg11_21 : addCountBin18.loopR c_10 11 1 cpref_11_21 c_10 = cr_11_21 :=
  cnt_loopR_step cSeg11_20 crstep_11_21

set_option maxRecDepth 16384 in
theorem cSeg11_22 : addCountBin18.loopR c_10 11 1 cpref_11_22 c_10 = cr_11_22 :=
  cnt_loopR_step cSeg11_21 crstep_11_22

set_option maxRecDepth 16384 in
theorem cSeg11_23 : addCountBin18.loopR c_10 11 1 cpref_11_23 c_10 = cr_11_23 :=
  cnt_loopR_step cSeg11_22 crstep_11_23

set_option maxRecDepth 16384 in
theorem cSeg11_24 : addCountBin18.loopR c_10 11 1 cpref_11_24 c_10 = cr_11_24 :=
  cnt_loopR_step cSeg11_23 crstep_11_24

set_option maxRecDepth 16384 in
theorem cSeg11_25 : addCountBin18.loopR c_10 11 1 cpref_11_25 c_10 = cr_11_25 :=
  cnt_loopR_step cSeg11_24 crstep_11_25

set_option maxRecDepth 16384 in
theorem cSeg11_26 : addCountBin18.loopR c_10 11 1 cpref_11_26 c_10 = cr_11_26 :=
  cnt_loopR_step cSeg11_25 crstep_11_26

set_option maxRecDepth 16384 in
theorem cSeg11_27 : addCountBin18.loopR c_10 11 1 cpref_11_27 c_10 = c_11 :=
  cnt_loopR_step cSeg11_26 crstep_11_27

set_option maxRecDepth 16384 in
theorem c11 : runCountDp18 (bins18For 1) 11 1962 = c_11 :=
  runCountDp18_oneBin_of_loopR c10 cnonempty_11 crmax_11 ccoeffs_11 cSeg11_27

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
theorem cSeg12_4 : addCountBin18.loopR c_11 12 1 cpref_12_4 c_11 = cr_12_4 :=
  cnt_loopR_step cSeg12_3 crstep_12_4

set_option maxRecDepth 16384 in
theorem cSeg12_5 : addCountBin18.loopR c_11 12 1 cpref_12_5 c_11 = cr_12_5 :=
  cnt_loopR_step cSeg12_4 crstep_12_5

set_option maxRecDepth 16384 in
theorem cSeg12_6 : addCountBin18.loopR c_11 12 1 cpref_12_6 c_11 = cr_12_6 :=
  cnt_loopR_step cSeg12_5 crstep_12_6

set_option maxRecDepth 16384 in
theorem cSeg12_7 : addCountBin18.loopR c_11 12 1 cpref_12_7 c_11 = cr_12_7 :=
  cnt_loopR_step cSeg12_6 crstep_12_7

set_option maxRecDepth 16384 in
theorem cSeg12_8 : addCountBin18.loopR c_11 12 1 cpref_12_8 c_11 = cr_12_8 :=
  cnt_loopR_step cSeg12_7 crstep_12_8

set_option maxRecDepth 16384 in
theorem cSeg12_9 : addCountBin18.loopR c_11 12 1 cpref_12_9 c_11 = cr_12_9 :=
  cnt_loopR_step cSeg12_8 crstep_12_9

set_option maxRecDepth 16384 in
theorem cSeg12_10 : addCountBin18.loopR c_11 12 1 cpref_12_10 c_11 = cr_12_10 :=
  cnt_loopR_step cSeg12_9 crstep_12_10

set_option maxRecDepth 16384 in
theorem cSeg12_11 : addCountBin18.loopR c_11 12 1 cpref_12_11 c_11 = cr_12_11 :=
  cnt_loopR_step cSeg12_10 crstep_12_11

set_option maxRecDepth 16384 in
theorem cSeg12_12 : addCountBin18.loopR c_11 12 1 cpref_12_12 c_11 = cr_12_12 :=
  cnt_loopR_step cSeg12_11 crstep_12_12

set_option maxRecDepth 16384 in
theorem cSeg12_13 : addCountBin18.loopR c_11 12 1 cpref_12_13 c_11 = cr_12_13 :=
  cnt_loopR_step cSeg12_12 crstep_12_13

set_option maxRecDepth 16384 in
theorem cSeg12_14 : addCountBin18.loopR c_11 12 1 cpref_12_14 c_11 = cr_12_14 :=
  cnt_loopR_step cSeg12_13 crstep_12_14

set_option maxRecDepth 16384 in
theorem cSeg12_15 : addCountBin18.loopR c_11 12 1 cpref_12_15 c_11 = cr_12_15 :=
  cnt_loopR_step cSeg12_14 crstep_12_15

set_option maxRecDepth 16384 in
theorem cSeg12_16 : addCountBin18.loopR c_11 12 1 cpref_12_16 c_11 = cr_12_16 :=
  cnt_loopR_step cSeg12_15 crstep_12_16

set_option maxRecDepth 16384 in
theorem cSeg12_17 : addCountBin18.loopR c_11 12 1 cpref_12_17 c_11 = cr_12_17 :=
  cnt_loopR_step cSeg12_16 crstep_12_17

set_option maxRecDepth 16384 in
theorem cSeg12_18 : addCountBin18.loopR c_11 12 1 cpref_12_18 c_11 = cr_12_18 :=
  cnt_loopR_step cSeg12_17 crstep_12_18

set_option maxRecDepth 16384 in
theorem cSeg12_19 : addCountBin18.loopR c_11 12 1 cpref_12_19 c_11 = cr_12_19 :=
  cnt_loopR_step cSeg12_18 crstep_12_19

set_option maxRecDepth 16384 in
theorem cSeg12_20 : addCountBin18.loopR c_11 12 1 cpref_12_20 c_11 = cr_12_20 :=
  cnt_loopR_step cSeg12_19 crstep_12_20

set_option maxRecDepth 16384 in
theorem cSeg12_21 : addCountBin18.loopR c_11 12 1 cpref_12_21 c_11 = cr_12_21 :=
  cnt_loopR_step cSeg12_20 crstep_12_21

set_option maxRecDepth 16384 in
theorem cSeg12_22 : addCountBin18.loopR c_11 12 1 cpref_12_22 c_11 = cr_12_22 :=
  cnt_loopR_step cSeg12_21 crstep_12_22

set_option maxRecDepth 16384 in
theorem cSeg12_23 : addCountBin18.loopR c_11 12 1 cpref_12_23 c_11 = cr_12_23 :=
  cnt_loopR_step cSeg12_22 crstep_12_23

set_option maxRecDepth 16384 in
theorem cSeg12_24 : addCountBin18.loopR c_11 12 1 cpref_12_24 c_11 = c_12 :=
  cnt_loopR_step cSeg12_23 crstep_12_24

set_option maxRecDepth 16384 in
theorem c12 : runCountDp18 (bins18For 1) 12 1962 = c_12 :=
  runCountDp18_oneBin_of_loopR c11 cnonempty_12 crmax_12 ccoeffs_12 cSeg12_24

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
theorem cSeg13_4 : addCountBin18.loopR c_12 13 1 cpref_13_4 c_12 = cr_13_4 :=
  cnt_loopR_step cSeg13_3 crstep_13_4

set_option maxRecDepth 16384 in
theorem cSeg13_5 : addCountBin18.loopR c_12 13 1 cpref_13_5 c_12 = cr_13_5 :=
  cnt_loopR_step cSeg13_4 crstep_13_5

set_option maxRecDepth 16384 in
theorem cSeg13_6 : addCountBin18.loopR c_12 13 1 cpref_13_6 c_12 = cr_13_6 :=
  cnt_loopR_step cSeg13_5 crstep_13_6

set_option maxRecDepth 16384 in
theorem cSeg13_7 : addCountBin18.loopR c_12 13 1 cpref_13_7 c_12 = cr_13_7 :=
  cnt_loopR_step cSeg13_6 crstep_13_7

set_option maxRecDepth 16384 in
theorem cSeg13_8 : addCountBin18.loopR c_12 13 1 cpref_13_8 c_12 = cr_13_8 :=
  cnt_loopR_step cSeg13_7 crstep_13_8

set_option maxRecDepth 16384 in
theorem cSeg13_9 : addCountBin18.loopR c_12 13 1 cpref_13_9 c_12 = cr_13_9 :=
  cnt_loopR_step cSeg13_8 crstep_13_9

set_option maxRecDepth 16384 in
theorem cSeg13_10 : addCountBin18.loopR c_12 13 1 cpref_13_10 c_12 = cr_13_10 :=
  cnt_loopR_step cSeg13_9 crstep_13_10

set_option maxRecDepth 16384 in
theorem cSeg13_11 : addCountBin18.loopR c_12 13 1 cpref_13_11 c_12 = cr_13_11 :=
  cnt_loopR_step cSeg13_10 crstep_13_11

set_option maxRecDepth 16384 in
theorem cSeg13_12 : addCountBin18.loopR c_12 13 1 cpref_13_12 c_12 = cr_13_12 :=
  cnt_loopR_step cSeg13_11 crstep_13_12

set_option maxRecDepth 16384 in
theorem cSeg13_13 : addCountBin18.loopR c_12 13 1 cpref_13_13 c_12 = cr_13_13 :=
  cnt_loopR_step cSeg13_12 crstep_13_13

set_option maxRecDepth 16384 in
theorem cSeg13_14 : addCountBin18.loopR c_12 13 1 cpref_13_14 c_12 = cr_13_14 :=
  cnt_loopR_step cSeg13_13 crstep_13_14

set_option maxRecDepth 16384 in
theorem cSeg13_15 : addCountBin18.loopR c_12 13 1 cpref_13_15 c_12 = cr_13_15 :=
  cnt_loopR_step cSeg13_14 crstep_13_15

set_option maxRecDepth 16384 in
theorem cSeg13_16 : addCountBin18.loopR c_12 13 1 cpref_13_16 c_12 = cr_13_16 :=
  cnt_loopR_step cSeg13_15 crstep_13_16

set_option maxRecDepth 16384 in
theorem cSeg13_17 : addCountBin18.loopR c_12 13 1 cpref_13_17 c_12 = cr_13_17 :=
  cnt_loopR_step cSeg13_16 crstep_13_17

set_option maxRecDepth 16384 in
theorem cSeg13_18 : addCountBin18.loopR c_12 13 1 cpref_13_18 c_12 = cr_13_18 :=
  cnt_loopR_step cSeg13_17 crstep_13_18

set_option maxRecDepth 16384 in
theorem cSeg13_19 : addCountBin18.loopR c_12 13 1 cpref_13_19 c_12 = cr_13_19 :=
  cnt_loopR_step cSeg13_18 crstep_13_19

set_option maxRecDepth 16384 in
theorem cSeg13_20 : addCountBin18.loopR c_12 13 1 cpref_13_20 c_12 = cr_13_20 :=
  cnt_loopR_step cSeg13_19 crstep_13_20

set_option maxRecDepth 16384 in
theorem cSeg13_21 : addCountBin18.loopR c_12 13 1 cpref_13_21 c_12 = cr_13_21 :=
  cnt_loopR_step cSeg13_20 crstep_13_21

set_option maxRecDepth 16384 in
theorem cSeg13_22 : addCountBin18.loopR c_12 13 1 cpref_13_22 c_12 = c_13 :=
  cnt_loopR_step cSeg13_21 crstep_13_22

set_option maxRecDepth 16384 in
theorem c13 : runCountDp18 (bins18For 1) 13 1962 = c_13 :=
  runCountDp18_oneBin_of_loopR c12 cnonempty_13 crmax_13 ccoeffs_13 cSeg13_22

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
theorem cSeg14_4 : addCountBin18.loopR c_13 14 1 cpref_14_4 c_13 = cr_14_4 :=
  cnt_loopR_step cSeg14_3 crstep_14_4

set_option maxRecDepth 16384 in
theorem cSeg14_5 : addCountBin18.loopR c_13 14 1 cpref_14_5 c_13 = cr_14_5 :=
  cnt_loopR_step cSeg14_4 crstep_14_5

set_option maxRecDepth 16384 in
theorem cSeg14_6 : addCountBin18.loopR c_13 14 1 cpref_14_6 c_13 = cr_14_6 :=
  cnt_loopR_step cSeg14_5 crstep_14_6

set_option maxRecDepth 16384 in
theorem cSeg14_7 : addCountBin18.loopR c_13 14 1 cpref_14_7 c_13 = cr_14_7 :=
  cnt_loopR_step cSeg14_6 crstep_14_7

set_option maxRecDepth 16384 in
theorem cSeg14_8 : addCountBin18.loopR c_13 14 1 cpref_14_8 c_13 = cr_14_8 :=
  cnt_loopR_step cSeg14_7 crstep_14_8

set_option maxRecDepth 16384 in
theorem cSeg14_9 : addCountBin18.loopR c_13 14 1 cpref_14_9 c_13 = cr_14_9 :=
  cnt_loopR_step cSeg14_8 crstep_14_9

set_option maxRecDepth 16384 in
theorem cSeg14_10 : addCountBin18.loopR c_13 14 1 cpref_14_10 c_13 = cr_14_10 :=
  cnt_loopR_step cSeg14_9 crstep_14_10

set_option maxRecDepth 16384 in
theorem cSeg14_11 : addCountBin18.loopR c_13 14 1 cpref_14_11 c_13 = cr_14_11 :=
  cnt_loopR_step cSeg14_10 crstep_14_11

set_option maxRecDepth 16384 in
theorem cSeg14_12 : addCountBin18.loopR c_13 14 1 cpref_14_12 c_13 = cr_14_12 :=
  cnt_loopR_step cSeg14_11 crstep_14_12

set_option maxRecDepth 16384 in
theorem cSeg14_13 : addCountBin18.loopR c_13 14 1 cpref_14_13 c_13 = cr_14_13 :=
  cnt_loopR_step cSeg14_12 crstep_14_13

set_option maxRecDepth 16384 in
theorem cSeg14_14 : addCountBin18.loopR c_13 14 1 cpref_14_14 c_13 = cr_14_14 :=
  cnt_loopR_step cSeg14_13 crstep_14_14

set_option maxRecDepth 16384 in
theorem cSeg14_15 : addCountBin18.loopR c_13 14 1 cpref_14_15 c_13 = cr_14_15 :=
  cnt_loopR_step cSeg14_14 crstep_14_15

set_option maxRecDepth 16384 in
theorem cSeg14_16 : addCountBin18.loopR c_13 14 1 cpref_14_16 c_13 = cr_14_16 :=
  cnt_loopR_step cSeg14_15 crstep_14_16

set_option maxRecDepth 16384 in
theorem cSeg14_17 : addCountBin18.loopR c_13 14 1 cpref_14_17 c_13 = cr_14_17 :=
  cnt_loopR_step cSeg14_16 crstep_14_17

set_option maxRecDepth 16384 in
theorem cSeg14_18 : addCountBin18.loopR c_13 14 1 cpref_14_18 c_13 = cr_14_18 :=
  cnt_loopR_step cSeg14_17 crstep_14_18

set_option maxRecDepth 16384 in
theorem cSeg14_19 : addCountBin18.loopR c_13 14 1 cpref_14_19 c_13 = cr_14_19 :=
  cnt_loopR_step cSeg14_18 crstep_14_19

set_option maxRecDepth 16384 in
theorem cSeg14_20 : addCountBin18.loopR c_13 14 1 cpref_14_20 c_13 = cr_14_20 :=
  cnt_loopR_step cSeg14_19 crstep_14_20

set_option maxRecDepth 16384 in
theorem cSeg14_21 : addCountBin18.loopR c_13 14 1 cpref_14_21 c_13 = c_14 :=
  cnt_loopR_step cSeg14_20 crstep_14_21

set_option maxRecDepth 16384 in
theorem c14 : runCountDp18 (bins18For 1) 14 1962 = c_14 :=
  runCountDp18_oneBin_of_loopR c13 cnonempty_14 crmax_14 ccoeffs_14 cSeg14_21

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
theorem cSeg15_3 : addCountBin18.loopR c_14 15 1 cpref_15_3 c_14 = cr_15_3 :=
  cnt_loopR_step cSeg15_2 crstep_15_3

set_option maxRecDepth 16384 in
theorem cSeg15_4 : addCountBin18.loopR c_14 15 1 cpref_15_4 c_14 = cr_15_4 :=
  cnt_loopR_step cSeg15_3 crstep_15_4

set_option maxRecDepth 16384 in
theorem cSeg15_5 : addCountBin18.loopR c_14 15 1 cpref_15_5 c_14 = cr_15_5 :=
  cnt_loopR_step cSeg15_4 crstep_15_5

set_option maxRecDepth 16384 in
theorem cSeg15_6 : addCountBin18.loopR c_14 15 1 cpref_15_6 c_14 = cr_15_6 :=
  cnt_loopR_step cSeg15_5 crstep_15_6

set_option maxRecDepth 16384 in
theorem cSeg15_7 : addCountBin18.loopR c_14 15 1 cpref_15_7 c_14 = cr_15_7 :=
  cnt_loopR_step cSeg15_6 crstep_15_7

set_option maxRecDepth 16384 in
theorem cSeg15_8 : addCountBin18.loopR c_14 15 1 cpref_15_8 c_14 = cr_15_8 :=
  cnt_loopR_step cSeg15_7 crstep_15_8

set_option maxRecDepth 16384 in
theorem cSeg15_9 : addCountBin18.loopR c_14 15 1 cpref_15_9 c_14 = cr_15_9 :=
  cnt_loopR_step cSeg15_8 crstep_15_9

set_option maxRecDepth 16384 in
theorem cSeg15_10 : addCountBin18.loopR c_14 15 1 cpref_15_10 c_14 = cr_15_10 :=
  cnt_loopR_step cSeg15_9 crstep_15_10

set_option maxRecDepth 16384 in
theorem cSeg15_11 : addCountBin18.loopR c_14 15 1 cpref_15_11 c_14 = cr_15_11 :=
  cnt_loopR_step cSeg15_10 crstep_15_11

set_option maxRecDepth 16384 in
theorem cSeg15_12 : addCountBin18.loopR c_14 15 1 cpref_15_12 c_14 = cr_15_12 :=
  cnt_loopR_step cSeg15_11 crstep_15_12

set_option maxRecDepth 16384 in
theorem cSeg15_13 : addCountBin18.loopR c_14 15 1 cpref_15_13 c_14 = cr_15_13 :=
  cnt_loopR_step cSeg15_12 crstep_15_13

set_option maxRecDepth 16384 in
theorem cSeg15_14 : addCountBin18.loopR c_14 15 1 cpref_15_14 c_14 = cr_15_14 :=
  cnt_loopR_step cSeg15_13 crstep_15_14

set_option maxRecDepth 16384 in
theorem cSeg15_15 : addCountBin18.loopR c_14 15 1 cpref_15_15 c_14 = cr_15_15 :=
  cnt_loopR_step cSeg15_14 crstep_15_15

set_option maxRecDepth 16384 in
theorem cSeg15_16 : addCountBin18.loopR c_14 15 1 cpref_15_16 c_14 = cr_15_16 :=
  cnt_loopR_step cSeg15_15 crstep_15_16

set_option maxRecDepth 16384 in
theorem cSeg15_17 : addCountBin18.loopR c_14 15 1 cpref_15_17 c_14 = cr_15_17 :=
  cnt_loopR_step cSeg15_16 crstep_15_17

set_option maxRecDepth 16384 in
theorem cSeg15_18 : addCountBin18.loopR c_14 15 1 cpref_15_18 c_14 = cr_15_18 :=
  cnt_loopR_step cSeg15_17 crstep_15_18

set_option maxRecDepth 16384 in
theorem cSeg15_19 : addCountBin18.loopR c_14 15 1 cpref_15_19 c_14 = c_15 :=
  cnt_loopR_step cSeg15_18 crstep_15_19

set_option maxRecDepth 16384 in
theorem c15 : runCountDp18 (bins18For 1) 15 1962 = c_15 :=
  runCountDp18_oneBin_of_loopR c14 cnonempty_15 crmax_15 ccoeffs_15 cSeg15_19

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
theorem cSeg16_3 : addCountBin18.loopR c_15 16 1 cpref_16_3 c_15 = cr_16_3 :=
  cnt_loopR_step cSeg16_2 crstep_16_3

set_option maxRecDepth 16384 in
theorem cSeg16_4 : addCountBin18.loopR c_15 16 1 cpref_16_4 c_15 = cr_16_4 :=
  cnt_loopR_step cSeg16_3 crstep_16_4

set_option maxRecDepth 16384 in
theorem cSeg16_5 : addCountBin18.loopR c_15 16 1 cpref_16_5 c_15 = cr_16_5 :=
  cnt_loopR_step cSeg16_4 crstep_16_5

set_option maxRecDepth 16384 in
theorem cSeg16_6 : addCountBin18.loopR c_15 16 1 cpref_16_6 c_15 = cr_16_6 :=
  cnt_loopR_step cSeg16_5 crstep_16_6

set_option maxRecDepth 16384 in
theorem cSeg16_7 : addCountBin18.loopR c_15 16 1 cpref_16_7 c_15 = cr_16_7 :=
  cnt_loopR_step cSeg16_6 crstep_16_7

set_option maxRecDepth 16384 in
theorem cSeg16_8 : addCountBin18.loopR c_15 16 1 cpref_16_8 c_15 = cr_16_8 :=
  cnt_loopR_step cSeg16_7 crstep_16_8

set_option maxRecDepth 16384 in
theorem cSeg16_9 : addCountBin18.loopR c_15 16 1 cpref_16_9 c_15 = cr_16_9 :=
  cnt_loopR_step cSeg16_8 crstep_16_9

set_option maxRecDepth 16384 in
theorem cSeg16_10 : addCountBin18.loopR c_15 16 1 cpref_16_10 c_15 = cr_16_10 :=
  cnt_loopR_step cSeg16_9 crstep_16_10

set_option maxRecDepth 16384 in
theorem cSeg16_11 : addCountBin18.loopR c_15 16 1 cpref_16_11 c_15 = cr_16_11 :=
  cnt_loopR_step cSeg16_10 crstep_16_11

set_option maxRecDepth 16384 in
theorem cSeg16_12 : addCountBin18.loopR c_15 16 1 cpref_16_12 c_15 = cr_16_12 :=
  cnt_loopR_step cSeg16_11 crstep_16_12

set_option maxRecDepth 16384 in
theorem cSeg16_13 : addCountBin18.loopR c_15 16 1 cpref_16_13 c_15 = cr_16_13 :=
  cnt_loopR_step cSeg16_12 crstep_16_13

set_option maxRecDepth 16384 in
theorem cSeg16_14 : addCountBin18.loopR c_15 16 1 cpref_16_14 c_15 = cr_16_14 :=
  cnt_loopR_step cSeg16_13 crstep_16_14

set_option maxRecDepth 16384 in
theorem cSeg16_15 : addCountBin18.loopR c_15 16 1 cpref_16_15 c_15 = cr_16_15 :=
  cnt_loopR_step cSeg16_14 crstep_16_15

set_option maxRecDepth 16384 in
theorem cSeg16_16 : addCountBin18.loopR c_15 16 1 cpref_16_16 c_15 = cr_16_16 :=
  cnt_loopR_step cSeg16_15 crstep_16_16

set_option maxRecDepth 16384 in
theorem cSeg16_17 : addCountBin18.loopR c_15 16 1 cpref_16_17 c_15 = cr_16_17 :=
  cnt_loopR_step cSeg16_16 crstep_16_17

set_option maxRecDepth 16384 in
theorem cSeg16_18 : addCountBin18.loopR c_15 16 1 cpref_16_18 c_15 = c_16 :=
  cnt_loopR_step cSeg16_17 crstep_16_18

set_option maxRecDepth 16384 in
theorem c16 : runCountDp18 (bins18For 1) 16 1962 = c_16 :=
  runCountDp18_oneBin_of_loopR c15 cnonempty_16 crmax_16 ccoeffs_16 cSeg16_18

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
theorem cSeg17_3 : addCountBin18.loopR c_16 17 1 cpref_17_3 c_16 = cr_17_3 :=
  cnt_loopR_step cSeg17_2 crstep_17_3

set_option maxRecDepth 16384 in
theorem cSeg17_4 : addCountBin18.loopR c_16 17 1 cpref_17_4 c_16 = cr_17_4 :=
  cnt_loopR_step cSeg17_3 crstep_17_4

set_option maxRecDepth 16384 in
theorem cSeg17_5 : addCountBin18.loopR c_16 17 1 cpref_17_5 c_16 = cr_17_5 :=
  cnt_loopR_step cSeg17_4 crstep_17_5

set_option maxRecDepth 16384 in
theorem cSeg17_6 : addCountBin18.loopR c_16 17 1 cpref_17_6 c_16 = cr_17_6 :=
  cnt_loopR_step cSeg17_5 crstep_17_6

set_option maxRecDepth 16384 in
theorem cSeg17_7 : addCountBin18.loopR c_16 17 1 cpref_17_7 c_16 = cr_17_7 :=
  cnt_loopR_step cSeg17_6 crstep_17_7

set_option maxRecDepth 16384 in
theorem cSeg17_8 : addCountBin18.loopR c_16 17 1 cpref_17_8 c_16 = cr_17_8 :=
  cnt_loopR_step cSeg17_7 crstep_17_8

set_option maxRecDepth 16384 in
theorem cSeg17_9 : addCountBin18.loopR c_16 17 1 cpref_17_9 c_16 = cr_17_9 :=
  cnt_loopR_step cSeg17_8 crstep_17_9

set_option maxRecDepth 16384 in
theorem cSeg17_10 : addCountBin18.loopR c_16 17 1 cpref_17_10 c_16 = cr_17_10 :=
  cnt_loopR_step cSeg17_9 crstep_17_10

set_option maxRecDepth 16384 in
theorem cSeg17_11 : addCountBin18.loopR c_16 17 1 cpref_17_11 c_16 = cr_17_11 :=
  cnt_loopR_step cSeg17_10 crstep_17_11

set_option maxRecDepth 16384 in
theorem cSeg17_12 : addCountBin18.loopR c_16 17 1 cpref_17_12 c_16 = cr_17_12 :=
  cnt_loopR_step cSeg17_11 crstep_17_12

set_option maxRecDepth 16384 in
theorem cSeg17_13 : addCountBin18.loopR c_16 17 1 cpref_17_13 c_16 = cr_17_13 :=
  cnt_loopR_step cSeg17_12 crstep_17_13

set_option maxRecDepth 16384 in
theorem cSeg17_14 : addCountBin18.loopR c_16 17 1 cpref_17_14 c_16 = cr_17_14 :=
  cnt_loopR_step cSeg17_13 crstep_17_14

set_option maxRecDepth 16384 in
theorem cSeg17_15 : addCountBin18.loopR c_16 17 1 cpref_17_15 c_16 = cr_17_15 :=
  cnt_loopR_step cSeg17_14 crstep_17_15

set_option maxRecDepth 16384 in
theorem cSeg17_16 : addCountBin18.loopR c_16 17 1 cpref_17_16 c_16 = cr_17_16 :=
  cnt_loopR_step cSeg17_15 crstep_17_16

set_option maxRecDepth 16384 in
theorem cSeg17_17 : addCountBin18.loopR c_16 17 1 cpref_17_17 c_16 = c_17 :=
  cnt_loopR_step cSeg17_16 crstep_17_17

set_option maxRecDepth 16384 in
theorem c17 : runCountDp18 (bins18For 1) 17 1962 = c_17 :=
  runCountDp18_oneBin_of_loopR c16 cnonempty_17 crmax_17 ccoeffs_17 cSeg17_17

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
theorem cSeg18_3 : addCountBin18.loopR c_17 18 1 cpref_18_3 c_17 = cr_18_3 :=
  cnt_loopR_step cSeg18_2 crstep_18_3

set_option maxRecDepth 16384 in
theorem cSeg18_4 : addCountBin18.loopR c_17 18 1 cpref_18_4 c_17 = cr_18_4 :=
  cnt_loopR_step cSeg18_3 crstep_18_4

set_option maxRecDepth 16384 in
theorem cSeg18_5 : addCountBin18.loopR c_17 18 1 cpref_18_5 c_17 = cr_18_5 :=
  cnt_loopR_step cSeg18_4 crstep_18_5

set_option maxRecDepth 16384 in
theorem cSeg18_6 : addCountBin18.loopR c_17 18 1 cpref_18_6 c_17 = cr_18_6 :=
  cnt_loopR_step cSeg18_5 crstep_18_6

set_option maxRecDepth 16384 in
theorem cSeg18_7 : addCountBin18.loopR c_17 18 1 cpref_18_7 c_17 = cr_18_7 :=
  cnt_loopR_step cSeg18_6 crstep_18_7

set_option maxRecDepth 16384 in
theorem cSeg18_8 : addCountBin18.loopR c_17 18 1 cpref_18_8 c_17 = cr_18_8 :=
  cnt_loopR_step cSeg18_7 crstep_18_8

set_option maxRecDepth 16384 in
theorem cSeg18_9 : addCountBin18.loopR c_17 18 1 cpref_18_9 c_17 = cr_18_9 :=
  cnt_loopR_step cSeg18_8 crstep_18_9

set_option maxRecDepth 16384 in
theorem cSeg18_10 : addCountBin18.loopR c_17 18 1 cpref_18_10 c_17 = cr_18_10 :=
  cnt_loopR_step cSeg18_9 crstep_18_10

set_option maxRecDepth 16384 in
theorem cSeg18_11 : addCountBin18.loopR c_17 18 1 cpref_18_11 c_17 = cr_18_11 :=
  cnt_loopR_step cSeg18_10 crstep_18_11

set_option maxRecDepth 16384 in
theorem cSeg18_12 : addCountBin18.loopR c_17 18 1 cpref_18_12 c_17 = cr_18_12 :=
  cnt_loopR_step cSeg18_11 crstep_18_12

set_option maxRecDepth 16384 in
theorem cSeg18_13 : addCountBin18.loopR c_17 18 1 cpref_18_13 c_17 = cr_18_13 :=
  cnt_loopR_step cSeg18_12 crstep_18_13

set_option maxRecDepth 16384 in
theorem cSeg18_14 : addCountBin18.loopR c_17 18 1 cpref_18_14 c_17 = cr_18_14 :=
  cnt_loopR_step cSeg18_13 crstep_18_14

set_option maxRecDepth 16384 in
theorem cSeg18_15 : addCountBin18.loopR c_17 18 1 cpref_18_15 c_17 = cr_18_15 :=
  cnt_loopR_step cSeg18_14 crstep_18_15

set_option maxRecDepth 16384 in
theorem cSeg18_16 : addCountBin18.loopR c_17 18 1 cpref_18_16 c_17 = c_18 :=
  cnt_loopR_step cSeg18_15 crstep_18_16

set_option maxRecDepth 16384 in
theorem c18 : runCountDp18 (bins18For 1) 18 1962 = c_18 :=
  runCountDp18_oneBin_of_loopR c17 cnonempty_18 crmax_18 ccoeffs_18 cSeg18_16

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
theorem cSeg19_3 : addCountBin18.loopR c_18 19 1 cpref_19_3 c_18 = cr_19_3 :=
  cnt_loopR_step cSeg19_2 crstep_19_3

set_option maxRecDepth 16384 in
theorem cSeg19_4 : addCountBin18.loopR c_18 19 1 cpref_19_4 c_18 = cr_19_4 :=
  cnt_loopR_step cSeg19_3 crstep_19_4

set_option maxRecDepth 16384 in
theorem cSeg19_5 : addCountBin18.loopR c_18 19 1 cpref_19_5 c_18 = cr_19_5 :=
  cnt_loopR_step cSeg19_4 crstep_19_5

set_option maxRecDepth 16384 in
theorem cSeg19_6 : addCountBin18.loopR c_18 19 1 cpref_19_6 c_18 = cr_19_6 :=
  cnt_loopR_step cSeg19_5 crstep_19_6

set_option maxRecDepth 16384 in
theorem cSeg19_7 : addCountBin18.loopR c_18 19 1 cpref_19_7 c_18 = cr_19_7 :=
  cnt_loopR_step cSeg19_6 crstep_19_7

set_option maxRecDepth 16384 in
theorem cSeg19_8 : addCountBin18.loopR c_18 19 1 cpref_19_8 c_18 = cr_19_8 :=
  cnt_loopR_step cSeg19_7 crstep_19_8

set_option maxRecDepth 16384 in
theorem cSeg19_9 : addCountBin18.loopR c_18 19 1 cpref_19_9 c_18 = cr_19_9 :=
  cnt_loopR_step cSeg19_8 crstep_19_9

set_option maxRecDepth 16384 in
theorem cSeg19_10 : addCountBin18.loopR c_18 19 1 cpref_19_10 c_18 = cr_19_10 :=
  cnt_loopR_step cSeg19_9 crstep_19_10

set_option maxRecDepth 16384 in
theorem cSeg19_11 : addCountBin18.loopR c_18 19 1 cpref_19_11 c_18 = cr_19_11 :=
  cnt_loopR_step cSeg19_10 crstep_19_11

set_option maxRecDepth 16384 in
theorem cSeg19_12 : addCountBin18.loopR c_18 19 1 cpref_19_12 c_18 = cr_19_12 :=
  cnt_loopR_step cSeg19_11 crstep_19_12

set_option maxRecDepth 16384 in
theorem cSeg19_13 : addCountBin18.loopR c_18 19 1 cpref_19_13 c_18 = cr_19_13 :=
  cnt_loopR_step cSeg19_12 crstep_19_13

set_option maxRecDepth 16384 in
theorem cSeg19_14 : addCountBin18.loopR c_18 19 1 cpref_19_14 c_18 = cr_19_14 :=
  cnt_loopR_step cSeg19_13 crstep_19_14

set_option maxRecDepth 16384 in
theorem cSeg19_15 : addCountBin18.loopR c_18 19 1 cpref_19_15 c_18 = c_19 :=
  cnt_loopR_step cSeg19_14 crstep_19_15

set_option maxRecDepth 16384 in
theorem c19 : runCountDp18 (bins18For 1) 19 1962 = c_19 :=
  runCountDp18_oneBin_of_loopR c18 cnonempty_19 crmax_19 ccoeffs_19 cSeg19_15

set_option maxRecDepth 16384 in
theorem cSeg20_0 : addCountBin18.loopR c_19 20 1 cpref_20_0 c_19 = cr_20_0 :=
  crstep_20_0

set_option maxRecDepth 16384 in
theorem cSeg20_1 : addCountBin18.loopR c_19 20 1 cpref_20_1 c_19 = cr_20_1 :=
  cnt_loopR_step cSeg20_0 crstep_20_1

set_option maxRecDepth 16384 in
theorem cSeg20_2 : addCountBin18.loopR c_19 20 1 cpref_20_2 c_19 = cr_20_2 :=
  cnt_loopR_step cSeg20_1 crstep_20_2

set_option maxRecDepth 16384 in
theorem cSeg20_3 : addCountBin18.loopR c_19 20 1 cpref_20_3 c_19 = cr_20_3 :=
  cnt_loopR_step cSeg20_2 crstep_20_3

set_option maxRecDepth 16384 in
theorem cSeg20_4 : addCountBin18.loopR c_19 20 1 cpref_20_4 c_19 = cr_20_4 :=
  cnt_loopR_step cSeg20_3 crstep_20_4

set_option maxRecDepth 16384 in
theorem cSeg20_5 : addCountBin18.loopR c_19 20 1 cpref_20_5 c_19 = cr_20_5 :=
  cnt_loopR_step cSeg20_4 crstep_20_5

set_option maxRecDepth 16384 in
theorem cSeg20_6 : addCountBin18.loopR c_19 20 1 cpref_20_6 c_19 = cr_20_6 :=
  cnt_loopR_step cSeg20_5 crstep_20_6

set_option maxRecDepth 16384 in
theorem cSeg20_7 : addCountBin18.loopR c_19 20 1 cpref_20_7 c_19 = cr_20_7 :=
  cnt_loopR_step cSeg20_6 crstep_20_7

set_option maxRecDepth 16384 in
theorem cSeg20_8 : addCountBin18.loopR c_19 20 1 cpref_20_8 c_19 = cr_20_8 :=
  cnt_loopR_step cSeg20_7 crstep_20_8

set_option maxRecDepth 16384 in
theorem cSeg20_9 : addCountBin18.loopR c_19 20 1 cpref_20_9 c_19 = cr_20_9 :=
  cnt_loopR_step cSeg20_8 crstep_20_9

set_option maxRecDepth 16384 in
theorem cSeg20_10 : addCountBin18.loopR c_19 20 1 cpref_20_10 c_19 = cr_20_10 :=
  cnt_loopR_step cSeg20_9 crstep_20_10

set_option maxRecDepth 16384 in
theorem cSeg20_11 : addCountBin18.loopR c_19 20 1 cpref_20_11 c_19 = cr_20_11 :=
  cnt_loopR_step cSeg20_10 crstep_20_11

set_option maxRecDepth 16384 in
theorem cSeg20_12 : addCountBin18.loopR c_19 20 1 cpref_20_12 c_19 = cr_20_12 :=
  cnt_loopR_step cSeg20_11 crstep_20_12

set_option maxRecDepth 16384 in
theorem cSeg20_13 : addCountBin18.loopR c_19 20 1 cpref_20_13 c_19 = cr_20_13 :=
  cnt_loopR_step cSeg20_12 crstep_20_13

set_option maxRecDepth 16384 in
theorem cSeg20_14 : addCountBin18.loopR c_19 20 1 cpref_20_14 c_19 = c_20 :=
  cnt_loopR_step cSeg20_13 crstep_20_14

set_option maxRecDepth 16384 in
theorem c20 : runCountDp18 (bins18For 1) 20 1962 = c_20 :=
  runCountDp18_oneBin_of_loopR c19 cnonempty_20 crmax_20 ccoeffs_20 cSeg20_14

set_option maxRecDepth 16384 in
theorem cSeg21_0 : addCountBin18.loopR c_20 21 1 cpref_21_0 c_20 = cr_21_0 :=
  crstep_21_0

set_option maxRecDepth 16384 in
theorem cSeg21_1 : addCountBin18.loopR c_20 21 1 cpref_21_1 c_20 = cr_21_1 :=
  cnt_loopR_step cSeg21_0 crstep_21_1

set_option maxRecDepth 16384 in
theorem cSeg21_2 : addCountBin18.loopR c_20 21 1 cpref_21_2 c_20 = cr_21_2 :=
  cnt_loopR_step cSeg21_1 crstep_21_2

end K2Combined.High
end BuchstabSwitchingK2.FiniteSlabs
