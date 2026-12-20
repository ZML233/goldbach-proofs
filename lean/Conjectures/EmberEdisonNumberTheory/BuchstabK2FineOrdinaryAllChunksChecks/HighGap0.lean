import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps002.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps003.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps004.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps005.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps006.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps007.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps008.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps009.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps010.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps011.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps012.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps013.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps014.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps015.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps016.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps017.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps018.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps019.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps020.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps021.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps022.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps023.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps024.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps025.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps026.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps027.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps028.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps029.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps030.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps031.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps032.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps033.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps034.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps035.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps036.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps037.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps038.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps039.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps040.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps041.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps042.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps043.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps044.Archive

namespace BuchstabSwitchingK2.FiniteSlabs
namespace K2Combined.High
open TrajT1Hi

set_option maxRecDepth 16384 in
theorem g0 : runGapDp18 (bins18For 1) 0 1962 = g_0 :=
  rfl

set_option maxRecDepth 16384 in
theorem g1 : runGapDp18 (bins18For 1) 1 1962 = g_1 :=
  runGapDp18_step (by decide) g0 gstep_1

set_option maxRecDepth 16384 in
theorem gSeg2_0 : addGapBin18.loopR g_1 2 1 gpref_2_0 g_1 = gr_2_0 :=
  grstep_2_0

set_option maxRecDepth 16384 in
theorem gSeg2_1 : addGapBin18.loopR g_1 2 1 gpref_2_1 g_1 = gr_2_1 :=
  gap_loopR_step gSeg2_0 grstep_2_1

set_option maxRecDepth 16384 in
theorem g2 : runGapDp18 (bins18For 1) 2 1962 = g_2 :=
  runGapDp18_oneBin_of_loopR g1 gnonempty_2 gactive_2 gsurv_2 gcoeffs_2 gSeg2_1 gfin_2

set_option maxRecDepth 16384 in
theorem gSeg3_0 : addGapBin18.loopR g_2 3 1 gpref_3_0 g_2 = gr_3_0 :=
  grstep_3_0

set_option maxRecDepth 16384 in
theorem gSeg3_1 : addGapBin18.loopR g_2 3 1 gpref_3_1 g_2 = gr_3_1 :=
  gap_loopR_step gSeg3_0 grstep_3_1

set_option maxRecDepth 16384 in
theorem g3 : runGapDp18 (bins18For 1) 3 1962 = g_3 :=
  runGapDp18_oneBin_of_loopR g2 gnonempty_3 gactive_3 gsurv_3 gcoeffs_3 gSeg3_1 gfin_3

set_option maxRecDepth 16384 in
theorem gSeg4_0 : addGapBin18.loopR g_3 4 1 gpref_4_0 g_3 = gr_4_0 :=
  grstep_4_0

set_option maxRecDepth 16384 in
theorem gSeg4_1 : addGapBin18.loopR g_3 4 1 gpref_4_1 g_3 = gr_4_1 :=
  gap_loopR_step gSeg4_0 grstep_4_1

set_option maxRecDepth 16384 in
theorem gSeg4_2 : addGapBin18.loopR g_3 4 1 gpref_4_2 g_3 = gr_4_2 :=
  gap_loopR_step gSeg4_1 grstep_4_2

set_option maxRecDepth 16384 in
theorem gSeg4_3 : addGapBin18.loopR g_3 4 1 gpref_4_3 g_3 = gr_4_3 :=
  gap_loopR_step gSeg4_2 grstep_4_3

set_option maxRecDepth 16384 in
theorem g4 : runGapDp18 (bins18For 1) 4 1962 = g_4 :=
  runGapDp18_oneBin_of_loopR g3 gnonempty_4 gactive_4 gsurv_4 gcoeffs_4 gSeg4_3 gfin_4

set_option maxRecDepth 16384 in
theorem gSeg5_0 : addGapBin18.loopR g_4 5 1 gpref_5_0 g_4 = gr_5_0 :=
  grstep_5_0

set_option maxRecDepth 16384 in
theorem gSeg5_1 : addGapBin18.loopR g_4 5 1 gpref_5_1 g_4 = gr_5_1 :=
  gap_loopR_step gSeg5_0 grstep_5_1

set_option maxRecDepth 16384 in
theorem gSeg5_2 : addGapBin18.loopR g_4 5 1 gpref_5_2 g_4 = gr_5_2 :=
  gap_loopR_step gSeg5_1 grstep_5_2

set_option maxRecDepth 16384 in
theorem gSeg5_3 : addGapBin18.loopR g_4 5 1 gpref_5_3 g_4 = gr_5_3 :=
  gap_loopR_step gSeg5_2 grstep_5_3

set_option maxRecDepth 16384 in
theorem gSeg5_4 : addGapBin18.loopR g_4 5 1 gpref_5_4 g_4 = gr_5_4 :=
  gap_loopR_step gSeg5_3 grstep_5_4

set_option maxRecDepth 16384 in
theorem gSeg5_5 : addGapBin18.loopR g_4 5 1 gpref_5_5 g_4 = gr_5_5 :=
  gap_loopR_step gSeg5_4 grstep_5_5

set_option maxRecDepth 16384 in
theorem gSeg5_6 : addGapBin18.loopR g_4 5 1 gpref_5_6 g_4 = gr_5_6 :=
  gap_loopR_step gSeg5_5 grstep_5_6

set_option maxRecDepth 16384 in
theorem gSeg5_7 : addGapBin18.loopR g_4 5 1 gpref_5_7 g_4 = gr_5_7 :=
  gap_loopR_step gSeg5_6 grstep_5_7

set_option maxRecDepth 16384 in
theorem gSeg5_8 : addGapBin18.loopR g_4 5 1 gpref_5_8 g_4 = gr_5_8 :=
  gap_loopR_step gSeg5_7 grstep_5_8

set_option maxRecDepth 16384 in
theorem g5 : runGapDp18 (bins18For 1) 5 1962 = g_5 :=
  runGapDp18_oneBin_of_loopR g4 gnonempty_5 gactive_5 gsurv_5 gcoeffs_5 gSeg5_8 gfin_5

set_option maxRecDepth 16384 in
theorem gSeg6_0 : addGapBin18.loopR g_5 6 1 gpref_6_0 g_5 = gr_6_0 :=
  grstep_6_0

set_option maxRecDepth 16384 in
theorem gSeg6_1 : addGapBin18.loopR g_5 6 1 gpref_6_1 g_5 = gr_6_1 :=
  gap_loopR_step gSeg6_0 grstep_6_1

set_option maxRecDepth 16384 in
theorem gSeg6_2 : addGapBin18.loopR g_5 6 1 gpref_6_2 g_5 = gr_6_2 :=
  gap_loopR_step gSeg6_1 grstep_6_2

set_option maxRecDepth 16384 in
theorem gSeg6_3 : addGapBin18.loopR g_5 6 1 gpref_6_3 g_5 = gr_6_3 :=
  gap_loopR_step gSeg6_2 grstep_6_3

set_option maxRecDepth 16384 in
theorem gSeg6_4 : addGapBin18.loopR g_5 6 1 gpref_6_4 g_5 = gr_6_4 :=
  gap_loopR_step gSeg6_3 grstep_6_4

set_option maxRecDepth 16384 in
theorem gSeg6_5 : addGapBin18.loopR g_5 6 1 gpref_6_5 g_5 = gr_6_5 :=
  gap_loopR_step gSeg6_4 grstep_6_5

set_option maxRecDepth 16384 in
theorem gSeg6_6 : addGapBin18.loopR g_5 6 1 gpref_6_6 g_5 = gr_6_6 :=
  gap_loopR_step gSeg6_5 grstep_6_6

set_option maxRecDepth 16384 in
theorem gSeg6_7 : addGapBin18.loopR g_5 6 1 gpref_6_7 g_5 = gr_6_7 :=
  gap_loopR_step gSeg6_6 grstep_6_7

set_option maxRecDepth 16384 in
theorem gSeg6_8 : addGapBin18.loopR g_5 6 1 gpref_6_8 g_5 = gr_6_8 :=
  gap_loopR_step gSeg6_7 grstep_6_8

set_option maxRecDepth 16384 in
theorem gSeg6_9 : addGapBin18.loopR g_5 6 1 gpref_6_9 g_5 = gr_6_9 :=
  gap_loopR_step gSeg6_8 grstep_6_9

set_option maxRecDepth 16384 in
theorem gSeg6_10 : addGapBin18.loopR g_5 6 1 gpref_6_10 g_5 = gr_6_10 :=
  gap_loopR_step gSeg6_9 grstep_6_10

set_option maxRecDepth 16384 in
theorem gSeg6_11 : addGapBin18.loopR g_5 6 1 gpref_6_11 g_5 = gr_6_11 :=
  gap_loopR_step gSeg6_10 grstep_6_11

set_option maxRecDepth 16384 in
theorem gSeg6_12 : addGapBin18.loopR g_5 6 1 gpref_6_12 g_5 = gr_6_12 :=
  gap_loopR_step gSeg6_11 grstep_6_12

set_option maxRecDepth 16384 in
theorem gSeg6_13 : addGapBin18.loopR g_5 6 1 gpref_6_13 g_5 = gr_6_13 :=
  gap_loopR_step gSeg6_12 grstep_6_13

set_option maxRecDepth 16384 in
theorem gSeg6_14 : addGapBin18.loopR g_5 6 1 gpref_6_14 g_5 = gr_6_14 :=
  gap_loopR_step gSeg6_13 grstep_6_14

set_option maxRecDepth 16384 in
theorem gSeg6_15 : addGapBin18.loopR g_5 6 1 gpref_6_15 g_5 = gr_6_15 :=
  gap_loopR_step gSeg6_14 grstep_6_15

set_option maxRecDepth 16384 in
theorem gSeg6_16 : addGapBin18.loopR g_5 6 1 gpref_6_16 g_5 = gr_6_16 :=
  gap_loopR_step gSeg6_15 grstep_6_16

set_option maxRecDepth 16384 in
theorem gSeg6_17 : addGapBin18.loopR g_5 6 1 gpref_6_17 g_5 = gr_6_17 :=
  gap_loopR_step gSeg6_16 grstep_6_17

set_option maxRecDepth 16384 in
theorem gSeg6_18 : addGapBin18.loopR g_5 6 1 gpref_6_18 g_5 = gr_6_18 :=
  gap_loopR_step gSeg6_17 grstep_6_18

set_option maxRecDepth 16384 in
theorem gSeg6_19 : addGapBin18.loopR g_5 6 1 gpref_6_19 g_5 = gr_6_19 :=
  gap_loopR_step gSeg6_18 grstep_6_19

set_option maxRecDepth 16384 in
theorem gSeg6_20 : addGapBin18.loopR g_5 6 1 gpref_6_20 g_5 = gr_6_20 :=
  gap_loopR_step gSeg6_19 grstep_6_20

set_option maxRecDepth 16384 in
theorem gSeg6_21 : addGapBin18.loopR g_5 6 1 gpref_6_21 g_5 = gr_6_21 :=
  gap_loopR_step gSeg6_20 grstep_6_21

set_option maxRecDepth 16384 in
theorem gSeg6_22 : addGapBin18.loopR g_5 6 1 gpref_6_22 g_5 = gr_6_22 :=
  gap_loopR_step gSeg6_21 grstep_6_22

set_option maxRecDepth 16384 in
theorem g6 : runGapDp18 (bins18For 1) 6 1962 = g_6 :=
  runGapDp18_oneBin_of_loopR g5 gnonempty_6 gactive_6 gsurv_6 gcoeffs_6 gSeg6_22 gfin_6

set_option maxRecDepth 16384 in
theorem gSeg7_0 : addGapBin18.loopR g_6 7 1 gpref_7_0 g_6 = gr_7_0 :=
  grstep_7_0

set_option maxRecDepth 16384 in
theorem gSeg7_1 : addGapBin18.loopR g_6 7 1 gpref_7_1 g_6 = gr_7_1 :=
  gap_loopR_step gSeg7_0 grstep_7_1

set_option maxRecDepth 16384 in
theorem gSeg7_2 : addGapBin18.loopR g_6 7 1 gpref_7_2 g_6 = gr_7_2 :=
  gap_loopR_step gSeg7_1 grstep_7_2

set_option maxRecDepth 16384 in
theorem gSeg7_3 : addGapBin18.loopR g_6 7 1 gpref_7_3 g_6 = gr_7_3 :=
  gap_loopR_step gSeg7_2 grstep_7_3

set_option maxRecDepth 16384 in
theorem gSeg7_4 : addGapBin18.loopR g_6 7 1 gpref_7_4 g_6 = gr_7_4 :=
  gap_loopR_step gSeg7_3 grstep_7_4

set_option maxRecDepth 16384 in
theorem gSeg7_5 : addGapBin18.loopR g_6 7 1 gpref_7_5 g_6 = gr_7_5 :=
  gap_loopR_step gSeg7_4 grstep_7_5

set_option maxRecDepth 16384 in
theorem gSeg7_6 : addGapBin18.loopR g_6 7 1 gpref_7_6 g_6 = gr_7_6 :=
  gap_loopR_step gSeg7_5 grstep_7_6

set_option maxRecDepth 16384 in
theorem gSeg7_7 : addGapBin18.loopR g_6 7 1 gpref_7_7 g_6 = gr_7_7 :=
  gap_loopR_step gSeg7_6 grstep_7_7

set_option maxRecDepth 16384 in
theorem gSeg7_8 : addGapBin18.loopR g_6 7 1 gpref_7_8 g_6 = gr_7_8 :=
  gap_loopR_step gSeg7_7 grstep_7_8

set_option maxRecDepth 16384 in
theorem gSeg7_9 : addGapBin18.loopR g_6 7 1 gpref_7_9 g_6 = gr_7_9 :=
  gap_loopR_step gSeg7_8 grstep_7_9

set_option maxRecDepth 16384 in
theorem gSeg7_10 : addGapBin18.loopR g_6 7 1 gpref_7_10 g_6 = gr_7_10 :=
  gap_loopR_step gSeg7_9 grstep_7_10

set_option maxRecDepth 16384 in
theorem gSeg7_11 : addGapBin18.loopR g_6 7 1 gpref_7_11 g_6 = gr_7_11 :=
  gap_loopR_step gSeg7_10 grstep_7_11

set_option maxRecDepth 16384 in
theorem gSeg7_12 : addGapBin18.loopR g_6 7 1 gpref_7_12 g_6 = gr_7_12 :=
  gap_loopR_step gSeg7_11 grstep_7_12

set_option maxRecDepth 16384 in
theorem gSeg7_13 : addGapBin18.loopR g_6 7 1 gpref_7_13 g_6 = gr_7_13 :=
  gap_loopR_step gSeg7_12 grstep_7_13

set_option maxRecDepth 16384 in
theorem gSeg7_14 : addGapBin18.loopR g_6 7 1 gpref_7_14 g_6 = gr_7_14 :=
  gap_loopR_step gSeg7_13 grstep_7_14

set_option maxRecDepth 16384 in
theorem gSeg7_15 : addGapBin18.loopR g_6 7 1 gpref_7_15 g_6 = gr_7_15 :=
  gap_loopR_step gSeg7_14 grstep_7_15

set_option maxRecDepth 16384 in
theorem gSeg7_16 : addGapBin18.loopR g_6 7 1 gpref_7_16 g_6 = gr_7_16 :=
  gap_loopR_step gSeg7_15 grstep_7_16

set_option maxRecDepth 16384 in
theorem gSeg7_17 : addGapBin18.loopR g_6 7 1 gpref_7_17 g_6 = gr_7_17 :=
  gap_loopR_step gSeg7_16 grstep_7_17

set_option maxRecDepth 16384 in
theorem gSeg7_18 : addGapBin18.loopR g_6 7 1 gpref_7_18 g_6 = gr_7_18 :=
  gap_loopR_step gSeg7_17 grstep_7_18

set_option maxRecDepth 16384 in
theorem gSeg7_19 : addGapBin18.loopR g_6 7 1 gpref_7_19 g_6 = gr_7_19 :=
  gap_loopR_step gSeg7_18 grstep_7_19

set_option maxRecDepth 16384 in
theorem gSeg7_20 : addGapBin18.loopR g_6 7 1 gpref_7_20 g_6 = gr_7_20 :=
  gap_loopR_step gSeg7_19 grstep_7_20

set_option maxRecDepth 16384 in
theorem gSeg7_21 : addGapBin18.loopR g_6 7 1 gpref_7_21 g_6 = gr_7_21 :=
  gap_loopR_step gSeg7_20 grstep_7_21

set_option maxRecDepth 16384 in
theorem gSeg7_22 : addGapBin18.loopR g_6 7 1 gpref_7_22 g_6 = gr_7_22 :=
  gap_loopR_step gSeg7_21 grstep_7_22

set_option maxRecDepth 16384 in
theorem gSeg7_23 : addGapBin18.loopR g_6 7 1 gpref_7_23 g_6 = gr_7_23 :=
  gap_loopR_step gSeg7_22 grstep_7_23

set_option maxRecDepth 16384 in
theorem gSeg7_24 : addGapBin18.loopR g_6 7 1 gpref_7_24 g_6 = gr_7_24 :=
  gap_loopR_step gSeg7_23 grstep_7_24

set_option maxRecDepth 16384 in
theorem gSeg7_25 : addGapBin18.loopR g_6 7 1 gpref_7_25 g_6 = gr_7_25 :=
  gap_loopR_step gSeg7_24 grstep_7_25

set_option maxRecDepth 16384 in
theorem gSeg7_26 : addGapBin18.loopR g_6 7 1 gpref_7_26 g_6 = gr_7_26 :=
  gap_loopR_step gSeg7_25 grstep_7_26

set_option maxRecDepth 16384 in
theorem gSeg7_27 : addGapBin18.loopR g_6 7 1 gpref_7_27 g_6 = gr_7_27 :=
  gap_loopR_step gSeg7_26 grstep_7_27

set_option maxRecDepth 16384 in
theorem gSeg7_28 : addGapBin18.loopR g_6 7 1 gpref_7_28 g_6 = gr_7_28 :=
  gap_loopR_step gSeg7_27 grstep_7_28

set_option maxRecDepth 16384 in
theorem gSeg7_29 : addGapBin18.loopR g_6 7 1 gpref_7_29 g_6 = gr_7_29 :=
  gap_loopR_step gSeg7_28 grstep_7_29

set_option maxRecDepth 16384 in
theorem gSeg7_30 : addGapBin18.loopR g_6 7 1 gpref_7_30 g_6 = gr_7_30 :=
  gap_loopR_step gSeg7_29 grstep_7_30

set_option maxRecDepth 16384 in
theorem gSeg7_31 : addGapBin18.loopR g_6 7 1 gpref_7_31 g_6 = gr_7_31 :=
  gap_loopR_step gSeg7_30 grstep_7_31

set_option maxRecDepth 16384 in
theorem gSeg7_32 : addGapBin18.loopR g_6 7 1 gpref_7_32 g_6 = gr_7_32 :=
  gap_loopR_step gSeg7_31 grstep_7_32

set_option maxRecDepth 16384 in
theorem gSeg7_33 : addGapBin18.loopR g_6 7 1 gpref_7_33 g_6 = gr_7_33 :=
  gap_loopR_step gSeg7_32 grstep_7_33

set_option maxRecDepth 16384 in
theorem gSeg7_34 : addGapBin18.loopR g_6 7 1 gpref_7_34 g_6 = gr_7_34 :=
  gap_loopR_step gSeg7_33 grstep_7_34

set_option maxRecDepth 16384 in
theorem gSeg7_35 : addGapBin18.loopR g_6 7 1 gpref_7_35 g_6 = gr_7_35 :=
  gap_loopR_step gSeg7_34 grstep_7_35

set_option maxRecDepth 16384 in
theorem gSeg7_36 : addGapBin18.loopR g_6 7 1 gpref_7_36 g_6 = gr_7_36 :=
  gap_loopR_step gSeg7_35 grstep_7_36

set_option maxRecDepth 16384 in
theorem gSeg7_37 : addGapBin18.loopR g_6 7 1 gpref_7_37 g_6 = gr_7_37 :=
  gap_loopR_step gSeg7_36 grstep_7_37

set_option maxRecDepth 16384 in
theorem gSeg7_38 : addGapBin18.loopR g_6 7 1 gpref_7_38 g_6 = gr_7_38 :=
  gap_loopR_step gSeg7_37 grstep_7_38

set_option maxRecDepth 16384 in
theorem gSeg7_39 : addGapBin18.loopR g_6 7 1 gpref_7_39 g_6 = gr_7_39 :=
  gap_loopR_step gSeg7_38 grstep_7_39

set_option maxRecDepth 16384 in
theorem gSeg7_40 : addGapBin18.loopR g_6 7 1 gpref_7_40 g_6 = gr_7_40 :=
  gap_loopR_step gSeg7_39 grstep_7_40

set_option maxRecDepth 16384 in
theorem g7 : runGapDp18 (bins18For 1) 7 1962 = g_7 :=
  runGapDp18_oneBin_of_loopR g6 gnonempty_7 gactive_7 gsurv_7 gcoeffs_7 gSeg7_40 gfin_7

set_option maxRecDepth 16384 in
theorem gSeg8_0 : addGapBin18.loopR g_7 8 1 gpref_8_0 g_7 = gr_8_0 :=
  grstep_8_0

set_option maxRecDepth 16384 in
theorem gSeg8_1 : addGapBin18.loopR g_7 8 1 gpref_8_1 g_7 = gr_8_1 :=
  gap_loopR_step gSeg8_0 grstep_8_1

set_option maxRecDepth 16384 in
theorem gSeg8_2 : addGapBin18.loopR g_7 8 1 gpref_8_2 g_7 = gr_8_2 :=
  gap_loopR_step gSeg8_1 grstep_8_2

set_option maxRecDepth 16384 in
theorem gSeg8_3 : addGapBin18.loopR g_7 8 1 gpref_8_3 g_7 = gr_8_3 :=
  gap_loopR_step gSeg8_2 grstep_8_3

set_option maxRecDepth 16384 in
theorem gSeg8_4 : addGapBin18.loopR g_7 8 1 gpref_8_4 g_7 = gr_8_4 :=
  gap_loopR_step gSeg8_3 grstep_8_4

set_option maxRecDepth 16384 in
theorem gSeg8_5 : addGapBin18.loopR g_7 8 1 gpref_8_5 g_7 = gr_8_5 :=
  gap_loopR_step gSeg8_4 grstep_8_5

set_option maxRecDepth 16384 in
theorem gSeg8_6 : addGapBin18.loopR g_7 8 1 gpref_8_6 g_7 = gr_8_6 :=
  gap_loopR_step gSeg8_5 grstep_8_6

set_option maxRecDepth 16384 in
theorem gSeg8_7 : addGapBin18.loopR g_7 8 1 gpref_8_7 g_7 = gr_8_7 :=
  gap_loopR_step gSeg8_6 grstep_8_7

set_option maxRecDepth 16384 in
theorem gSeg8_8 : addGapBin18.loopR g_7 8 1 gpref_8_8 g_7 = gr_8_8 :=
  gap_loopR_step gSeg8_7 grstep_8_8

set_option maxRecDepth 16384 in
theorem gSeg8_9 : addGapBin18.loopR g_7 8 1 gpref_8_9 g_7 = gr_8_9 :=
  gap_loopR_step gSeg8_8 grstep_8_9

set_option maxRecDepth 16384 in
theorem gSeg8_10 : addGapBin18.loopR g_7 8 1 gpref_8_10 g_7 = gr_8_10 :=
  gap_loopR_step gSeg8_9 grstep_8_10

set_option maxRecDepth 16384 in
theorem gSeg8_11 : addGapBin18.loopR g_7 8 1 gpref_8_11 g_7 = gr_8_11 :=
  gap_loopR_step gSeg8_10 grstep_8_11

set_option maxRecDepth 16384 in
theorem gSeg8_12 : addGapBin18.loopR g_7 8 1 gpref_8_12 g_7 = gr_8_12 :=
  gap_loopR_step gSeg8_11 grstep_8_12

set_option maxRecDepth 16384 in
theorem gSeg8_13 : addGapBin18.loopR g_7 8 1 gpref_8_13 g_7 = gr_8_13 :=
  gap_loopR_step gSeg8_12 grstep_8_13

set_option maxRecDepth 16384 in
theorem gSeg8_14 : addGapBin18.loopR g_7 8 1 gpref_8_14 g_7 = gr_8_14 :=
  gap_loopR_step gSeg8_13 grstep_8_14

set_option maxRecDepth 16384 in
theorem gSeg8_15 : addGapBin18.loopR g_7 8 1 gpref_8_15 g_7 = gr_8_15 :=
  gap_loopR_step gSeg8_14 grstep_8_15

set_option maxRecDepth 16384 in
theorem gSeg8_16 : addGapBin18.loopR g_7 8 1 gpref_8_16 g_7 = gr_8_16 :=
  gap_loopR_step gSeg8_15 grstep_8_16

set_option maxRecDepth 16384 in
theorem gSeg8_17 : addGapBin18.loopR g_7 8 1 gpref_8_17 g_7 = gr_8_17 :=
  gap_loopR_step gSeg8_16 grstep_8_17

set_option maxRecDepth 16384 in
theorem gSeg8_18 : addGapBin18.loopR g_7 8 1 gpref_8_18 g_7 = gr_8_18 :=
  gap_loopR_step gSeg8_17 grstep_8_18

set_option maxRecDepth 16384 in
theorem gSeg8_19 : addGapBin18.loopR g_7 8 1 gpref_8_19 g_7 = gr_8_19 :=
  gap_loopR_step gSeg8_18 grstep_8_19

set_option maxRecDepth 16384 in
theorem gSeg8_20 : addGapBin18.loopR g_7 8 1 gpref_8_20 g_7 = gr_8_20 :=
  gap_loopR_step gSeg8_19 grstep_8_20

set_option maxRecDepth 16384 in
theorem gSeg8_21 : addGapBin18.loopR g_7 8 1 gpref_8_21 g_7 = gr_8_21 :=
  gap_loopR_step gSeg8_20 grstep_8_21

set_option maxRecDepth 16384 in
theorem gSeg8_22 : addGapBin18.loopR g_7 8 1 gpref_8_22 g_7 = gr_8_22 :=
  gap_loopR_step gSeg8_21 grstep_8_22

set_option maxRecDepth 16384 in
theorem gSeg8_23 : addGapBin18.loopR g_7 8 1 gpref_8_23 g_7 = gr_8_23 :=
  gap_loopR_step gSeg8_22 grstep_8_23

set_option maxRecDepth 16384 in
theorem gSeg8_24 : addGapBin18.loopR g_7 8 1 gpref_8_24 g_7 = gr_8_24 :=
  gap_loopR_step gSeg8_23 grstep_8_24

set_option maxRecDepth 16384 in
theorem gSeg8_25 : addGapBin18.loopR g_7 8 1 gpref_8_25 g_7 = gr_8_25 :=
  gap_loopR_step gSeg8_24 grstep_8_25

set_option maxRecDepth 16384 in
theorem gSeg8_26 : addGapBin18.loopR g_7 8 1 gpref_8_26 g_7 = gr_8_26 :=
  gap_loopR_step gSeg8_25 grstep_8_26

set_option maxRecDepth 16384 in
theorem gSeg8_27 : addGapBin18.loopR g_7 8 1 gpref_8_27 g_7 = gr_8_27 :=
  gap_loopR_step gSeg8_26 grstep_8_27

set_option maxRecDepth 16384 in
theorem gSeg8_28 : addGapBin18.loopR g_7 8 1 gpref_8_28 g_7 = gr_8_28 :=
  gap_loopR_step gSeg8_27 grstep_8_28

set_option maxRecDepth 16384 in
theorem gSeg8_29 : addGapBin18.loopR g_7 8 1 gpref_8_29 g_7 = gr_8_29 :=
  gap_loopR_step gSeg8_28 grstep_8_29

set_option maxRecDepth 16384 in
theorem gSeg8_30 : addGapBin18.loopR g_7 8 1 gpref_8_30 g_7 = gr_8_30 :=
  gap_loopR_step gSeg8_29 grstep_8_30

set_option maxRecDepth 16384 in
theorem gSeg8_31 : addGapBin18.loopR g_7 8 1 gpref_8_31 g_7 = gr_8_31 :=
  gap_loopR_step gSeg8_30 grstep_8_31

set_option maxRecDepth 16384 in
theorem gSeg8_32 : addGapBin18.loopR g_7 8 1 gpref_8_32 g_7 = gr_8_32 :=
  gap_loopR_step gSeg8_31 grstep_8_32

set_option maxRecDepth 16384 in
theorem gSeg8_33 : addGapBin18.loopR g_7 8 1 gpref_8_33 g_7 = gr_8_33 :=
  gap_loopR_step gSeg8_32 grstep_8_33

set_option maxRecDepth 16384 in
theorem gSeg8_34 : addGapBin18.loopR g_7 8 1 gpref_8_34 g_7 = gr_8_34 :=
  gap_loopR_step gSeg8_33 grstep_8_34

set_option maxRecDepth 16384 in
theorem gSeg8_35 : addGapBin18.loopR g_7 8 1 gpref_8_35 g_7 = gr_8_35 :=
  gap_loopR_step gSeg8_34 grstep_8_35

set_option maxRecDepth 16384 in
theorem gSeg8_36 : addGapBin18.loopR g_7 8 1 gpref_8_36 g_7 = gr_8_36 :=
  gap_loopR_step gSeg8_35 grstep_8_36

set_option maxRecDepth 16384 in
theorem gSeg8_37 : addGapBin18.loopR g_7 8 1 gpref_8_37 g_7 = gr_8_37 :=
  gap_loopR_step gSeg8_36 grstep_8_37

set_option maxRecDepth 16384 in
theorem gSeg8_38 : addGapBin18.loopR g_7 8 1 gpref_8_38 g_7 = gr_8_38 :=
  gap_loopR_step gSeg8_37 grstep_8_38

set_option maxRecDepth 16384 in
theorem gSeg8_39 : addGapBin18.loopR g_7 8 1 gpref_8_39 g_7 = gr_8_39 :=
  gap_loopR_step gSeg8_38 grstep_8_39

set_option maxRecDepth 16384 in
theorem gSeg8_40 : addGapBin18.loopR g_7 8 1 gpref_8_40 g_7 = gr_8_40 :=
  gap_loopR_step gSeg8_39 grstep_8_40

set_option maxRecDepth 16384 in
theorem gSeg8_41 : addGapBin18.loopR g_7 8 1 gpref_8_41 g_7 = gr_8_41 :=
  gap_loopR_step gSeg8_40 grstep_8_41

set_option maxRecDepth 16384 in
theorem gSeg8_42 : addGapBin18.loopR g_7 8 1 gpref_8_42 g_7 = gr_8_42 :=
  gap_loopR_step gSeg8_41 grstep_8_42

set_option maxRecDepth 16384 in
theorem gSeg8_43 : addGapBin18.loopR g_7 8 1 gpref_8_43 g_7 = gr_8_43 :=
  gap_loopR_step gSeg8_42 grstep_8_43

set_option maxRecDepth 16384 in
theorem gSeg8_44 : addGapBin18.loopR g_7 8 1 gpref_8_44 g_7 = gr_8_44 :=
  gap_loopR_step gSeg8_43 grstep_8_44

set_option maxRecDepth 16384 in
theorem gSeg8_45 : addGapBin18.loopR g_7 8 1 gpref_8_45 g_7 = gr_8_45 :=
  gap_loopR_step gSeg8_44 grstep_8_45

set_option maxRecDepth 16384 in
theorem gSeg8_46 : addGapBin18.loopR g_7 8 1 gpref_8_46 g_7 = gr_8_46 :=
  gap_loopR_step gSeg8_45 grstep_8_46

set_option maxRecDepth 16384 in
theorem gSeg8_47 : addGapBin18.loopR g_7 8 1 gpref_8_47 g_7 = gr_8_47 :=
  gap_loopR_step gSeg8_46 grstep_8_47

set_option maxRecDepth 16384 in
theorem gSeg8_48 : addGapBin18.loopR g_7 8 1 gpref_8_48 g_7 = gr_8_48 :=
  gap_loopR_step gSeg8_47 grstep_8_48

set_option maxRecDepth 16384 in
theorem gSeg8_49 : addGapBin18.loopR g_7 8 1 gpref_8_49 g_7 = gr_8_49 :=
  gap_loopR_step gSeg8_48 grstep_8_49

set_option maxRecDepth 16384 in
theorem gSeg8_50 : addGapBin18.loopR g_7 8 1 gpref_8_50 g_7 = gr_8_50 :=
  gap_loopR_step gSeg8_49 grstep_8_50

set_option maxRecDepth 16384 in
theorem gSeg8_51 : addGapBin18.loopR g_7 8 1 gpref_8_51 g_7 = gr_8_51 :=
  gap_loopR_step gSeg8_50 grstep_8_51

set_option maxRecDepth 16384 in
theorem gSeg8_52 : addGapBin18.loopR g_7 8 1 gpref_8_52 g_7 = gr_8_52 :=
  gap_loopR_step gSeg8_51 grstep_8_52

set_option maxRecDepth 16384 in
theorem gSeg8_53 : addGapBin18.loopR g_7 8 1 gpref_8_53 g_7 = gr_8_53 :=
  gap_loopR_step gSeg8_52 grstep_8_53

set_option maxRecDepth 16384 in
theorem gSeg8_54 : addGapBin18.loopR g_7 8 1 gpref_8_54 g_7 = gr_8_54 :=
  gap_loopR_step gSeg8_53 grstep_8_54

set_option maxRecDepth 16384 in
theorem gSeg8_55 : addGapBin18.loopR g_7 8 1 gpref_8_55 g_7 = gr_8_55 :=
  gap_loopR_step gSeg8_54 grstep_8_55

set_option maxRecDepth 16384 in
theorem g8 : runGapDp18 (bins18For 1) 8 1962 = g_8 :=
  runGapDp18_oneBin_of_loopR g7 gnonempty_8 gactive_8 gsurv_8 gcoeffs_8 gSeg8_55 gfin_8

set_option maxRecDepth 16384 in
theorem gSeg9_0 : addGapBin18.loopR g_8 9 1 gpref_9_0 g_8 = gr_9_0 :=
  grstep_9_0

set_option maxRecDepth 16384 in
theorem gSeg9_1 : addGapBin18.loopR g_8 9 1 gpref_9_1 g_8 = gr_9_1 :=
  gap_loopR_step gSeg9_0 grstep_9_1

set_option maxRecDepth 16384 in
theorem gSeg9_2 : addGapBin18.loopR g_8 9 1 gpref_9_2 g_8 = gr_9_2 :=
  gap_loopR_step gSeg9_1 grstep_9_2

set_option maxRecDepth 16384 in
theorem gSeg9_3 : addGapBin18.loopR g_8 9 1 gpref_9_3 g_8 = gr_9_3 :=
  gap_loopR_step gSeg9_2 grstep_9_3

set_option maxRecDepth 16384 in
theorem gSeg9_4 : addGapBin18.loopR g_8 9 1 gpref_9_4 g_8 = gr_9_4 :=
  gap_loopR_step gSeg9_3 grstep_9_4

set_option maxRecDepth 16384 in
theorem gSeg9_5 : addGapBin18.loopR g_8 9 1 gpref_9_5 g_8 = gr_9_5 :=
  gap_loopR_step gSeg9_4 grstep_9_5

set_option maxRecDepth 16384 in
theorem gSeg9_6 : addGapBin18.loopR g_8 9 1 gpref_9_6 g_8 = gr_9_6 :=
  gap_loopR_step gSeg9_5 grstep_9_6

set_option maxRecDepth 16384 in
theorem gSeg9_7 : addGapBin18.loopR g_8 9 1 gpref_9_7 g_8 = gr_9_7 :=
  gap_loopR_step gSeg9_6 grstep_9_7

set_option maxRecDepth 16384 in
theorem gSeg9_8 : addGapBin18.loopR g_8 9 1 gpref_9_8 g_8 = gr_9_8 :=
  gap_loopR_step gSeg9_7 grstep_9_8

set_option maxRecDepth 16384 in
theorem gSeg9_9 : addGapBin18.loopR g_8 9 1 gpref_9_9 g_8 = gr_9_9 :=
  gap_loopR_step gSeg9_8 grstep_9_9

set_option maxRecDepth 16384 in
theorem gSeg9_10 : addGapBin18.loopR g_8 9 1 gpref_9_10 g_8 = gr_9_10 :=
  gap_loopR_step gSeg9_9 grstep_9_10

set_option maxRecDepth 16384 in
theorem gSeg9_11 : addGapBin18.loopR g_8 9 1 gpref_9_11 g_8 = gr_9_11 :=
  gap_loopR_step gSeg9_10 grstep_9_11

set_option maxRecDepth 16384 in
theorem gSeg9_12 : addGapBin18.loopR g_8 9 1 gpref_9_12 g_8 = gr_9_12 :=
  gap_loopR_step gSeg9_11 grstep_9_12

set_option maxRecDepth 16384 in
theorem gSeg9_13 : addGapBin18.loopR g_8 9 1 gpref_9_13 g_8 = gr_9_13 :=
  gap_loopR_step gSeg9_12 grstep_9_13

set_option maxRecDepth 16384 in
theorem gSeg9_14 : addGapBin18.loopR g_8 9 1 gpref_9_14 g_8 = gr_9_14 :=
  gap_loopR_step gSeg9_13 grstep_9_14

set_option maxRecDepth 16384 in
theorem gSeg9_15 : addGapBin18.loopR g_8 9 1 gpref_9_15 g_8 = gr_9_15 :=
  gap_loopR_step gSeg9_14 grstep_9_15

set_option maxRecDepth 16384 in
theorem gSeg9_16 : addGapBin18.loopR g_8 9 1 gpref_9_16 g_8 = gr_9_16 :=
  gap_loopR_step gSeg9_15 grstep_9_16

set_option maxRecDepth 16384 in
theorem gSeg9_17 : addGapBin18.loopR g_8 9 1 gpref_9_17 g_8 = gr_9_17 :=
  gap_loopR_step gSeg9_16 grstep_9_17

set_option maxRecDepth 16384 in
theorem gSeg9_18 : addGapBin18.loopR g_8 9 1 gpref_9_18 g_8 = gr_9_18 :=
  gap_loopR_step gSeg9_17 grstep_9_18

set_option maxRecDepth 16384 in
theorem gSeg9_19 : addGapBin18.loopR g_8 9 1 gpref_9_19 g_8 = gr_9_19 :=
  gap_loopR_step gSeg9_18 grstep_9_19

set_option maxRecDepth 16384 in
theorem gSeg9_20 : addGapBin18.loopR g_8 9 1 gpref_9_20 g_8 = gr_9_20 :=
  gap_loopR_step gSeg9_19 grstep_9_20

set_option maxRecDepth 16384 in
theorem gSeg9_21 : addGapBin18.loopR g_8 9 1 gpref_9_21 g_8 = gr_9_21 :=
  gap_loopR_step gSeg9_20 grstep_9_21

set_option maxRecDepth 16384 in
theorem gSeg9_22 : addGapBin18.loopR g_8 9 1 gpref_9_22 g_8 = gr_9_22 :=
  gap_loopR_step gSeg9_21 grstep_9_22

set_option maxRecDepth 16384 in
theorem gSeg9_23 : addGapBin18.loopR g_8 9 1 gpref_9_23 g_8 = gr_9_23 :=
  gap_loopR_step gSeg9_22 grstep_9_23

set_option maxRecDepth 16384 in
theorem gSeg9_24 : addGapBin18.loopR g_8 9 1 gpref_9_24 g_8 = gr_9_24 :=
  gap_loopR_step gSeg9_23 grstep_9_24

set_option maxRecDepth 16384 in
theorem gSeg9_25 : addGapBin18.loopR g_8 9 1 gpref_9_25 g_8 = gr_9_25 :=
  gap_loopR_step gSeg9_24 grstep_9_25

set_option maxRecDepth 16384 in
theorem gSeg9_26 : addGapBin18.loopR g_8 9 1 gpref_9_26 g_8 = gr_9_26 :=
  gap_loopR_step gSeg9_25 grstep_9_26

set_option maxRecDepth 16384 in
theorem gSeg9_27 : addGapBin18.loopR g_8 9 1 gpref_9_27 g_8 = gr_9_27 :=
  gap_loopR_step gSeg9_26 grstep_9_27

set_option maxRecDepth 16384 in
theorem gSeg9_28 : addGapBin18.loopR g_8 9 1 gpref_9_28 g_8 = gr_9_28 :=
  gap_loopR_step gSeg9_27 grstep_9_28

set_option maxRecDepth 16384 in
theorem gSeg9_29 : addGapBin18.loopR g_8 9 1 gpref_9_29 g_8 = gr_9_29 :=
  gap_loopR_step gSeg9_28 grstep_9_29

set_option maxRecDepth 16384 in
theorem gSeg9_30 : addGapBin18.loopR g_8 9 1 gpref_9_30 g_8 = gr_9_30 :=
  gap_loopR_step gSeg9_29 grstep_9_30

set_option maxRecDepth 16384 in
theorem gSeg9_31 : addGapBin18.loopR g_8 9 1 gpref_9_31 g_8 = gr_9_31 :=
  gap_loopR_step gSeg9_30 grstep_9_31

set_option maxRecDepth 16384 in
theorem gSeg9_32 : addGapBin18.loopR g_8 9 1 gpref_9_32 g_8 = gr_9_32 :=
  gap_loopR_step gSeg9_31 grstep_9_32

set_option maxRecDepth 16384 in
theorem gSeg9_33 : addGapBin18.loopR g_8 9 1 gpref_9_33 g_8 = gr_9_33 :=
  gap_loopR_step gSeg9_32 grstep_9_33

set_option maxRecDepth 16384 in
theorem gSeg9_34 : addGapBin18.loopR g_8 9 1 gpref_9_34 g_8 = gr_9_34 :=
  gap_loopR_step gSeg9_33 grstep_9_34

set_option maxRecDepth 16384 in
theorem gSeg9_35 : addGapBin18.loopR g_8 9 1 gpref_9_35 g_8 = gr_9_35 :=
  gap_loopR_step gSeg9_34 grstep_9_35

set_option maxRecDepth 16384 in
theorem gSeg9_36 : addGapBin18.loopR g_8 9 1 gpref_9_36 g_8 = gr_9_36 :=
  gap_loopR_step gSeg9_35 grstep_9_36

set_option maxRecDepth 16384 in
theorem gSeg9_37 : addGapBin18.loopR g_8 9 1 gpref_9_37 g_8 = gr_9_37 :=
  gap_loopR_step gSeg9_36 grstep_9_37

set_option maxRecDepth 16384 in
theorem gSeg9_38 : addGapBin18.loopR g_8 9 1 gpref_9_38 g_8 = gr_9_38 :=
  gap_loopR_step gSeg9_37 grstep_9_38

set_option maxRecDepth 16384 in
theorem gSeg9_39 : addGapBin18.loopR g_8 9 1 gpref_9_39 g_8 = gr_9_39 :=
  gap_loopR_step gSeg9_38 grstep_9_39

set_option maxRecDepth 16384 in
theorem gSeg9_40 : addGapBin18.loopR g_8 9 1 gpref_9_40 g_8 = gr_9_40 :=
  gap_loopR_step gSeg9_39 grstep_9_40

set_option maxRecDepth 16384 in
theorem gSeg9_41 : addGapBin18.loopR g_8 9 1 gpref_9_41 g_8 = gr_9_41 :=
  gap_loopR_step gSeg9_40 grstep_9_41

set_option maxRecDepth 16384 in
theorem gSeg9_42 : addGapBin18.loopR g_8 9 1 gpref_9_42 g_8 = gr_9_42 :=
  gap_loopR_step gSeg9_41 grstep_9_42

set_option maxRecDepth 16384 in
theorem gSeg9_43 : addGapBin18.loopR g_8 9 1 gpref_9_43 g_8 = gr_9_43 :=
  gap_loopR_step gSeg9_42 grstep_9_43

set_option maxRecDepth 16384 in
theorem gSeg9_44 : addGapBin18.loopR g_8 9 1 gpref_9_44 g_8 = gr_9_44 :=
  gap_loopR_step gSeg9_43 grstep_9_44

set_option maxRecDepth 16384 in
theorem gSeg9_45 : addGapBin18.loopR g_8 9 1 gpref_9_45 g_8 = gr_9_45 :=
  gap_loopR_step gSeg9_44 grstep_9_45

set_option maxRecDepth 16384 in
theorem gSeg9_46 : addGapBin18.loopR g_8 9 1 gpref_9_46 g_8 = gr_9_46 :=
  gap_loopR_step gSeg9_45 grstep_9_46

set_option maxRecDepth 16384 in
theorem gSeg9_47 : addGapBin18.loopR g_8 9 1 gpref_9_47 g_8 = gr_9_47 :=
  gap_loopR_step gSeg9_46 grstep_9_47

set_option maxRecDepth 16384 in
theorem gSeg9_48 : addGapBin18.loopR g_8 9 1 gpref_9_48 g_8 = gr_9_48 :=
  gap_loopR_step gSeg9_47 grstep_9_48

set_option maxRecDepth 16384 in
theorem gSeg9_49 : addGapBin18.loopR g_8 9 1 gpref_9_49 g_8 = gr_9_49 :=
  gap_loopR_step gSeg9_48 grstep_9_49

set_option maxRecDepth 16384 in
theorem g9 : runGapDp18 (bins18For 1) 9 1962 = g_9 :=
  runGapDp18_oneBin_of_loopR g8 gnonempty_9 gactive_9 gsurv_9 gcoeffs_9 gSeg9_49 gfin_9

set_option maxRecDepth 16384 in
theorem gSeg10_0 : addGapBin18.loopR g_9 10 1 gpref_10_0 g_9 = gr_10_0 :=
  grstep_10_0

set_option maxRecDepth 16384 in
theorem gSeg10_1 : addGapBin18.loopR g_9 10 1 gpref_10_1 g_9 = gr_10_1 :=
  gap_loopR_step gSeg10_0 grstep_10_1

set_option maxRecDepth 16384 in
theorem gSeg10_2 : addGapBin18.loopR g_9 10 1 gpref_10_2 g_9 = gr_10_2 :=
  gap_loopR_step gSeg10_1 grstep_10_2

set_option maxRecDepth 16384 in
theorem gSeg10_3 : addGapBin18.loopR g_9 10 1 gpref_10_3 g_9 = gr_10_3 :=
  gap_loopR_step gSeg10_2 grstep_10_3

set_option maxRecDepth 16384 in
theorem gSeg10_4 : addGapBin18.loopR g_9 10 1 gpref_10_4 g_9 = gr_10_4 :=
  gap_loopR_step gSeg10_3 grstep_10_4

set_option maxRecDepth 16384 in
theorem gSeg10_5 : addGapBin18.loopR g_9 10 1 gpref_10_5 g_9 = gr_10_5 :=
  gap_loopR_step gSeg10_4 grstep_10_5

set_option maxRecDepth 16384 in
theorem gSeg10_6 : addGapBin18.loopR g_9 10 1 gpref_10_6 g_9 = gr_10_6 :=
  gap_loopR_step gSeg10_5 grstep_10_6

set_option maxRecDepth 16384 in
theorem gSeg10_7 : addGapBin18.loopR g_9 10 1 gpref_10_7 g_9 = gr_10_7 :=
  gap_loopR_step gSeg10_6 grstep_10_7

set_option maxRecDepth 16384 in
theorem gSeg10_8 : addGapBin18.loopR g_9 10 1 gpref_10_8 g_9 = gr_10_8 :=
  gap_loopR_step gSeg10_7 grstep_10_8

set_option maxRecDepth 16384 in
theorem gSeg10_9 : addGapBin18.loopR g_9 10 1 gpref_10_9 g_9 = gr_10_9 :=
  gap_loopR_step gSeg10_8 grstep_10_9

set_option maxRecDepth 16384 in
theorem gSeg10_10 : addGapBin18.loopR g_9 10 1 gpref_10_10 g_9 = gr_10_10 :=
  gap_loopR_step gSeg10_9 grstep_10_10

set_option maxRecDepth 16384 in
theorem gSeg10_11 : addGapBin18.loopR g_9 10 1 gpref_10_11 g_9 = gr_10_11 :=
  gap_loopR_step gSeg10_10 grstep_10_11

set_option maxRecDepth 16384 in
theorem gSeg10_12 : addGapBin18.loopR g_9 10 1 gpref_10_12 g_9 = gr_10_12 :=
  gap_loopR_step gSeg10_11 grstep_10_12

set_option maxRecDepth 16384 in
theorem gSeg10_13 : addGapBin18.loopR g_9 10 1 gpref_10_13 g_9 = gr_10_13 :=
  gap_loopR_step gSeg10_12 grstep_10_13

set_option maxRecDepth 16384 in
theorem gSeg10_14 : addGapBin18.loopR g_9 10 1 gpref_10_14 g_9 = gr_10_14 :=
  gap_loopR_step gSeg10_13 grstep_10_14

set_option maxRecDepth 16384 in
theorem gSeg10_15 : addGapBin18.loopR g_9 10 1 gpref_10_15 g_9 = gr_10_15 :=
  gap_loopR_step gSeg10_14 grstep_10_15

set_option maxRecDepth 16384 in
theorem gSeg10_16 : addGapBin18.loopR g_9 10 1 gpref_10_16 g_9 = gr_10_16 :=
  gap_loopR_step gSeg10_15 grstep_10_16

set_option maxRecDepth 16384 in
theorem gSeg10_17 : addGapBin18.loopR g_9 10 1 gpref_10_17 g_9 = gr_10_17 :=
  gap_loopR_step gSeg10_16 grstep_10_17

set_option maxRecDepth 16384 in
theorem gSeg10_18 : addGapBin18.loopR g_9 10 1 gpref_10_18 g_9 = gr_10_18 :=
  gap_loopR_step gSeg10_17 grstep_10_18

set_option maxRecDepth 16384 in
theorem gSeg10_19 : addGapBin18.loopR g_9 10 1 gpref_10_19 g_9 = gr_10_19 :=
  gap_loopR_step gSeg10_18 grstep_10_19

set_option maxRecDepth 16384 in
theorem gSeg10_20 : addGapBin18.loopR g_9 10 1 gpref_10_20 g_9 = gr_10_20 :=
  gap_loopR_step gSeg10_19 grstep_10_20

set_option maxRecDepth 16384 in
theorem gSeg10_21 : addGapBin18.loopR g_9 10 1 gpref_10_21 g_9 = gr_10_21 :=
  gap_loopR_step gSeg10_20 grstep_10_21

set_option maxRecDepth 16384 in
theorem gSeg10_22 : addGapBin18.loopR g_9 10 1 gpref_10_22 g_9 = gr_10_22 :=
  gap_loopR_step gSeg10_21 grstep_10_22

set_option maxRecDepth 16384 in
theorem gSeg10_23 : addGapBin18.loopR g_9 10 1 gpref_10_23 g_9 = gr_10_23 :=
  gap_loopR_step gSeg10_22 grstep_10_23

set_option maxRecDepth 16384 in
theorem gSeg10_24 : addGapBin18.loopR g_9 10 1 gpref_10_24 g_9 = gr_10_24 :=
  gap_loopR_step gSeg10_23 grstep_10_24

set_option maxRecDepth 16384 in
theorem gSeg10_25 : addGapBin18.loopR g_9 10 1 gpref_10_25 g_9 = gr_10_25 :=
  gap_loopR_step gSeg10_24 grstep_10_25

set_option maxRecDepth 16384 in
theorem gSeg10_26 : addGapBin18.loopR g_9 10 1 gpref_10_26 g_9 = gr_10_26 :=
  gap_loopR_step gSeg10_25 grstep_10_26

set_option maxRecDepth 16384 in
theorem gSeg10_27 : addGapBin18.loopR g_9 10 1 gpref_10_27 g_9 = gr_10_27 :=
  gap_loopR_step gSeg10_26 grstep_10_27

set_option maxRecDepth 16384 in
theorem gSeg10_28 : addGapBin18.loopR g_9 10 1 gpref_10_28 g_9 = gr_10_28 :=
  gap_loopR_step gSeg10_27 grstep_10_28

set_option maxRecDepth 16384 in
theorem gSeg10_29 : addGapBin18.loopR g_9 10 1 gpref_10_29 g_9 = gr_10_29 :=
  gap_loopR_step gSeg10_28 grstep_10_29

set_option maxRecDepth 16384 in
theorem gSeg10_30 : addGapBin18.loopR g_9 10 1 gpref_10_30 g_9 = gr_10_30 :=
  gap_loopR_step gSeg10_29 grstep_10_30

set_option maxRecDepth 16384 in
theorem gSeg10_31 : addGapBin18.loopR g_9 10 1 gpref_10_31 g_9 = gr_10_31 :=
  gap_loopR_step gSeg10_30 grstep_10_31

set_option maxRecDepth 16384 in
theorem gSeg10_32 : addGapBin18.loopR g_9 10 1 gpref_10_32 g_9 = gr_10_32 :=
  gap_loopR_step gSeg10_31 grstep_10_32

set_option maxRecDepth 16384 in
theorem gSeg10_33 : addGapBin18.loopR g_9 10 1 gpref_10_33 g_9 = gr_10_33 :=
  gap_loopR_step gSeg10_32 grstep_10_33

set_option maxRecDepth 16384 in
theorem gSeg10_34 : addGapBin18.loopR g_9 10 1 gpref_10_34 g_9 = gr_10_34 :=
  gap_loopR_step gSeg10_33 grstep_10_34

set_option maxRecDepth 16384 in
theorem gSeg10_35 : addGapBin18.loopR g_9 10 1 gpref_10_35 g_9 = gr_10_35 :=
  gap_loopR_step gSeg10_34 grstep_10_35

set_option maxRecDepth 16384 in
theorem gSeg10_36 : addGapBin18.loopR g_9 10 1 gpref_10_36 g_9 = gr_10_36 :=
  gap_loopR_step gSeg10_35 grstep_10_36

set_option maxRecDepth 16384 in
theorem gSeg10_37 : addGapBin18.loopR g_9 10 1 gpref_10_37 g_9 = gr_10_37 :=
  gap_loopR_step gSeg10_36 grstep_10_37

set_option maxRecDepth 16384 in
theorem gSeg10_38 : addGapBin18.loopR g_9 10 1 gpref_10_38 g_9 = gr_10_38 :=
  gap_loopR_step gSeg10_37 grstep_10_38

set_option maxRecDepth 16384 in
theorem gSeg10_39 : addGapBin18.loopR g_9 10 1 gpref_10_39 g_9 = gr_10_39 :=
  gap_loopR_step gSeg10_38 grstep_10_39

set_option maxRecDepth 16384 in
theorem gSeg10_40 : addGapBin18.loopR g_9 10 1 gpref_10_40 g_9 = gr_10_40 :=
  gap_loopR_step gSeg10_39 grstep_10_40

set_option maxRecDepth 16384 in
theorem gSeg10_41 : addGapBin18.loopR g_9 10 1 gpref_10_41 g_9 = gr_10_41 :=
  gap_loopR_step gSeg10_40 grstep_10_41

set_option maxRecDepth 16384 in
theorem gSeg10_42 : addGapBin18.loopR g_9 10 1 gpref_10_42 g_9 = gr_10_42 :=
  gap_loopR_step gSeg10_41 grstep_10_42

set_option maxRecDepth 16384 in
theorem gSeg10_43 : addGapBin18.loopR g_9 10 1 gpref_10_43 g_9 = gr_10_43 :=
  gap_loopR_step gSeg10_42 grstep_10_43

set_option maxRecDepth 16384 in
theorem gSeg10_44 : addGapBin18.loopR g_9 10 1 gpref_10_44 g_9 = gr_10_44 :=
  gap_loopR_step gSeg10_43 grstep_10_44

set_option maxRecDepth 16384 in
theorem g10 : runGapDp18 (bins18For 1) 10 1962 = g_10 :=
  runGapDp18_oneBin_of_loopR g9 gnonempty_10 gactive_10 gsurv_10 gcoeffs_10 gSeg10_44 gfin_10

set_option maxRecDepth 16384 in
theorem gSeg11_0 : addGapBin18.loopR g_10 11 1 gpref_11_0 g_10 = gr_11_0 :=
  grstep_11_0

set_option maxRecDepth 16384 in
theorem gSeg11_1 : addGapBin18.loopR g_10 11 1 gpref_11_1 g_10 = gr_11_1 :=
  gap_loopR_step gSeg11_0 grstep_11_1

set_option maxRecDepth 16384 in
theorem gSeg11_2 : addGapBin18.loopR g_10 11 1 gpref_11_2 g_10 = gr_11_2 :=
  gap_loopR_step gSeg11_1 grstep_11_2

set_option maxRecDepth 16384 in
theorem gSeg11_3 : addGapBin18.loopR g_10 11 1 gpref_11_3 g_10 = gr_11_3 :=
  gap_loopR_step gSeg11_2 grstep_11_3

set_option maxRecDepth 16384 in
theorem gSeg11_4 : addGapBin18.loopR g_10 11 1 gpref_11_4 g_10 = gr_11_4 :=
  gap_loopR_step gSeg11_3 grstep_11_4

set_option maxRecDepth 16384 in
theorem gSeg11_5 : addGapBin18.loopR g_10 11 1 gpref_11_5 g_10 = gr_11_5 :=
  gap_loopR_step gSeg11_4 grstep_11_5

set_option maxRecDepth 16384 in
theorem gSeg11_6 : addGapBin18.loopR g_10 11 1 gpref_11_6 g_10 = gr_11_6 :=
  gap_loopR_step gSeg11_5 grstep_11_6

set_option maxRecDepth 16384 in
theorem gSeg11_7 : addGapBin18.loopR g_10 11 1 gpref_11_7 g_10 = gr_11_7 :=
  gap_loopR_step gSeg11_6 grstep_11_7

set_option maxRecDepth 16384 in
theorem gSeg11_8 : addGapBin18.loopR g_10 11 1 gpref_11_8 g_10 = gr_11_8 :=
  gap_loopR_step gSeg11_7 grstep_11_8

set_option maxRecDepth 16384 in
theorem gSeg11_9 : addGapBin18.loopR g_10 11 1 gpref_11_9 g_10 = gr_11_9 :=
  gap_loopR_step gSeg11_8 grstep_11_9

set_option maxRecDepth 16384 in
theorem gSeg11_10 : addGapBin18.loopR g_10 11 1 gpref_11_10 g_10 = gr_11_10 :=
  gap_loopR_step gSeg11_9 grstep_11_10

set_option maxRecDepth 16384 in
theorem gSeg11_11 : addGapBin18.loopR g_10 11 1 gpref_11_11 g_10 = gr_11_11 :=
  gap_loopR_step gSeg11_10 grstep_11_11

set_option maxRecDepth 16384 in
theorem gSeg11_12 : addGapBin18.loopR g_10 11 1 gpref_11_12 g_10 = gr_11_12 :=
  gap_loopR_step gSeg11_11 grstep_11_12

set_option maxRecDepth 16384 in
theorem gSeg11_13 : addGapBin18.loopR g_10 11 1 gpref_11_13 g_10 = gr_11_13 :=
  gap_loopR_step gSeg11_12 grstep_11_13

set_option maxRecDepth 16384 in
theorem gSeg11_14 : addGapBin18.loopR g_10 11 1 gpref_11_14 g_10 = gr_11_14 :=
  gap_loopR_step gSeg11_13 grstep_11_14

set_option maxRecDepth 16384 in
theorem gSeg11_15 : addGapBin18.loopR g_10 11 1 gpref_11_15 g_10 = gr_11_15 :=
  gap_loopR_step gSeg11_14 grstep_11_15

set_option maxRecDepth 16384 in
theorem gSeg11_16 : addGapBin18.loopR g_10 11 1 gpref_11_16 g_10 = gr_11_16 :=
  gap_loopR_step gSeg11_15 grstep_11_16

set_option maxRecDepth 16384 in
theorem gSeg11_17 : addGapBin18.loopR g_10 11 1 gpref_11_17 g_10 = gr_11_17 :=
  gap_loopR_step gSeg11_16 grstep_11_17

set_option maxRecDepth 16384 in
theorem gSeg11_18 : addGapBin18.loopR g_10 11 1 gpref_11_18 g_10 = gr_11_18 :=
  gap_loopR_step gSeg11_17 grstep_11_18

set_option maxRecDepth 16384 in
theorem gSeg11_19 : addGapBin18.loopR g_10 11 1 gpref_11_19 g_10 = gr_11_19 :=
  gap_loopR_step gSeg11_18 grstep_11_19

set_option maxRecDepth 16384 in
theorem gSeg11_20 : addGapBin18.loopR g_10 11 1 gpref_11_20 g_10 = gr_11_20 :=
  gap_loopR_step gSeg11_19 grstep_11_20

set_option maxRecDepth 16384 in
theorem gSeg11_21 : addGapBin18.loopR g_10 11 1 gpref_11_21 g_10 = gr_11_21 :=
  gap_loopR_step gSeg11_20 grstep_11_21

set_option maxRecDepth 16384 in
theorem gSeg11_22 : addGapBin18.loopR g_10 11 1 gpref_11_22 g_10 = gr_11_22 :=
  gap_loopR_step gSeg11_21 grstep_11_22

set_option maxRecDepth 16384 in
theorem gSeg11_23 : addGapBin18.loopR g_10 11 1 gpref_11_23 g_10 = gr_11_23 :=
  gap_loopR_step gSeg11_22 grstep_11_23

set_option maxRecDepth 16384 in
theorem gSeg11_24 : addGapBin18.loopR g_10 11 1 gpref_11_24 g_10 = gr_11_24 :=
  gap_loopR_step gSeg11_23 grstep_11_24

set_option maxRecDepth 16384 in
theorem gSeg11_25 : addGapBin18.loopR g_10 11 1 gpref_11_25 g_10 = gr_11_25 :=
  gap_loopR_step gSeg11_24 grstep_11_25

set_option maxRecDepth 16384 in
theorem gSeg11_26 : addGapBin18.loopR g_10 11 1 gpref_11_26 g_10 = gr_11_26 :=
  gap_loopR_step gSeg11_25 grstep_11_26

set_option maxRecDepth 16384 in
theorem gSeg11_27 : addGapBin18.loopR g_10 11 1 gpref_11_27 g_10 = gr_11_27 :=
  gap_loopR_step gSeg11_26 grstep_11_27

set_option maxRecDepth 16384 in
theorem gSeg11_28 : addGapBin18.loopR g_10 11 1 gpref_11_28 g_10 = gr_11_28 :=
  gap_loopR_step gSeg11_27 grstep_11_28

set_option maxRecDepth 16384 in
theorem gSeg11_29 : addGapBin18.loopR g_10 11 1 gpref_11_29 g_10 = gr_11_29 :=
  gap_loopR_step gSeg11_28 grstep_11_29

set_option maxRecDepth 16384 in
theorem gSeg11_30 : addGapBin18.loopR g_10 11 1 gpref_11_30 g_10 = gr_11_30 :=
  gap_loopR_step gSeg11_29 grstep_11_30

set_option maxRecDepth 16384 in
theorem gSeg11_31 : addGapBin18.loopR g_10 11 1 gpref_11_31 g_10 = gr_11_31 :=
  gap_loopR_step gSeg11_30 grstep_11_31

set_option maxRecDepth 16384 in
theorem gSeg11_32 : addGapBin18.loopR g_10 11 1 gpref_11_32 g_10 = gr_11_32 :=
  gap_loopR_step gSeg11_31 grstep_11_32

set_option maxRecDepth 16384 in
theorem gSeg11_33 : addGapBin18.loopR g_10 11 1 gpref_11_33 g_10 = gr_11_33 :=
  gap_loopR_step gSeg11_32 grstep_11_33

set_option maxRecDepth 16384 in
theorem gSeg11_34 : addGapBin18.loopR g_10 11 1 gpref_11_34 g_10 = gr_11_34 :=
  gap_loopR_step gSeg11_33 grstep_11_34

set_option maxRecDepth 16384 in
theorem gSeg11_35 : addGapBin18.loopR g_10 11 1 gpref_11_35 g_10 = gr_11_35 :=
  gap_loopR_step gSeg11_34 grstep_11_35

set_option maxRecDepth 16384 in
theorem gSeg11_36 : addGapBin18.loopR g_10 11 1 gpref_11_36 g_10 = gr_11_36 :=
  gap_loopR_step gSeg11_35 grstep_11_36

set_option maxRecDepth 16384 in
theorem gSeg11_37 : addGapBin18.loopR g_10 11 1 gpref_11_37 g_10 = gr_11_37 :=
  gap_loopR_step gSeg11_36 grstep_11_37

set_option maxRecDepth 16384 in
theorem gSeg11_38 : addGapBin18.loopR g_10 11 1 gpref_11_38 g_10 = gr_11_38 :=
  gap_loopR_step gSeg11_37 grstep_11_38

set_option maxRecDepth 16384 in
theorem gSeg11_39 : addGapBin18.loopR g_10 11 1 gpref_11_39 g_10 = gr_11_39 :=
  gap_loopR_step gSeg11_38 grstep_11_39

set_option maxRecDepth 16384 in
theorem gSeg11_40 : addGapBin18.loopR g_10 11 1 gpref_11_40 g_10 = gr_11_40 :=
  gap_loopR_step gSeg11_39 grstep_11_40

set_option maxRecDepth 16384 in
theorem g11 : runGapDp18 (bins18For 1) 11 1962 = g_11 :=
  runGapDp18_oneBin_of_loopR g10 gnonempty_11 gactive_11 gsurv_11 gcoeffs_11 gSeg11_40 gfin_11

set_option maxRecDepth 16384 in
theorem gSeg12_0 : addGapBin18.loopR g_11 12 1 gpref_12_0 g_11 = gr_12_0 :=
  grstep_12_0

set_option maxRecDepth 16384 in
theorem gSeg12_1 : addGapBin18.loopR g_11 12 1 gpref_12_1 g_11 = gr_12_1 :=
  gap_loopR_step gSeg12_0 grstep_12_1

set_option maxRecDepth 16384 in
theorem gSeg12_2 : addGapBin18.loopR g_11 12 1 gpref_12_2 g_11 = gr_12_2 :=
  gap_loopR_step gSeg12_1 grstep_12_2

set_option maxRecDepth 16384 in
theorem gSeg12_3 : addGapBin18.loopR g_11 12 1 gpref_12_3 g_11 = gr_12_3 :=
  gap_loopR_step gSeg12_2 grstep_12_3

set_option maxRecDepth 16384 in
theorem gSeg12_4 : addGapBin18.loopR g_11 12 1 gpref_12_4 g_11 = gr_12_4 :=
  gap_loopR_step gSeg12_3 grstep_12_4

set_option maxRecDepth 16384 in
theorem gSeg12_5 : addGapBin18.loopR g_11 12 1 gpref_12_5 g_11 = gr_12_5 :=
  gap_loopR_step gSeg12_4 grstep_12_5

set_option maxRecDepth 16384 in
theorem gSeg12_6 : addGapBin18.loopR g_11 12 1 gpref_12_6 g_11 = gr_12_6 :=
  gap_loopR_step gSeg12_5 grstep_12_6

set_option maxRecDepth 16384 in
theorem gSeg12_7 : addGapBin18.loopR g_11 12 1 gpref_12_7 g_11 = gr_12_7 :=
  gap_loopR_step gSeg12_6 grstep_12_7

set_option maxRecDepth 16384 in
theorem gSeg12_8 : addGapBin18.loopR g_11 12 1 gpref_12_8 g_11 = gr_12_8 :=
  gap_loopR_step gSeg12_7 grstep_12_8

set_option maxRecDepth 16384 in
theorem gSeg12_9 : addGapBin18.loopR g_11 12 1 gpref_12_9 g_11 = gr_12_9 :=
  gap_loopR_step gSeg12_8 grstep_12_9

set_option maxRecDepth 16384 in
theorem gSeg12_10 : addGapBin18.loopR g_11 12 1 gpref_12_10 g_11 = gr_12_10 :=
  gap_loopR_step gSeg12_9 grstep_12_10

set_option maxRecDepth 16384 in
theorem gSeg12_11 : addGapBin18.loopR g_11 12 1 gpref_12_11 g_11 = gr_12_11 :=
  gap_loopR_step gSeg12_10 grstep_12_11

set_option maxRecDepth 16384 in
theorem gSeg12_12 : addGapBin18.loopR g_11 12 1 gpref_12_12 g_11 = gr_12_12 :=
  gap_loopR_step gSeg12_11 grstep_12_12

set_option maxRecDepth 16384 in
theorem gSeg12_13 : addGapBin18.loopR g_11 12 1 gpref_12_13 g_11 = gr_12_13 :=
  gap_loopR_step gSeg12_12 grstep_12_13

set_option maxRecDepth 16384 in
theorem gSeg12_14 : addGapBin18.loopR g_11 12 1 gpref_12_14 g_11 = gr_12_14 :=
  gap_loopR_step gSeg12_13 grstep_12_14

set_option maxRecDepth 16384 in
theorem gSeg12_15 : addGapBin18.loopR g_11 12 1 gpref_12_15 g_11 = gr_12_15 :=
  gap_loopR_step gSeg12_14 grstep_12_15

set_option maxRecDepth 16384 in
theorem gSeg12_16 : addGapBin18.loopR g_11 12 1 gpref_12_16 g_11 = gr_12_16 :=
  gap_loopR_step gSeg12_15 grstep_12_16

set_option maxRecDepth 16384 in
theorem gSeg12_17 : addGapBin18.loopR g_11 12 1 gpref_12_17 g_11 = gr_12_17 :=
  gap_loopR_step gSeg12_16 grstep_12_17

set_option maxRecDepth 16384 in
theorem gSeg12_18 : addGapBin18.loopR g_11 12 1 gpref_12_18 g_11 = gr_12_18 :=
  gap_loopR_step gSeg12_17 grstep_12_18

set_option maxRecDepth 16384 in
theorem gSeg12_19 : addGapBin18.loopR g_11 12 1 gpref_12_19 g_11 = gr_12_19 :=
  gap_loopR_step gSeg12_18 grstep_12_19

set_option maxRecDepth 16384 in
theorem gSeg12_20 : addGapBin18.loopR g_11 12 1 gpref_12_20 g_11 = gr_12_20 :=
  gap_loopR_step gSeg12_19 grstep_12_20

set_option maxRecDepth 16384 in
theorem gSeg12_21 : addGapBin18.loopR g_11 12 1 gpref_12_21 g_11 = gr_12_21 :=
  gap_loopR_step gSeg12_20 grstep_12_21

set_option maxRecDepth 16384 in
theorem gSeg12_22 : addGapBin18.loopR g_11 12 1 gpref_12_22 g_11 = gr_12_22 :=
  gap_loopR_step gSeg12_21 grstep_12_22

set_option maxRecDepth 16384 in
theorem gSeg12_23 : addGapBin18.loopR g_11 12 1 gpref_12_23 g_11 = gr_12_23 :=
  gap_loopR_step gSeg12_22 grstep_12_23

set_option maxRecDepth 16384 in
theorem gSeg12_24 : addGapBin18.loopR g_11 12 1 gpref_12_24 g_11 = gr_12_24 :=
  gap_loopR_step gSeg12_23 grstep_12_24

set_option maxRecDepth 16384 in
theorem gSeg12_25 : addGapBin18.loopR g_11 12 1 gpref_12_25 g_11 = gr_12_25 :=
  gap_loopR_step gSeg12_24 grstep_12_25

set_option maxRecDepth 16384 in
theorem gSeg12_26 : addGapBin18.loopR g_11 12 1 gpref_12_26 g_11 = gr_12_26 :=
  gap_loopR_step gSeg12_25 grstep_12_26

set_option maxRecDepth 16384 in
theorem gSeg12_27 : addGapBin18.loopR g_11 12 1 gpref_12_27 g_11 = gr_12_27 :=
  gap_loopR_step gSeg12_26 grstep_12_27

set_option maxRecDepth 16384 in
theorem gSeg12_28 : addGapBin18.loopR g_11 12 1 gpref_12_28 g_11 = gr_12_28 :=
  gap_loopR_step gSeg12_27 grstep_12_28

set_option maxRecDepth 16384 in
theorem gSeg12_29 : addGapBin18.loopR g_11 12 1 gpref_12_29 g_11 = gr_12_29 :=
  gap_loopR_step gSeg12_28 grstep_12_29

set_option maxRecDepth 16384 in
theorem gSeg12_30 : addGapBin18.loopR g_11 12 1 gpref_12_30 g_11 = gr_12_30 :=
  gap_loopR_step gSeg12_29 grstep_12_30

set_option maxRecDepth 16384 in
theorem gSeg12_31 : addGapBin18.loopR g_11 12 1 gpref_12_31 g_11 = gr_12_31 :=
  gap_loopR_step gSeg12_30 grstep_12_31

set_option maxRecDepth 16384 in
theorem gSeg12_32 : addGapBin18.loopR g_11 12 1 gpref_12_32 g_11 = gr_12_32 :=
  gap_loopR_step gSeg12_31 grstep_12_32

set_option maxRecDepth 16384 in
theorem gSeg12_33 : addGapBin18.loopR g_11 12 1 gpref_12_33 g_11 = gr_12_33 :=
  gap_loopR_step gSeg12_32 grstep_12_33

set_option maxRecDepth 16384 in
theorem gSeg12_34 : addGapBin18.loopR g_11 12 1 gpref_12_34 g_11 = gr_12_34 :=
  gap_loopR_step gSeg12_33 grstep_12_34

set_option maxRecDepth 16384 in
theorem gSeg12_35 : addGapBin18.loopR g_11 12 1 gpref_12_35 g_11 = gr_12_35 :=
  gap_loopR_step gSeg12_34 grstep_12_35

set_option maxRecDepth 16384 in
theorem gSeg12_36 : addGapBin18.loopR g_11 12 1 gpref_12_36 g_11 = gr_12_36 :=
  gap_loopR_step gSeg12_35 grstep_12_36

set_option maxRecDepth 16384 in
theorem g12 : runGapDp18 (bins18For 1) 12 1962 = g_12 :=
  runGapDp18_oneBin_of_loopR g11 gnonempty_12 gactive_12 gsurv_12 gcoeffs_12 gSeg12_36 gfin_12

set_option maxRecDepth 16384 in
theorem gSeg13_0 : addGapBin18.loopR g_12 13 1 gpref_13_0 g_12 = gr_13_0 :=
  grstep_13_0

set_option maxRecDepth 16384 in
theorem gSeg13_1 : addGapBin18.loopR g_12 13 1 gpref_13_1 g_12 = gr_13_1 :=
  gap_loopR_step gSeg13_0 grstep_13_1

set_option maxRecDepth 16384 in
theorem gSeg13_2 : addGapBin18.loopR g_12 13 1 gpref_13_2 g_12 = gr_13_2 :=
  gap_loopR_step gSeg13_1 grstep_13_2

set_option maxRecDepth 16384 in
theorem gSeg13_3 : addGapBin18.loopR g_12 13 1 gpref_13_3 g_12 = gr_13_3 :=
  gap_loopR_step gSeg13_2 grstep_13_3

set_option maxRecDepth 16384 in
theorem gSeg13_4 : addGapBin18.loopR g_12 13 1 gpref_13_4 g_12 = gr_13_4 :=
  gap_loopR_step gSeg13_3 grstep_13_4

set_option maxRecDepth 16384 in
theorem gSeg13_5 : addGapBin18.loopR g_12 13 1 gpref_13_5 g_12 = gr_13_5 :=
  gap_loopR_step gSeg13_4 grstep_13_5

set_option maxRecDepth 16384 in
theorem gSeg13_6 : addGapBin18.loopR g_12 13 1 gpref_13_6 g_12 = gr_13_6 :=
  gap_loopR_step gSeg13_5 grstep_13_6

set_option maxRecDepth 16384 in
theorem gSeg13_7 : addGapBin18.loopR g_12 13 1 gpref_13_7 g_12 = gr_13_7 :=
  gap_loopR_step gSeg13_6 grstep_13_7

set_option maxRecDepth 16384 in
theorem gSeg13_8 : addGapBin18.loopR g_12 13 1 gpref_13_8 g_12 = gr_13_8 :=
  gap_loopR_step gSeg13_7 grstep_13_8

set_option maxRecDepth 16384 in
theorem gSeg13_9 : addGapBin18.loopR g_12 13 1 gpref_13_9 g_12 = gr_13_9 :=
  gap_loopR_step gSeg13_8 grstep_13_9

set_option maxRecDepth 16384 in
theorem gSeg13_10 : addGapBin18.loopR g_12 13 1 gpref_13_10 g_12 = gr_13_10 :=
  gap_loopR_step gSeg13_9 grstep_13_10

set_option maxRecDepth 16384 in
theorem gSeg13_11 : addGapBin18.loopR g_12 13 1 gpref_13_11 g_12 = gr_13_11 :=
  gap_loopR_step gSeg13_10 grstep_13_11

set_option maxRecDepth 16384 in
theorem gSeg13_12 : addGapBin18.loopR g_12 13 1 gpref_13_12 g_12 = gr_13_12 :=
  gap_loopR_step gSeg13_11 grstep_13_12

set_option maxRecDepth 16384 in
theorem gSeg13_13 : addGapBin18.loopR g_12 13 1 gpref_13_13 g_12 = gr_13_13 :=
  gap_loopR_step gSeg13_12 grstep_13_13

set_option maxRecDepth 16384 in
theorem gSeg13_14 : addGapBin18.loopR g_12 13 1 gpref_13_14 g_12 = gr_13_14 :=
  gap_loopR_step gSeg13_13 grstep_13_14

set_option maxRecDepth 16384 in
theorem gSeg13_15 : addGapBin18.loopR g_12 13 1 gpref_13_15 g_12 = gr_13_15 :=
  gap_loopR_step gSeg13_14 grstep_13_15

set_option maxRecDepth 16384 in
theorem gSeg13_16 : addGapBin18.loopR g_12 13 1 gpref_13_16 g_12 = gr_13_16 :=
  gap_loopR_step gSeg13_15 grstep_13_16

set_option maxRecDepth 16384 in
theorem gSeg13_17 : addGapBin18.loopR g_12 13 1 gpref_13_17 g_12 = gr_13_17 :=
  gap_loopR_step gSeg13_16 grstep_13_17

set_option maxRecDepth 16384 in
theorem gSeg13_18 : addGapBin18.loopR g_12 13 1 gpref_13_18 g_12 = gr_13_18 :=
  gap_loopR_step gSeg13_17 grstep_13_18

set_option maxRecDepth 16384 in
theorem gSeg13_19 : addGapBin18.loopR g_12 13 1 gpref_13_19 g_12 = gr_13_19 :=
  gap_loopR_step gSeg13_18 grstep_13_19

set_option maxRecDepth 16384 in
theorem gSeg13_20 : addGapBin18.loopR g_12 13 1 gpref_13_20 g_12 = gr_13_20 :=
  gap_loopR_step gSeg13_19 grstep_13_20

set_option maxRecDepth 16384 in
theorem gSeg13_21 : addGapBin18.loopR g_12 13 1 gpref_13_21 g_12 = gr_13_21 :=
  gap_loopR_step gSeg13_20 grstep_13_21

set_option maxRecDepth 16384 in
theorem gSeg13_22 : addGapBin18.loopR g_12 13 1 gpref_13_22 g_12 = gr_13_22 :=
  gap_loopR_step gSeg13_21 grstep_13_22

set_option maxRecDepth 16384 in
theorem gSeg13_23 : addGapBin18.loopR g_12 13 1 gpref_13_23 g_12 = gr_13_23 :=
  gap_loopR_step gSeg13_22 grstep_13_23

set_option maxRecDepth 16384 in
theorem gSeg13_24 : addGapBin18.loopR g_12 13 1 gpref_13_24 g_12 = gr_13_24 :=
  gap_loopR_step gSeg13_23 grstep_13_24

set_option maxRecDepth 16384 in
theorem gSeg13_25 : addGapBin18.loopR g_12 13 1 gpref_13_25 g_12 = gr_13_25 :=
  gap_loopR_step gSeg13_24 grstep_13_25

set_option maxRecDepth 16384 in
theorem gSeg13_26 : addGapBin18.loopR g_12 13 1 gpref_13_26 g_12 = gr_13_26 :=
  gap_loopR_step gSeg13_25 grstep_13_26

set_option maxRecDepth 16384 in
theorem gSeg13_27 : addGapBin18.loopR g_12 13 1 gpref_13_27 g_12 = gr_13_27 :=
  gap_loopR_step gSeg13_26 grstep_13_27

set_option maxRecDepth 16384 in
theorem gSeg13_28 : addGapBin18.loopR g_12 13 1 gpref_13_28 g_12 = gr_13_28 :=
  gap_loopR_step gSeg13_27 grstep_13_28

set_option maxRecDepth 16384 in
theorem gSeg13_29 : addGapBin18.loopR g_12 13 1 gpref_13_29 g_12 = gr_13_29 :=
  gap_loopR_step gSeg13_28 grstep_13_29

set_option maxRecDepth 16384 in
theorem gSeg13_30 : addGapBin18.loopR g_12 13 1 gpref_13_30 g_12 = gr_13_30 :=
  gap_loopR_step gSeg13_29 grstep_13_30

set_option maxRecDepth 16384 in
theorem gSeg13_31 : addGapBin18.loopR g_12 13 1 gpref_13_31 g_12 = gr_13_31 :=
  gap_loopR_step gSeg13_30 grstep_13_31

set_option maxRecDepth 16384 in
theorem gSeg13_32 : addGapBin18.loopR g_12 13 1 gpref_13_32 g_12 = gr_13_32 :=
  gap_loopR_step gSeg13_31 grstep_13_32

set_option maxRecDepth 16384 in
theorem gSeg13_33 : addGapBin18.loopR g_12 13 1 gpref_13_33 g_12 = gr_13_33 :=
  gap_loopR_step gSeg13_32 grstep_13_33

set_option maxRecDepth 16384 in
theorem g13 : runGapDp18 (bins18For 1) 13 1962 = g_13 :=
  runGapDp18_oneBin_of_loopR g12 gnonempty_13 gactive_13 gsurv_13 gcoeffs_13 gSeg13_33 gfin_13

set_option maxRecDepth 16384 in
theorem gSeg14_0 : addGapBin18.loopR g_13 14 1 gpref_14_0 g_13 = gr_14_0 :=
  grstep_14_0

set_option maxRecDepth 16384 in
theorem gSeg14_1 : addGapBin18.loopR g_13 14 1 gpref_14_1 g_13 = gr_14_1 :=
  gap_loopR_step gSeg14_0 grstep_14_1

set_option maxRecDepth 16384 in
theorem gSeg14_2 : addGapBin18.loopR g_13 14 1 gpref_14_2 g_13 = gr_14_2 :=
  gap_loopR_step gSeg14_1 grstep_14_2

set_option maxRecDepth 16384 in
theorem gSeg14_3 : addGapBin18.loopR g_13 14 1 gpref_14_3 g_13 = gr_14_3 :=
  gap_loopR_step gSeg14_2 grstep_14_3

set_option maxRecDepth 16384 in
theorem gSeg14_4 : addGapBin18.loopR g_13 14 1 gpref_14_4 g_13 = gr_14_4 :=
  gap_loopR_step gSeg14_3 grstep_14_4

set_option maxRecDepth 16384 in
theorem gSeg14_5 : addGapBin18.loopR g_13 14 1 gpref_14_5 g_13 = gr_14_5 :=
  gap_loopR_step gSeg14_4 grstep_14_5

set_option maxRecDepth 16384 in
theorem gSeg14_6 : addGapBin18.loopR g_13 14 1 gpref_14_6 g_13 = gr_14_6 :=
  gap_loopR_step gSeg14_5 grstep_14_6

set_option maxRecDepth 16384 in
theorem gSeg14_7 : addGapBin18.loopR g_13 14 1 gpref_14_7 g_13 = gr_14_7 :=
  gap_loopR_step gSeg14_6 grstep_14_7

set_option maxRecDepth 16384 in
theorem gSeg14_8 : addGapBin18.loopR g_13 14 1 gpref_14_8 g_13 = gr_14_8 :=
  gap_loopR_step gSeg14_7 grstep_14_8

set_option maxRecDepth 16384 in
theorem gSeg14_9 : addGapBin18.loopR g_13 14 1 gpref_14_9 g_13 = gr_14_9 :=
  gap_loopR_step gSeg14_8 grstep_14_9

set_option maxRecDepth 16384 in
theorem gSeg14_10 : addGapBin18.loopR g_13 14 1 gpref_14_10 g_13 = gr_14_10 :=
  gap_loopR_step gSeg14_9 grstep_14_10

set_option maxRecDepth 16384 in
theorem gSeg14_11 : addGapBin18.loopR g_13 14 1 gpref_14_11 g_13 = gr_14_11 :=
  gap_loopR_step gSeg14_10 grstep_14_11

set_option maxRecDepth 16384 in
theorem gSeg14_12 : addGapBin18.loopR g_13 14 1 gpref_14_12 g_13 = gr_14_12 :=
  gap_loopR_step gSeg14_11 grstep_14_12

set_option maxRecDepth 16384 in
theorem gSeg14_13 : addGapBin18.loopR g_13 14 1 gpref_14_13 g_13 = gr_14_13 :=
  gap_loopR_step gSeg14_12 grstep_14_13

set_option maxRecDepth 16384 in
theorem gSeg14_14 : addGapBin18.loopR g_13 14 1 gpref_14_14 g_13 = gr_14_14 :=
  gap_loopR_step gSeg14_13 grstep_14_14

set_option maxRecDepth 16384 in
theorem gSeg14_15 : addGapBin18.loopR g_13 14 1 gpref_14_15 g_13 = gr_14_15 :=
  gap_loopR_step gSeg14_14 grstep_14_15

set_option maxRecDepth 16384 in
theorem gSeg14_16 : addGapBin18.loopR g_13 14 1 gpref_14_16 g_13 = gr_14_16 :=
  gap_loopR_step gSeg14_15 grstep_14_16

set_option maxRecDepth 16384 in
theorem gSeg14_17 : addGapBin18.loopR g_13 14 1 gpref_14_17 g_13 = gr_14_17 :=
  gap_loopR_step gSeg14_16 grstep_14_17

set_option maxRecDepth 16384 in
theorem gSeg14_18 : addGapBin18.loopR g_13 14 1 gpref_14_18 g_13 = gr_14_18 :=
  gap_loopR_step gSeg14_17 grstep_14_18

set_option maxRecDepth 16384 in
theorem gSeg14_19 : addGapBin18.loopR g_13 14 1 gpref_14_19 g_13 = gr_14_19 :=
  gap_loopR_step gSeg14_18 grstep_14_19

set_option maxRecDepth 16384 in
theorem gSeg14_20 : addGapBin18.loopR g_13 14 1 gpref_14_20 g_13 = gr_14_20 :=
  gap_loopR_step gSeg14_19 grstep_14_20

set_option maxRecDepth 16384 in
theorem gSeg14_21 : addGapBin18.loopR g_13 14 1 gpref_14_21 g_13 = gr_14_21 :=
  gap_loopR_step gSeg14_20 grstep_14_21

end K2Combined.High
end BuchstabSwitchingK2.FiniteSlabs
