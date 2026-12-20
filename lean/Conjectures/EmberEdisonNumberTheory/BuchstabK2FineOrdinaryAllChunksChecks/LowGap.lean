import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps002.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps003.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps004.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps005.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps006.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps007.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps008.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps009.Archive

namespace BuchstabSwitchingK2.FiniteSlabs
namespace K2Combined.Low
open TrajT1Lo

set_option maxRecDepth 16384 in
theorem g0 : runGapDp18 (bins18For 1) 0 919 = g_0 :=
  rfl

set_option maxRecDepth 16384 in
theorem g2 : runGapDp18 (bins18For 1) 2 919 = g_2 :=
  runGapDp18_step (by decide) g0 gstep_2

set_option maxRecDepth 16384 in
theorem g3 : runGapDp18 (bins18For 1) 3 919 = g_3 :=
  runGapDp18_step (by decide) g2 gstep_3

set_option maxRecDepth 16384 in
theorem gSeg4_0 : addGapBin18.loopR g_3 4 1 gpref_4_0 g_3 = gr_4_0 :=
  grstep_4_0

set_option maxRecDepth 16384 in
theorem gSeg4_1 : addGapBin18.loopR g_3 4 1 gpref_4_1 g_3 = gr_4_1 :=
  gap_loopR_step gSeg4_0 grstep_4_1

set_option maxRecDepth 16384 in
theorem g4 : runGapDp18 (bins18For 1) 4 919 = g_4 :=
  runGapDp18_oneBin_of_loopR g3 gnonempty_4 gactive_4 gsurv_4 gcoeffs_4 gSeg4_1 gfin_4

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
theorem g5 : runGapDp18 (bins18For 1) 5 919 = g_5 :=
  runGapDp18_oneBin_of_loopR g4 gnonempty_5 gactive_5 gsurv_5 gcoeffs_5 gSeg5_3 gfin_5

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
theorem g6 : runGapDp18 (bins18For 1) 6 919 = g_6 :=
  runGapDp18_oneBin_of_loopR g5 gnonempty_6 gactive_6 gsurv_6 gcoeffs_6 gSeg6_7 gfin_6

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
theorem g7 : runGapDp18 (bins18For 1) 7 919 = g_7 :=
  runGapDp18_oneBin_of_loopR g6 gnonempty_7 gactive_7 gsurv_7 gcoeffs_7 gSeg7_12 gfin_7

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
theorem g8 : runGapDp18 (bins18For 1) 8 919 = g_8 :=
  runGapDp18_oneBin_of_loopR g7 gnonempty_8 gactive_8 gsurv_8 gcoeffs_8 gSeg8_10 gfin_8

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
theorem g9 : runGapDp18 (bins18For 1) 9 919 = g_9 :=
  runGapDp18_oneBin_of_loopR g8 gnonempty_9 gactive_9 gsurv_9 gcoeffs_9 gSeg9_9 gfin_9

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
theorem g10 : runGapDp18 (bins18For 1) 10 919 = g_10 :=
  runGapDp18_oneBin_of_loopR g9 gnonempty_10 gactive_10 gsurv_10 gcoeffs_10 gSeg10_8 gfin_10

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
theorem g11 : runGapDp18 (bins18For 1) 11 919 = g_11 :=
  runGapDp18_oneBin_of_loopR g10 gnonempty_11 gactive_11 gsurv_11 gcoeffs_11 gSeg11_7 gfin_11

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
theorem g12 : runGapDp18 (bins18For 1) 12 919 = g_12 :=
  runGapDp18_oneBin_of_loopR g11 gnonempty_12 gactive_12 gsurv_12 gcoeffs_12 gSeg12_7 gfin_12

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
theorem g13 : runGapDp18 (bins18For 1) 13 919 = g_13 :=
  runGapDp18_oneBin_of_loopR g12 gnonempty_13 gactive_13 gsurv_13 gcoeffs_13 gSeg13_6 gfin_13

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
theorem g14 : runGapDp18 (bins18For 1) 14 919 = g_14 :=
  runGapDp18_oneBin_of_loopR g13 gnonempty_14 gactive_14 gsurv_14 gcoeffs_14 gSeg14_5 gfin_14

set_option maxRecDepth 16384 in
theorem gSeg15_0 : addGapBin18.loopR g_14 15 1 gpref_15_0 g_14 = gr_15_0 :=
  grstep_15_0

set_option maxRecDepth 16384 in
theorem gSeg15_1 : addGapBin18.loopR g_14 15 1 gpref_15_1 g_14 = gr_15_1 :=
  gap_loopR_step gSeg15_0 grstep_15_1

set_option maxRecDepth 16384 in
theorem gSeg15_2 : addGapBin18.loopR g_14 15 1 gpref_15_2 g_14 = gr_15_2 :=
  gap_loopR_step gSeg15_1 grstep_15_2

set_option maxRecDepth 16384 in
theorem gSeg15_3 : addGapBin18.loopR g_14 15 1 gpref_15_3 g_14 = gr_15_3 :=
  gap_loopR_step gSeg15_2 grstep_15_3

set_option maxRecDepth 16384 in
theorem gSeg15_4 : addGapBin18.loopR g_14 15 1 gpref_15_4 g_14 = gr_15_4 :=
  gap_loopR_step gSeg15_3 grstep_15_4

set_option maxRecDepth 16384 in
theorem gSeg15_5 : addGapBin18.loopR g_14 15 1 gpref_15_5 g_14 = gr_15_5 :=
  gap_loopR_step gSeg15_4 grstep_15_5

set_option maxRecDepth 16384 in
theorem g15 : runGapDp18 (bins18For 1) 15 919 = g_15 :=
  runGapDp18_oneBin_of_loopR g14 gnonempty_15 gactive_15 gsurv_15 gcoeffs_15 gSeg15_5 gfin_15

set_option maxRecDepth 16384 in
theorem gSeg16_0 : addGapBin18.loopR g_15 16 1 gpref_16_0 g_15 = gr_16_0 :=
  grstep_16_0

set_option maxRecDepth 16384 in
theorem gSeg16_1 : addGapBin18.loopR g_15 16 1 gpref_16_1 g_15 = gr_16_1 :=
  gap_loopR_step gSeg16_0 grstep_16_1

set_option maxRecDepth 16384 in
theorem gSeg16_2 : addGapBin18.loopR g_15 16 1 gpref_16_2 g_15 = gr_16_2 :=
  gap_loopR_step gSeg16_1 grstep_16_2

set_option maxRecDepth 16384 in
theorem gSeg16_3 : addGapBin18.loopR g_15 16 1 gpref_16_3 g_15 = gr_16_3 :=
  gap_loopR_step gSeg16_2 grstep_16_3

set_option maxRecDepth 16384 in
theorem gSeg16_4 : addGapBin18.loopR g_15 16 1 gpref_16_4 g_15 = gr_16_4 :=
  gap_loopR_step gSeg16_3 grstep_16_4

set_option maxRecDepth 16384 in
theorem gSeg16_5 : addGapBin18.loopR g_15 16 1 gpref_16_5 g_15 = gr_16_5 :=
  gap_loopR_step gSeg16_4 grstep_16_5

set_option maxRecDepth 16384 in
theorem g16 : runGapDp18 (bins18For 1) 16 919 = g_16 :=
  runGapDp18_oneBin_of_loopR g15 gnonempty_16 gactive_16 gsurv_16 gcoeffs_16 gSeg16_5 gfin_16

set_option maxRecDepth 16384 in
theorem gSeg17_0 : addGapBin18.loopR g_16 17 1 gpref_17_0 g_16 = gr_17_0 :=
  grstep_17_0

set_option maxRecDepth 16384 in
theorem gSeg17_1 : addGapBin18.loopR g_16 17 1 gpref_17_1 g_16 = gr_17_1 :=
  gap_loopR_step gSeg17_0 grstep_17_1

set_option maxRecDepth 16384 in
theorem gSeg17_2 : addGapBin18.loopR g_16 17 1 gpref_17_2 g_16 = gr_17_2 :=
  gap_loopR_step gSeg17_1 grstep_17_2

set_option maxRecDepth 16384 in
theorem gSeg17_3 : addGapBin18.loopR g_16 17 1 gpref_17_3 g_16 = gr_17_3 :=
  gap_loopR_step gSeg17_2 grstep_17_3

set_option maxRecDepth 16384 in
theorem gSeg17_4 : addGapBin18.loopR g_16 17 1 gpref_17_4 g_16 = gr_17_4 :=
  gap_loopR_step gSeg17_3 grstep_17_4

set_option maxRecDepth 16384 in
theorem g17 : runGapDp18 (bins18For 1) 17 919 = g_17 :=
  runGapDp18_oneBin_of_loopR g16 gnonempty_17 gactive_17 gsurv_17 gcoeffs_17 gSeg17_4 gfin_17

set_option maxRecDepth 16384 in
theorem gSeg18_0 : addGapBin18.loopR g_17 18 1 gpref_18_0 g_17 = gr_18_0 :=
  grstep_18_0

set_option maxRecDepth 16384 in
theorem gSeg18_1 : addGapBin18.loopR g_17 18 1 gpref_18_1 g_17 = gr_18_1 :=
  gap_loopR_step gSeg18_0 grstep_18_1

set_option maxRecDepth 16384 in
theorem gSeg18_2 : addGapBin18.loopR g_17 18 1 gpref_18_2 g_17 = gr_18_2 :=
  gap_loopR_step gSeg18_1 grstep_18_2

set_option maxRecDepth 16384 in
theorem gSeg18_3 : addGapBin18.loopR g_17 18 1 gpref_18_3 g_17 = gr_18_3 :=
  gap_loopR_step gSeg18_2 grstep_18_3

set_option maxRecDepth 16384 in
theorem gSeg18_4 : addGapBin18.loopR g_17 18 1 gpref_18_4 g_17 = gr_18_4 :=
  gap_loopR_step gSeg18_3 grstep_18_4

set_option maxRecDepth 16384 in
theorem g18 : runGapDp18 (bins18For 1) 18 919 = g_18 :=
  runGapDp18_oneBin_of_loopR g17 gnonempty_18 gactive_18 gsurv_18 gcoeffs_18 gSeg18_4 gfin_18

set_option maxRecDepth 16384 in
theorem gSeg19_0 : addGapBin18.loopR g_18 19 1 gpref_19_0 g_18 = gr_19_0 :=
  grstep_19_0

set_option maxRecDepth 16384 in
theorem gSeg19_1 : addGapBin18.loopR g_18 19 1 gpref_19_1 g_18 = gr_19_1 :=
  gap_loopR_step gSeg19_0 grstep_19_1

set_option maxRecDepth 16384 in
theorem gSeg19_2 : addGapBin18.loopR g_18 19 1 gpref_19_2 g_18 = gr_19_2 :=
  gap_loopR_step gSeg19_1 grstep_19_2

set_option maxRecDepth 16384 in
theorem gSeg19_3 : addGapBin18.loopR g_18 19 1 gpref_19_3 g_18 = gr_19_3 :=
  gap_loopR_step gSeg19_2 grstep_19_3

set_option maxRecDepth 16384 in
theorem gSeg19_4 : addGapBin18.loopR g_18 19 1 gpref_19_4 g_18 = gr_19_4 :=
  gap_loopR_step gSeg19_3 grstep_19_4

set_option maxRecDepth 16384 in
theorem g19 : runGapDp18 (bins18For 1) 19 919 = g_19 :=
  runGapDp18_oneBin_of_loopR g18 gnonempty_19 gactive_19 gsurv_19 gcoeffs_19 gSeg19_4 gfin_19

set_option maxRecDepth 16384 in
theorem gSeg20_0 : addGapBin18.loopR g_19 20 1 gpref_20_0 g_19 = gr_20_0 :=
  grstep_20_0

set_option maxRecDepth 16384 in
theorem gSeg20_1 : addGapBin18.loopR g_19 20 1 gpref_20_1 g_19 = gr_20_1 :=
  gap_loopR_step gSeg20_0 grstep_20_1

set_option maxRecDepth 16384 in
theorem gSeg20_2 : addGapBin18.loopR g_19 20 1 gpref_20_2 g_19 = gr_20_2 :=
  gap_loopR_step gSeg20_1 grstep_20_2

set_option maxRecDepth 16384 in
theorem gSeg20_3 : addGapBin18.loopR g_19 20 1 gpref_20_3 g_19 = gr_20_3 :=
  gap_loopR_step gSeg20_2 grstep_20_3

set_option maxRecDepth 16384 in
theorem g20 : runGapDp18 (bins18For 1) 20 919 = g_20 :=
  runGapDp18_oneBin_of_loopR g19 gnonempty_20 gactive_20 gsurv_20 gcoeffs_20 gSeg20_3 gfin_20

set_option maxRecDepth 16384 in
theorem gSeg21_0 : addGapBin18.loopR g_20 21 1 gpref_21_0 g_20 = gr_21_0 :=
  grstep_21_0

set_option maxRecDepth 16384 in
theorem gSeg21_1 : addGapBin18.loopR g_20 21 1 gpref_21_1 g_20 = gr_21_1 :=
  gap_loopR_step gSeg21_0 grstep_21_1

set_option maxRecDepth 16384 in
theorem gSeg21_2 : addGapBin18.loopR g_20 21 1 gpref_21_2 g_20 = gr_21_2 :=
  gap_loopR_step gSeg21_1 grstep_21_2

set_option maxRecDepth 16384 in
theorem gSeg21_3 : addGapBin18.loopR g_20 21 1 gpref_21_3 g_20 = gr_21_3 :=
  gap_loopR_step gSeg21_2 grstep_21_3

set_option maxRecDepth 16384 in
theorem g21 : runGapDp18 (bins18For 1) 21 919 = g_21 :=
  runGapDp18_oneBin_of_loopR g20 gnonempty_21 gactive_21 gsurv_21 gcoeffs_21 gSeg21_3 gfin_21

set_option maxRecDepth 16384 in
theorem gSeg22_0 : addGapBin18.loopR g_21 22 1 gpref_22_0 g_21 = gr_22_0 :=
  grstep_22_0

set_option maxRecDepth 16384 in
theorem gSeg22_1 : addGapBin18.loopR g_21 22 1 gpref_22_1 g_21 = gr_22_1 :=
  gap_loopR_step gSeg22_0 grstep_22_1

set_option maxRecDepth 16384 in
theorem gSeg22_2 : addGapBin18.loopR g_21 22 1 gpref_22_2 g_21 = gr_22_2 :=
  gap_loopR_step gSeg22_1 grstep_22_2

set_option maxRecDepth 16384 in
theorem gSeg22_3 : addGapBin18.loopR g_21 22 1 gpref_22_3 g_21 = gr_22_3 :=
  gap_loopR_step gSeg22_2 grstep_22_3

set_option maxRecDepth 16384 in
theorem g22 : runGapDp18 (bins18For 1) 22 919 = g_22 :=
  runGapDp18_oneBin_of_loopR g21 gnonempty_22 gactive_22 gsurv_22 gcoeffs_22 gSeg22_3 gfin_22

set_option maxRecDepth 16384 in
theorem gSeg23_0 : addGapBin18.loopR g_22 23 1 gpref_23_0 g_22 = gr_23_0 :=
  grstep_23_0

set_option maxRecDepth 16384 in
theorem gSeg23_1 : addGapBin18.loopR g_22 23 1 gpref_23_1 g_22 = gr_23_1 :=
  gap_loopR_step gSeg23_0 grstep_23_1

set_option maxRecDepth 16384 in
theorem gSeg23_2 : addGapBin18.loopR g_22 23 1 gpref_23_2 g_22 = gr_23_2 :=
  gap_loopR_step gSeg23_1 grstep_23_2

set_option maxRecDepth 16384 in
theorem gSeg23_3 : addGapBin18.loopR g_22 23 1 gpref_23_3 g_22 = gr_23_3 :=
  gap_loopR_step gSeg23_2 grstep_23_3

set_option maxRecDepth 16384 in
theorem g23 : runGapDp18 (bins18For 1) 23 919 = g_23 :=
  runGapDp18_oneBin_of_loopR g22 gnonempty_23 gactive_23 gsurv_23 gcoeffs_23 gSeg23_3 gfin_23

set_option maxRecDepth 16384 in
theorem gSeg24_0 : addGapBin18.loopR g_23 24 1 gpref_24_0 g_23 = gr_24_0 :=
  grstep_24_0

set_option maxRecDepth 16384 in
theorem gSeg24_1 : addGapBin18.loopR g_23 24 1 gpref_24_1 g_23 = gr_24_1 :=
  gap_loopR_step gSeg24_0 grstep_24_1

set_option maxRecDepth 16384 in
theorem gSeg24_2 : addGapBin18.loopR g_23 24 1 gpref_24_2 g_23 = gr_24_2 :=
  gap_loopR_step gSeg24_1 grstep_24_2

set_option maxRecDepth 16384 in
theorem gSeg24_3 : addGapBin18.loopR g_23 24 1 gpref_24_3 g_23 = gr_24_3 :=
  gap_loopR_step gSeg24_2 grstep_24_3

set_option maxRecDepth 16384 in
theorem g24 : runGapDp18 (bins18For 1) 24 919 = g_24 :=
  runGapDp18_oneBin_of_loopR g23 gnonempty_24 gactive_24 gsurv_24 gcoeffs_24 gSeg24_3 gfin_24

set_option maxRecDepth 16384 in
theorem gSeg25_0 : addGapBin18.loopR g_24 25 1 gpref_25_0 g_24 = gr_25_0 :=
  grstep_25_0

set_option maxRecDepth 16384 in
theorem gSeg25_1 : addGapBin18.loopR g_24 25 1 gpref_25_1 g_24 = gr_25_1 :=
  gap_loopR_step gSeg25_0 grstep_25_1

set_option maxRecDepth 16384 in
theorem gSeg25_2 : addGapBin18.loopR g_24 25 1 gpref_25_2 g_24 = gr_25_2 :=
  gap_loopR_step gSeg25_1 grstep_25_2

set_option maxRecDepth 16384 in
theorem gSeg25_3 : addGapBin18.loopR g_24 25 1 gpref_25_3 g_24 = gr_25_3 :=
  gap_loopR_step gSeg25_2 grstep_25_3

set_option maxRecDepth 16384 in
theorem g25 : runGapDp18 (bins18For 1) 25 919 = g_25 :=
  runGapDp18_oneBin_of_loopR g24 gnonempty_25 gactive_25 gsurv_25 gcoeffs_25 gSeg25_3 gfin_25

set_option maxRecDepth 16384 in
theorem gSeg26_0 : addGapBin18.loopR g_25 26 1 gpref_26_0 g_25 = gr_26_0 :=
  grstep_26_0

set_option maxRecDepth 16384 in
theorem gSeg26_1 : addGapBin18.loopR g_25 26 1 gpref_26_1 g_25 = gr_26_1 :=
  gap_loopR_step gSeg26_0 grstep_26_1

set_option maxRecDepth 16384 in
theorem gSeg26_2 : addGapBin18.loopR g_25 26 1 gpref_26_2 g_25 = gr_26_2 :=
  gap_loopR_step gSeg26_1 grstep_26_2

set_option maxRecDepth 16384 in
theorem g26 : runGapDp18 (bins18For 1) 26 919 = g_26 :=
  runGapDp18_oneBin_of_loopR g25 gnonempty_26 gactive_26 gsurv_26 gcoeffs_26 gSeg26_2 gfin_26

set_option maxRecDepth 16384 in
theorem gSeg27_0 : addGapBin18.loopR g_26 27 1 gpref_27_0 g_26 = gr_27_0 :=
  grstep_27_0

set_option maxRecDepth 16384 in
theorem gSeg27_1 : addGapBin18.loopR g_26 27 1 gpref_27_1 g_26 = gr_27_1 :=
  gap_loopR_step gSeg27_0 grstep_27_1

set_option maxRecDepth 16384 in
theorem gSeg27_2 : addGapBin18.loopR g_26 27 1 gpref_27_2 g_26 = gr_27_2 :=
  gap_loopR_step gSeg27_1 grstep_27_2

set_option maxRecDepth 16384 in
theorem g27 : runGapDp18 (bins18For 1) 27 919 = g_27 :=
  runGapDp18_oneBin_of_loopR g26 gnonempty_27 gactive_27 gsurv_27 gcoeffs_27 gSeg27_2 gfin_27

set_option maxRecDepth 16384 in
theorem gSeg28_0 : addGapBin18.loopR g_27 28 1 gpref_28_0 g_27 = gr_28_0 :=
  grstep_28_0

set_option maxRecDepth 16384 in
theorem gSeg28_1 : addGapBin18.loopR g_27 28 1 gpref_28_1 g_27 = gr_28_1 :=
  gap_loopR_step gSeg28_0 grstep_28_1

set_option maxRecDepth 16384 in
theorem gSeg28_2 : addGapBin18.loopR g_27 28 1 gpref_28_2 g_27 = gr_28_2 :=
  gap_loopR_step gSeg28_1 grstep_28_2

set_option maxRecDepth 16384 in
theorem g28 : runGapDp18 (bins18For 1) 28 919 = g_28 :=
  runGapDp18_oneBin_of_loopR g27 gnonempty_28 gactive_28 gsurv_28 gcoeffs_28 gSeg28_2 gfin_28

set_option maxRecDepth 16384 in
theorem gSeg29_0 : addGapBin18.loopR g_28 29 1 gpref_29_0 g_28 = gr_29_0 :=
  grstep_29_0

set_option maxRecDepth 16384 in
theorem gSeg29_1 : addGapBin18.loopR g_28 29 1 gpref_29_1 g_28 = gr_29_1 :=
  gap_loopR_step gSeg29_0 grstep_29_1

set_option maxRecDepth 16384 in
theorem gSeg29_2 : addGapBin18.loopR g_28 29 1 gpref_29_2 g_28 = gr_29_2 :=
  gap_loopR_step gSeg29_1 grstep_29_2

set_option maxRecDepth 16384 in
theorem g29 : runGapDp18 (bins18For 1) 29 919 = g_29 :=
  runGapDp18_oneBin_of_loopR g28 gnonempty_29 gactive_29 gsurv_29 gcoeffs_29 gSeg29_2 gfin_29

set_option maxRecDepth 16384 in
theorem gSeg30_0 : addGapBin18.loopR g_29 30 1 gpref_30_0 g_29 = gr_30_0 :=
  grstep_30_0

set_option maxRecDepth 16384 in
theorem gSeg30_1 : addGapBin18.loopR g_29 30 1 gpref_30_1 g_29 = gr_30_1 :=
  gap_loopR_step gSeg30_0 grstep_30_1

set_option maxRecDepth 16384 in
theorem gSeg30_2 : addGapBin18.loopR g_29 30 1 gpref_30_2 g_29 = gr_30_2 :=
  gap_loopR_step gSeg30_1 grstep_30_2

set_option maxRecDepth 16384 in
theorem g30 : runGapDp18 (bins18For 1) 30 919 = g_30 :=
  runGapDp18_oneBin_of_loopR g29 gnonempty_30 gactive_30 gsurv_30 gcoeffs_30 gSeg30_2 gfin_30

set_option maxRecDepth 16384 in
theorem gSeg31_0 : addGapBin18.loopR g_30 31 1 gpref_31_0 g_30 = gr_31_0 :=
  grstep_31_0

set_option maxRecDepth 16384 in
theorem gSeg31_1 : addGapBin18.loopR g_30 31 1 gpref_31_1 g_30 = gr_31_1 :=
  gap_loopR_step gSeg31_0 grstep_31_1

set_option maxRecDepth 16384 in
theorem gSeg31_2 : addGapBin18.loopR g_30 31 1 gpref_31_2 g_30 = gr_31_2 :=
  gap_loopR_step gSeg31_1 grstep_31_2

set_option maxRecDepth 16384 in
theorem g31 : runGapDp18 (bins18For 1) 31 919 = g_31 :=
  runGapDp18_oneBin_of_loopR g30 gnonempty_31 gactive_31 gsurv_31 gcoeffs_31 gSeg31_2 gfin_31

set_option maxRecDepth 16384 in
theorem gSeg32_0 : addGapBin18.loopR g_31 32 1 gpref_32_0 g_31 = gr_32_0 :=
  grstep_32_0

set_option maxRecDepth 16384 in
theorem gSeg32_1 : addGapBin18.loopR g_31 32 1 gpref_32_1 g_31 = gr_32_1 :=
  gap_loopR_step gSeg32_0 grstep_32_1

set_option maxRecDepth 16384 in
theorem gSeg32_2 : addGapBin18.loopR g_31 32 1 gpref_32_2 g_31 = gr_32_2 :=
  gap_loopR_step gSeg32_1 grstep_32_2

set_option maxRecDepth 16384 in
theorem g32 : runGapDp18 (bins18For 1) 32 919 = g_32 :=
  runGapDp18_oneBin_of_loopR g31 gnonempty_32 gactive_32 gsurv_32 gcoeffs_32 gSeg32_2 gfin_32

set_option maxRecDepth 16384 in
theorem gSeg33_0 : addGapBin18.loopR g_32 33 1 gpref_33_0 g_32 = gr_33_0 :=
  grstep_33_0

set_option maxRecDepth 16384 in
theorem gSeg33_1 : addGapBin18.loopR g_32 33 1 gpref_33_1 g_32 = gr_33_1 :=
  gap_loopR_step gSeg33_0 grstep_33_1

set_option maxRecDepth 16384 in
theorem gSeg33_2 : addGapBin18.loopR g_32 33 1 gpref_33_2 g_32 = gr_33_2 :=
  gap_loopR_step gSeg33_1 grstep_33_2

set_option maxRecDepth 16384 in
theorem g33 : runGapDp18 (bins18For 1) 33 919 = g_33 :=
  runGapDp18_oneBin_of_loopR g32 gnonempty_33 gactive_33 gsurv_33 gcoeffs_33 gSeg33_2 gfin_33

set_option maxRecDepth 16384 in
theorem gSeg34_0 : addGapBin18.loopR g_33 34 1 gpref_34_0 g_33 = gr_34_0 :=
  grstep_34_0

set_option maxRecDepth 16384 in
theorem gSeg34_1 : addGapBin18.loopR g_33 34 1 gpref_34_1 g_33 = gr_34_1 :=
  gap_loopR_step gSeg34_0 grstep_34_1

set_option maxRecDepth 16384 in
theorem gSeg34_2 : addGapBin18.loopR g_33 34 1 gpref_34_2 g_33 = gr_34_2 :=
  gap_loopR_step gSeg34_1 grstep_34_2

set_option maxRecDepth 16384 in
theorem g34 : runGapDp18 (bins18For 1) 34 919 = g_34 :=
  runGapDp18_oneBin_of_loopR g33 gnonempty_34 gactive_34 gsurv_34 gcoeffs_34 gSeg34_2 gfin_34

set_option maxRecDepth 16384 in
theorem gSeg35_0 : addGapBin18.loopR g_34 35 1 gpref_35_0 g_34 = gr_35_0 :=
  grstep_35_0

set_option maxRecDepth 16384 in
theorem gSeg35_1 : addGapBin18.loopR g_34 35 1 gpref_35_1 g_34 = gr_35_1 :=
  gap_loopR_step gSeg35_0 grstep_35_1

set_option maxRecDepth 16384 in
theorem gSeg35_2 : addGapBin18.loopR g_34 35 1 gpref_35_2 g_34 = gr_35_2 :=
  gap_loopR_step gSeg35_1 grstep_35_2

set_option maxRecDepth 16384 in
theorem g35 : runGapDp18 (bins18For 1) 35 919 = g_35 :=
  runGapDp18_oneBin_of_loopR g34 gnonempty_35 gactive_35 gsurv_35 gcoeffs_35 gSeg35_2 gfin_35

set_option maxRecDepth 16384 in
theorem gSeg36_0 : addGapBin18.loopR g_35 36 1 gpref_36_0 g_35 = gr_36_0 :=
  grstep_36_0

set_option maxRecDepth 16384 in
theorem gSeg36_1 : addGapBin18.loopR g_35 36 1 gpref_36_1 g_35 = gr_36_1 :=
  gap_loopR_step gSeg36_0 grstep_36_1

set_option maxRecDepth 16384 in
theorem gSeg36_2 : addGapBin18.loopR g_35 36 1 gpref_36_2 g_35 = gr_36_2 :=
  gap_loopR_step gSeg36_1 grstep_36_2

set_option maxRecDepth 16384 in
theorem g36 : runGapDp18 (bins18For 1) 36 919 = g_36 :=
  runGapDp18_oneBin_of_loopR g35 gnonempty_36 gactive_36 gsurv_36 gcoeffs_36 gSeg36_2 gfin_36

set_option maxRecDepth 16384 in
theorem gSeg37_0 : addGapBin18.loopR g_36 37 1 gpref_37_0 g_36 = gr_37_0 :=
  grstep_37_0

set_option maxRecDepth 16384 in
theorem gSeg37_1 : addGapBin18.loopR g_36 37 1 gpref_37_1 g_36 = gr_37_1 :=
  gap_loopR_step gSeg37_0 grstep_37_1

set_option maxRecDepth 16384 in
theorem gSeg37_2 : addGapBin18.loopR g_36 37 1 gpref_37_2 g_36 = gr_37_2 :=
  gap_loopR_step gSeg37_1 grstep_37_2

set_option maxRecDepth 16384 in
theorem g37 : runGapDp18 (bins18For 1) 37 919 = g_37 :=
  runGapDp18_oneBin_of_loopR g36 gnonempty_37 gactive_37 gsurv_37 gcoeffs_37 gSeg37_2 gfin_37

set_option maxRecDepth 16384 in
theorem gSeg38_0 : addGapBin18.loopR g_37 38 1 gpref_38_0 g_37 = gr_38_0 :=
  grstep_38_0

set_option maxRecDepth 16384 in
theorem gSeg38_1 : addGapBin18.loopR g_37 38 1 gpref_38_1 g_37 = gr_38_1 :=
  gap_loopR_step gSeg38_0 grstep_38_1

set_option maxRecDepth 16384 in
theorem g38 : runGapDp18 (bins18For 1) 38 919 = g_38 :=
  runGapDp18_oneBin_of_loopR g37 gnonempty_38 gactive_38 gsurv_38 gcoeffs_38 gSeg38_1 gfin_38

set_option maxRecDepth 16384 in
theorem gSeg39_0 : addGapBin18.loopR g_38 39 1 gpref_39_0 g_38 = gr_39_0 :=
  grstep_39_0

set_option maxRecDepth 16384 in
theorem gSeg39_1 : addGapBin18.loopR g_38 39 1 gpref_39_1 g_38 = gr_39_1 :=
  gap_loopR_step gSeg39_0 grstep_39_1

set_option maxRecDepth 16384 in
theorem g39 : runGapDp18 (bins18For 1) 39 919 = g_39 :=
  runGapDp18_oneBin_of_loopR g38 gnonempty_39 gactive_39 gsurv_39 gcoeffs_39 gSeg39_1 gfin_39

set_option maxRecDepth 16384 in
theorem gSeg40_0 : addGapBin18.loopR g_39 40 1 gpref_40_0 g_39 = gr_40_0 :=
  grstep_40_0

set_option maxRecDepth 16384 in
theorem gSeg40_1 : addGapBin18.loopR g_39 40 1 gpref_40_1 g_39 = gr_40_1 :=
  gap_loopR_step gSeg40_0 grstep_40_1

set_option maxRecDepth 16384 in
theorem g40 : runGapDp18 (bins18For 1) 40 919 = g_40 :=
  runGapDp18_oneBin_of_loopR g39 gnonempty_40 gactive_40 gsurv_40 gcoeffs_40 gSeg40_1 gfin_40

set_option maxRecDepth 16384 in
theorem gSeg41_0 : addGapBin18.loopR g_40 41 1 gpref_41_0 g_40 = gr_41_0 :=
  grstep_41_0

set_option maxRecDepth 16384 in
theorem gSeg41_1 : addGapBin18.loopR g_40 41 1 gpref_41_1 g_40 = gr_41_1 :=
  gap_loopR_step gSeg41_0 grstep_41_1

set_option maxRecDepth 16384 in
theorem g41 : runGapDp18 (bins18For 1) 41 919 = g_41 :=
  runGapDp18_oneBin_of_loopR g40 gnonempty_41 gactive_41 gsurv_41 gcoeffs_41 gSeg41_1 gfin_41

set_option maxRecDepth 16384 in
theorem gSeg42_0 : addGapBin18.loopR g_41 42 1 gpref_42_0 g_41 = gr_42_0 :=
  grstep_42_0

set_option maxRecDepth 16384 in
theorem gSeg42_1 : addGapBin18.loopR g_41 42 1 gpref_42_1 g_41 = gr_42_1 :=
  gap_loopR_step gSeg42_0 grstep_42_1

set_option maxRecDepth 16384 in
theorem g42 : runGapDp18 (bins18For 1) 42 919 = g_42 :=
  runGapDp18_oneBin_of_loopR g41 gnonempty_42 gactive_42 gsurv_42 gcoeffs_42 gSeg42_1 gfin_42

set_option maxRecDepth 16384 in
theorem gSeg43_0 : addGapBin18.loopR g_42 43 1 gpref_43_0 g_42 = gr_43_0 :=
  grstep_43_0

set_option maxRecDepth 16384 in
theorem gSeg43_1 : addGapBin18.loopR g_42 43 1 gpref_43_1 g_42 = gr_43_1 :=
  gap_loopR_step gSeg43_0 grstep_43_1

set_option maxRecDepth 16384 in
theorem g43 : runGapDp18 (bins18For 1) 43 919 = g_43 :=
  runGapDp18_oneBin_of_loopR g42 gnonempty_43 gactive_43 gsurv_43 gcoeffs_43 gSeg43_1 gfin_43

set_option maxRecDepth 16384 in
theorem gSeg44_0 : addGapBin18.loopR g_43 44 1 gpref_44_0 g_43 = gr_44_0 :=
  grstep_44_0

set_option maxRecDepth 16384 in
theorem gSeg44_1 : addGapBin18.loopR g_43 44 1 gpref_44_1 g_43 = gr_44_1 :=
  gap_loopR_step gSeg44_0 grstep_44_1

set_option maxRecDepth 16384 in
theorem g44 : runGapDp18 (bins18For 1) 44 919 = g_44 :=
  runGapDp18_oneBin_of_loopR g43 gnonempty_44 gactive_44 gsurv_44 gcoeffs_44 gSeg44_1 gfin_44

set_option maxRecDepth 16384 in
theorem gSeg45_0 : addGapBin18.loopR g_44 45 1 gpref_45_0 g_44 = gr_45_0 :=
  grstep_45_0

set_option maxRecDepth 16384 in
theorem gSeg45_1 : addGapBin18.loopR g_44 45 1 gpref_45_1 g_44 = gr_45_1 :=
  gap_loopR_step gSeg45_0 grstep_45_1

set_option maxRecDepth 16384 in
theorem g45 : runGapDp18 (bins18For 1) 45 919 = g_45 :=
  runGapDp18_oneBin_of_loopR g44 gnonempty_45 gactive_45 gsurv_45 gcoeffs_45 gSeg45_1 gfin_45

set_option maxRecDepth 16384 in
theorem gSeg46_0 : addGapBin18.loopR g_45 46 1 gpref_46_0 g_45 = gr_46_0 :=
  grstep_46_0

set_option maxRecDepth 16384 in
theorem gSeg46_1 : addGapBin18.loopR g_45 46 1 gpref_46_1 g_45 = gr_46_1 :=
  gap_loopR_step gSeg46_0 grstep_46_1

set_option maxRecDepth 16384 in
theorem g46 : runGapDp18 (bins18For 1) 46 919 = g_46 :=
  runGapDp18_oneBin_of_loopR g45 gnonempty_46 gactive_46 gsurv_46 gcoeffs_46 gSeg46_1 gfin_46

set_option maxRecDepth 16384 in
theorem gSeg47_0 : addGapBin18.loopR g_46 47 1 gpref_47_0 g_46 = gr_47_0 :=
  grstep_47_0

set_option maxRecDepth 16384 in
theorem gSeg47_1 : addGapBin18.loopR g_46 47 1 gpref_47_1 g_46 = gr_47_1 :=
  gap_loopR_step gSeg47_0 grstep_47_1

set_option maxRecDepth 16384 in
theorem g47 : runGapDp18 (bins18For 1) 47 919 = g_47 :=
  runGapDp18_oneBin_of_loopR g46 gnonempty_47 gactive_47 gsurv_47 gcoeffs_47 gSeg47_1 gfin_47

set_option maxRecDepth 16384 in
theorem gSeg48_0 : addGapBin18.loopR g_47 48 1 gpref_48_0 g_47 = gr_48_0 :=
  grstep_48_0

set_option maxRecDepth 16384 in
theorem gSeg48_1 : addGapBin18.loopR g_47 48 1 gpref_48_1 g_47 = gr_48_1 :=
  gap_loopR_step gSeg48_0 grstep_48_1

set_option maxRecDepth 16384 in
theorem g48 : runGapDp18 (bins18For 1) 48 919 = g_48 :=
  runGapDp18_oneBin_of_loopR g47 gnonempty_48 gactive_48 gsurv_48 gcoeffs_48 gSeg48_1 gfin_48

set_option maxRecDepth 16384 in
theorem gSeg49_0 : addGapBin18.loopR g_48 49 1 gpref_49_0 g_48 = gr_49_0 :=
  grstep_49_0

set_option maxRecDepth 16384 in
theorem gSeg49_1 : addGapBin18.loopR g_48 49 1 gpref_49_1 g_48 = gr_49_1 :=
  gap_loopR_step gSeg49_0 grstep_49_1

set_option maxRecDepth 16384 in
theorem g49 : runGapDp18 (bins18For 1) 49 919 = g_49 :=
  runGapDp18_oneBin_of_loopR g48 gnonempty_49 gactive_49 gsurv_49 gcoeffs_49 gSeg49_1 gfin_49

set_option maxRecDepth 16384 in
theorem gSeg50_0 : addGapBin18.loopR g_49 50 1 gpref_50_0 g_49 = gr_50_0 :=
  grstep_50_0

set_option maxRecDepth 16384 in
theorem gSeg50_1 : addGapBin18.loopR g_49 50 1 gpref_50_1 g_49 = gr_50_1 :=
  gap_loopR_step gSeg50_0 grstep_50_1

set_option maxRecDepth 16384 in
theorem g50 : runGapDp18 (bins18For 1) 50 919 = g_50 :=
  runGapDp18_oneBin_of_loopR g49 gnonempty_50 gactive_50 gsurv_50 gcoeffs_50 gSeg50_1 gfin_50

set_option maxRecDepth 16384 in
theorem gSeg51_0 : addGapBin18.loopR g_50 51 1 gpref_51_0 g_50 = gr_51_0 :=
  grstep_51_0

set_option maxRecDepth 16384 in
theorem gSeg51_1 : addGapBin18.loopR g_50 51 1 gpref_51_1 g_50 = gr_51_1 :=
  gap_loopR_step gSeg51_0 grstep_51_1

set_option maxRecDepth 16384 in
theorem g51 : runGapDp18 (bins18For 1) 51 919 = g_51 :=
  runGapDp18_oneBin_of_loopR g50 gnonempty_51 gactive_51 gsurv_51 gcoeffs_51 gSeg51_1 gfin_51

set_option maxRecDepth 16384 in
theorem gSeg52_0 : addGapBin18.loopR g_51 52 1 gpref_52_0 g_51 = gr_52_0 :=
  grstep_52_0

set_option maxRecDepth 16384 in
theorem gSeg52_1 : addGapBin18.loopR g_51 52 1 gpref_52_1 g_51 = gr_52_1 :=
  gap_loopR_step gSeg52_0 grstep_52_1

set_option maxRecDepth 16384 in
theorem g52 : runGapDp18 (bins18For 1) 52 919 = g_52 :=
  runGapDp18_oneBin_of_loopR g51 gnonempty_52 gactive_52 gsurv_52 gcoeffs_52 gSeg52_1 gfin_52

set_option maxRecDepth 16384 in
theorem gSeg53_0 : addGapBin18.loopR g_52 53 1 gpref_53_0 g_52 = gr_53_0 :=
  grstep_53_0

set_option maxRecDepth 16384 in
theorem gSeg53_1 : addGapBin18.loopR g_52 53 1 gpref_53_1 g_52 = gr_53_1 :=
  gap_loopR_step gSeg53_0 grstep_53_1

set_option maxRecDepth 16384 in
theorem g53 : runGapDp18 (bins18For 1) 53 919 = g_53 :=
  runGapDp18_oneBin_of_loopR g52 gnonempty_53 gactive_53 gsurv_53 gcoeffs_53 gSeg53_1 gfin_53

set_option maxRecDepth 16384 in
theorem gSeg54_0 : addGapBin18.loopR g_53 54 1 gpref_54_0 g_53 = gr_54_0 :=
  grstep_54_0

set_option maxRecDepth 16384 in
theorem gSeg54_1 : addGapBin18.loopR g_53 54 1 gpref_54_1 g_53 = gr_54_1 :=
  gap_loopR_step gSeg54_0 grstep_54_1

set_option maxRecDepth 16384 in
theorem g54 : runGapDp18 (bins18For 1) 54 919 = g_54 :=
  runGapDp18_oneBin_of_loopR g53 gnonempty_54 gactive_54 gsurv_54 gcoeffs_54 gSeg54_1 gfin_54

set_option maxRecDepth 16384 in
theorem gSeg55_0 : addGapBin18.loopR g_54 55 1 gpref_55_0 g_54 = gr_55_0 :=
  grstep_55_0

set_option maxRecDepth 16384 in
theorem gSeg55_1 : addGapBin18.loopR g_54 55 1 gpref_55_1 g_54 = gr_55_1 :=
  gap_loopR_step gSeg55_0 grstep_55_1

set_option maxRecDepth 16384 in
theorem g55 : runGapDp18 (bins18For 1) 55 919 = g_55 :=
  runGapDp18_oneBin_of_loopR g54 gnonempty_55 gactive_55 gsurv_55 gcoeffs_55 gSeg55_1 gfin_55

set_option maxRecDepth 16384 in
theorem gSeg56_0 : addGapBin18.loopR g_55 56 1 gpref_56_0 g_55 = gr_56_0 :=
  grstep_56_0

set_option maxRecDepth 16384 in
theorem gSeg56_1 : addGapBin18.loopR g_55 56 1 gpref_56_1 g_55 = gr_56_1 :=
  gap_loopR_step gSeg56_0 grstep_56_1

set_option maxRecDepth 16384 in
theorem g56 : runGapDp18 (bins18For 1) 56 919 = g_56 :=
  runGapDp18_oneBin_of_loopR g55 gnonempty_56 gactive_56 gsurv_56 gcoeffs_56 gSeg56_1 gfin_56

set_option maxRecDepth 16384 in
theorem gSeg57_0 : addGapBin18.loopR g_56 57 1 gpref_57_0 g_56 = gr_57_0 :=
  grstep_57_0

set_option maxRecDepth 16384 in
theorem gSeg57_1 : addGapBin18.loopR g_56 57 1 gpref_57_1 g_56 = gr_57_1 :=
  gap_loopR_step gSeg57_0 grstep_57_1

set_option maxRecDepth 16384 in
theorem g57 : runGapDp18 (bins18For 1) 57 919 = g_57 :=
  runGapDp18_oneBin_of_loopR g56 gnonempty_57 gactive_57 gsurv_57 gcoeffs_57 gSeg57_1 gfin_57

set_option maxRecDepth 16384 in
theorem gSeg58_0 : addGapBin18.loopR g_57 58 1 gpref_58_0 g_57 = gr_58_0 :=
  grstep_58_0

set_option maxRecDepth 16384 in
theorem gSeg58_1 : addGapBin18.loopR g_57 58 1 gpref_58_1 g_57 = gr_58_1 :=
  gap_loopR_step gSeg58_0 grstep_58_1

set_option maxRecDepth 16384 in
theorem g58 : runGapDp18 (bins18For 1) 58 919 = g_58 :=
  runGapDp18_oneBin_of_loopR g57 gnonempty_58 gactive_58 gsurv_58 gcoeffs_58 gSeg58_1 gfin_58

set_option maxRecDepth 16384 in
theorem gSeg59_0 : addGapBin18.loopR g_58 59 1 gpref_59_0 g_58 = gr_59_0 :=
  grstep_59_0

set_option maxRecDepth 16384 in
theorem gSeg59_1 : addGapBin18.loopR g_58 59 1 gpref_59_1 g_58 = gr_59_1 :=
  gap_loopR_step gSeg59_0 grstep_59_1

set_option maxRecDepth 16384 in
theorem g59 : runGapDp18 (bins18For 1) 59 919 = g_59 :=
  runGapDp18_oneBin_of_loopR g58 gnonempty_59 gactive_59 gsurv_59 gcoeffs_59 gSeg59_1 gfin_59

set_option maxRecDepth 16384 in
theorem gSeg60_0 : addGapBin18.loopR g_59 60 1 gpref_60_0 g_59 = gr_60_0 :=
  grstep_60_0

set_option maxRecDepth 16384 in
theorem gSeg60_1 : addGapBin18.loopR g_59 60 1 gpref_60_1 g_59 = gr_60_1 :=
  gap_loopR_step gSeg60_0 grstep_60_1

set_option maxRecDepth 16384 in
theorem g60 : runGapDp18 (bins18For 1) 60 919 = g_60 :=
  runGapDp18_oneBin_of_loopR g59 gnonempty_60 gactive_60 gsurv_60 gcoeffs_60 gSeg60_1 gfin_60

set_option maxRecDepth 16384 in
theorem gSeg61_0 : addGapBin18.loopR g_60 61 1 gpref_61_0 g_60 = gr_61_0 :=
  grstep_61_0

set_option maxRecDepth 16384 in
theorem gSeg61_1 : addGapBin18.loopR g_60 61 1 gpref_61_1 g_60 = gr_61_1 :=
  gap_loopR_step gSeg61_0 grstep_61_1

set_option maxRecDepth 16384 in
theorem g61 : runGapDp18 (bins18For 1) 61 919 = g_61 :=
  runGapDp18_oneBin_of_loopR g60 gnonempty_61 gactive_61 gsurv_61 gcoeffs_61 gSeg61_1 gfin_61

set_option maxRecDepth 16384 in
theorem gSeg62_0 : addGapBin18.loopR g_61 62 1 gpref_62_0 g_61 = gr_62_0 :=
  grstep_62_0

set_option maxRecDepth 16384 in
theorem gSeg62_1 : addGapBin18.loopR g_61 62 1 gpref_62_1 g_61 = gr_62_1 :=
  gap_loopR_step gSeg62_0 grstep_62_1

set_option maxRecDepth 16384 in
theorem g62 : runGapDp18 (bins18For 1) 62 919 = g_62 :=
  runGapDp18_oneBin_of_loopR g61 gnonempty_62 gactive_62 gsurv_62 gcoeffs_62 gSeg62_1 gfin_62

set_option maxRecDepth 16384 in
theorem gSeg63_0 : addGapBin18.loopR g_62 63 1 gpref_63_0 g_62 = gr_63_0 :=
  grstep_63_0

set_option maxRecDepth 16384 in
theorem gSeg63_1 : addGapBin18.loopR g_62 63 1 gpref_63_1 g_62 = gr_63_1 :=
  gap_loopR_step gSeg63_0 grstep_63_1

set_option maxRecDepth 16384 in
theorem g63 : runGapDp18 (bins18For 1) 63 919 = g_63 :=
  runGapDp18_oneBin_of_loopR g62 gnonempty_63 gactive_63 gsurv_63 gcoeffs_63 gSeg63_1 gfin_63

set_option maxRecDepth 16384 in
theorem g64 : runGapDp18 (bins18For 1) 64 919 = g_64 :=
  runGapDp18_step (by decide) g63 gstep_64

set_option maxRecDepth 16384 in
theorem g65 : runGapDp18 (bins18For 1) 65 919 = g_65 :=
  runGapDp18_step (by decide) g64 gstep_65

set_option maxRecDepth 16384 in
theorem g66 : runGapDp18 (bins18For 1) 66 919 = g_66 :=
  runGapDp18_step (by decide) g65 gstep_66

set_option maxRecDepth 16384 in
theorem g67 : runGapDp18 (bins18For 1) 67 919 = g_67 :=
  runGapDp18_step (by decide) g66 gstep_67

set_option maxRecDepth 16384 in
theorem g68 : runGapDp18 (bins18For 1) 68 919 = g_68 :=
  runGapDp18_step (by decide) g67 gstep_68

set_option maxRecDepth 16384 in
theorem g69 : runGapDp18 (bins18For 1) 69 919 = g_69 :=
  runGapDp18_step (by decide) g68 gstep_69

set_option maxRecDepth 16384 in
theorem g70 : runGapDp18 (bins18For 1) 70 919 = g_70 :=
  runGapDp18_step (by decide) g69 gstep_70

set_option maxRecDepth 16384 in
theorem g71 : runGapDp18 (bins18For 1) 71 919 = g_71 :=
  runGapDp18_step (by decide) g70 gstep_71

set_option maxRecDepth 16384 in
theorem g72 : runGapDp18 (bins18For 1) 72 919 = g_72 :=
  runGapDp18_step (by decide) g71 gstep_72

set_option maxRecDepth 16384 in
theorem g73 : runGapDp18 (bins18For 1) 73 919 = g_73 :=
  runGapDp18_step (by decide) g72 gstep_73

set_option maxRecDepth 16384 in
theorem g74 : runGapDp18 (bins18For 1) 74 919 = g_74 :=
  runGapDp18_step (by decide) g73 gstep_74

set_option maxRecDepth 16384 in
theorem g75 : runGapDp18 (bins18For 1) 75 919 = g_75 :=
  runGapDp18_step (by decide) g74 gstep_75

set_option maxRecDepth 16384 in
theorem g76 : runGapDp18 (bins18For 1) 76 919 = g_76 :=
  runGapDp18_step (by decide) g75 gstep_76

set_option maxRecDepth 16384 in
theorem g77 : runGapDp18 (bins18For 1) 77 919 = g_77 :=
  runGapDp18_step (by decide) g76 gstep_77

set_option maxRecDepth 16384 in
theorem g78 : runGapDp18 (bins18For 1) 78 919 = g_78 :=
  runGapDp18_step (by decide) g77 gstep_78

set_option maxRecDepth 16384 in
theorem g79 : runGapDp18 (bins18For 1) 79 919 = g_79 :=
  runGapDp18_step (by decide) g78 gstep_79

set_option maxRecDepth 16384 in
theorem g80 : runGapDp18 (bins18For 1) 80 919 = g_80 :=
  runGapDp18_step (by decide) g79 gstep_80

set_option maxRecDepth 16384 in
theorem g81 : runGapDp18 (bins18For 1) 81 919 = g_81 :=
  runGapDp18_step (by decide) g80 gstep_81

set_option maxRecDepth 16384 in
theorem g82 : runGapDp18 (bins18For 1) 82 919 = g_82 :=
  runGapDp18_step (by decide) g81 gstep_82

set_option maxRecDepth 16384 in
theorem g83 : runGapDp18 (bins18For 1) 83 919 = g_83 :=
  runGapDp18_step (by decide) g82 gstep_83

set_option maxRecDepth 16384 in
theorem g84 : runGapDp18 (bins18For 1) 84 919 = g_84 :=
  runGapDp18_step (by decide) g83 gstep_84

set_option maxRecDepth 16384 in
theorem g85 : runGapDp18 (bins18For 1) 85 919 = g_85 :=
  runGapDp18_step (by decide) g84 gstep_85

set_option maxRecDepth 16384 in
theorem g86 : runGapDp18 (bins18For 1) 86 919 = g_86 :=
  runGapDp18_step (by decide) g85 gstep_86

set_option maxRecDepth 16384 in
theorem g87 : runGapDp18 (bins18For 1) 87 919 = g_87 :=
  runGapDp18_step (by decide) g86 gstep_87

set_option maxRecDepth 16384 in
theorem g88 : runGapDp18 (bins18For 1) 88 919 = g_88 :=
  runGapDp18_step (by decide) g87 gstep_88

set_option maxRecDepth 16384 in
theorem g89 : runGapDp18 (bins18For 1) 89 919 = g_89 :=
  runGapDp18_step (by decide) g88 gstep_89

set_option maxRecDepth 16384 in
theorem g90 : runGapDp18 (bins18For 1) 90 919 = g_90 :=
  runGapDp18_step (by decide) g89 gstep_90

set_option maxRecDepth 16384 in
theorem g91 : runGapDp18 (bins18For 1) 91 919 = g_91 :=
  runGapDp18_step (by decide) g90 gstep_91

set_option maxRecDepth 16384 in
theorem g92 : runGapDp18 (bins18For 1) 92 919 = g_92 :=
  runGapDp18_step (by decide) g91 gstep_92

set_option maxRecDepth 16384 in
theorem g93 : runGapDp18 (bins18For 1) 93 919 = g_93 :=
  runGapDp18_step (by decide) g92 gstep_93

set_option maxRecDepth 16384 in
theorem g94 : runGapDp18 (bins18For 1) 94 919 = g_94 :=
  runGapDp18_step (by decide) g93 gstep_94

set_option maxRecDepth 16384 in
theorem g95 : runGapDp18 (bins18For 1) 95 919 = g_95 :=
  runGapDp18_step (by decide) g94 gstep_95

set_option maxRecDepth 16384 in
theorem g96 : runGapDp18 (bins18For 1) 96 919 = g_96 :=
  runGapDp18_step (by decide) g95 gstep_96

set_option maxRecDepth 16384 in
theorem g97 : runGapDp18 (bins18For 1) 97 919 = g_97 :=
  runGapDp18_step (by decide) g96 gstep_97

set_option maxRecDepth 16384 in
theorem g98 : runGapDp18 (bins18For 1) 98 919 = g_98 :=
  runGapDp18_step (by decide) g97 gstep_98

set_option maxRecDepth 16384 in
theorem g99 : runGapDp18 (bins18For 1) 99 919 = g_99 :=
  runGapDp18_step (by decide) g98 gstep_99

set_option maxRecDepth 16384 in
theorem g100 : runGapDp18 (bins18For 1) 100 919 = g_100 :=
  runGapDp18_step (by decide) g99 gstep_100

set_option maxRecDepth 16384 in
theorem g101 : runGapDp18 (bins18For 1) 101 919 = g_101 :=
  runGapDp18_step (by decide) g100 gstep_101

set_option maxRecDepth 16384 in
theorem g102 : runGapDp18 (bins18For 1) 102 919 = g_102 :=
  runGapDp18_step (by decide) g101 gstep_102

set_option maxRecDepth 16384 in
theorem g103 : runGapDp18 (bins18For 1) 103 919 = g_103 :=
  runGapDp18_step (by decide) g102 gstep_103

set_option maxRecDepth 16384 in
theorem g105 : runGapDp18 (bins18For 1) 105 919 = g_105 :=
  runGapDp18_step (by decide) g103 gstep_105

set_option maxRecDepth 16384 in
theorem g106 : runGapDp18 (bins18For 1) 106 919 = g_106 :=
  runGapDp18_step (by decide) g105 gstep_106

set_option maxRecDepth 16384 in
theorem g108 : runGapDp18 (bins18For 1) 108 919 = g_108 :=
  runGapDp18_step (by decide) g106 gstep_108

set_option maxRecDepth 16384 in
theorem g109 : runGapDp18 (bins18For 1) 109 919 = g_109 :=
  runGapDp18_step (by decide) g108 gstep_109

set_option maxRecDepth 16384 in
theorem g111 : runGapDp18 (bins18For 1) 111 919 = g_111 :=
  runGapDp18_step (by decide) g109 gstep_111

set_option maxRecDepth 16384 in
theorem g113 : runGapDp18 (bins18For 1) 113 919 = g_113 :=
  runGapDp18_step (by decide) g111 gstep_113

set_option maxRecDepth 16384 in
theorem g115 : runGapDp18 (bins18For 1) 115 919 = g_115 :=
  runGapDp18_step (by decide) g113 gstep_115

set_option maxRecDepth 16384 in
theorem g116 : runGapDp18 (bins18For 1) 116 919 = g_116 :=
  runGapDp18_step (by decide) g115 gstep_116

set_option maxRecDepth 16384 in
theorem g118 : runGapDp18 (bins18For 1) 118 919 = g_118 :=
  runGapDp18_step (by decide) g116 gstep_118

set_option maxRecDepth 16384 in
theorem g120 : runGapDp18 (bins18For 1) 120 919 = g_120 :=
  runGapDp18_step (by decide) g118 gstep_120

set_option maxRecDepth 16384 in
theorem g122 : runGapDp18 (bins18For 1) 122 919 = g_122 :=
  runGapDp18_step (by decide) g120 gstep_122

set_option maxRecDepth 16384 in
theorem g123 : runGapDp18 (bins18For 1) 123 919 = g_123 :=
  runGapDp18_step (by decide) g122 gstep_123

set_option maxRecDepth 16384 in
theorem g125 : runGapDp18 (bins18For 1) 125 919 = g_125 :=
  runGapDp18_step (by decide) g123 gstep_125

set_option maxRecDepth 16384 in
theorem g127 : runGapDp18 (bins18For 1) 127 919 = g_127 :=
  runGapDp18_step (by decide) g125 gstep_127

set_option maxRecDepth 16384 in
theorem g129 : runGapDp18 (bins18For 1) 129 919 = g_129 :=
  runGapDp18_step (by decide) g127 gstep_129

set_option maxRecDepth 16384 in
theorem g131 : runGapDp18 (bins18For 1) 131 919 = g_131 :=
  runGapDp18_step (by decide) g129 gstep_131

set_option maxRecDepth 16384 in
theorem g132 : runGapDp18 (bins18For 1) 132 919 = g_132 :=
  runGapDp18_step (by decide) g131 gstep_132

set_option maxRecDepth 16384 in
theorem g134 : runGapDp18 (bins18For 1) 134 919 = g_134 :=
  runGapDp18_step (by decide) g132 gstep_134

set_option maxRecDepth 16384 in
theorem g136 : runGapDp18 (bins18For 1) 136 919 = g_136 :=
  runGapDp18_step (by decide) g134 gstep_136

set_option maxRecDepth 16384 in
theorem g139 : runGapDp18 (bins18For 1) 139 919 = g_139 :=
  runGapDp18_step (by decide) g136 gstep_139

set_option maxRecDepth 16384 in
theorem g141 : runGapDp18 (bins18For 1) 141 919 = g_141 :=
  runGapDp18_step (by decide) g139 gstep_141

set_option maxRecDepth 16384 in
theorem g143 : runGapDp18 (bins18For 1) 143 919 = g_143 :=
  runGapDp18_step (by decide) g141 gstep_143

set_option maxRecDepth 16384 in
theorem g146 : runGapDp18 (bins18For 1) 146 919 = g_146 :=
  runGapDp18_step (by decide) g143 gstep_146

set_option maxRecDepth 16384 in
theorem g149 : runGapDp18 (bins18For 1) 149 919 = g_149 :=
  runGapDp18_step (by decide) g146 gstep_149

set_option maxRecDepth 16384 in
theorem g152 : runGapDp18 (bins18For 1) 152 919 = g_152 :=
  runGapDp18_step (by decide) g149 gstep_152

set_option maxRecDepth 16384 in
theorem g153 : runGapDp18 (bins18For 1) 153 919 = g_153 :=
  runGapDp18_step (by decide) g152 gstep_153

set_option maxRecDepth 16384 in
theorem g156 : runGapDp18 (bins18For 1) 156 919 = g_156 :=
  runGapDp18_step (by decide) g153 gstep_156

set_option maxRecDepth 16384 in
theorem g159 : runGapDp18 (bins18For 1) 159 919 = g_159 :=
  runGapDp18_step (by decide) g156 gstep_159

set_option maxRecDepth 16384 in
theorem g163 : runGapDp18 (bins18For 1) 163 919 = g_163 :=
  runGapDp18_step (by decide) g159 gstep_163

end K2Combined.Low
end BuchstabSwitchingK2.FiniteSlabs
