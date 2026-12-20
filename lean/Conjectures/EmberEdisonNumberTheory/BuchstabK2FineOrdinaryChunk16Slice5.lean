import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk16
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAudit.BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryDpFast.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CCheckpoints001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GCheckpoints001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk16Slice1
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk16Slice2
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk16Slice3
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk16Slice4
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps002.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps003.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps004.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps005.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps006.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps007.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps008.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps001.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps002.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps003.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps004.Archive
import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps005.Archive

namespace BuchstabSwitchingK2.FiniteSlabs
namespace CompleteBlockSixteen

-- Assemble the two low-grid trajectories from the certified bin transitions.
open TrajT1Lo

set_option maxRecDepth 16384 in
private theorem gState0 : runGapDp18 (bins18For 1) 0 919 = g_0 :=
  rfl
set_option maxRecDepth 16384 in
private theorem gState2 : runGapDp18 (bins18For 1) 2 919 = g_2 :=
  runGapDp18_step (by decide) gState0 gstep_2
set_option maxRecDepth 16384 in
private theorem gState3 : runGapDp18 (bins18For 1) 3 919 = g_3 :=
  runGapDp18_step (by decide) gState2 gstep_3
set_option maxRecDepth 16384 in
private theorem gRow4_0 : addGapBin18.loopR g_3 4 1 gpref_4_0 g_3 = gr_4_0 :=
  grstep_4_0
set_option maxRecDepth 16384 in
private theorem gRow4_1 : addGapBin18.loopR g_3 4 1 gpref_4_1 g_3 = gr_4_1 :=
  gap_loopR_step gRow4_0 grstep_4_1
set_option maxRecDepth 16384 in
private theorem gState4 : runGapDp18 (bins18For 1) 4 919 = g_4 :=
  runGapDp18_oneBin_of_loopR gState3 gnonempty_4 gactive_4 gsurv_4 gcoeffs_4 gRow4_1 gfin_4
set_option maxRecDepth 16384 in
private theorem gRow5_0 : addGapBin18.loopR g_4 5 1 gpref_5_0 g_4 = gr_5_0 :=
  grstep_5_0
set_option maxRecDepth 16384 in
private theorem gRow5_1 : addGapBin18.loopR g_4 5 1 gpref_5_1 g_4 = gr_5_1 :=
  gap_loopR_step gRow5_0 grstep_5_1
set_option maxRecDepth 16384 in
private theorem gRow5_2 : addGapBin18.loopR g_4 5 1 gpref_5_2 g_4 = gr_5_2 :=
  gap_loopR_step gRow5_1 grstep_5_2
set_option maxRecDepth 16384 in
private theorem gRow5_3 : addGapBin18.loopR g_4 5 1 gpref_5_3 g_4 = gr_5_3 :=
  gap_loopR_step gRow5_2 grstep_5_3
set_option maxRecDepth 16384 in
private theorem gState5 : runGapDp18 (bins18For 1) 5 919 = g_5 :=
  runGapDp18_oneBin_of_loopR gState4 gnonempty_5 gactive_5 gsurv_5 gcoeffs_5 gRow5_3 gfin_5
set_option maxRecDepth 16384 in
private theorem gRow6_0 : addGapBin18.loopR g_5 6 1 gpref_6_0 g_5 = gr_6_0 :=
  grstep_6_0
set_option maxRecDepth 16384 in
private theorem gRow6_1 : addGapBin18.loopR g_5 6 1 gpref_6_1 g_5 = gr_6_1 :=
  gap_loopR_step gRow6_0 grstep_6_1
set_option maxRecDepth 16384 in
private theorem gRow6_2 : addGapBin18.loopR g_5 6 1 gpref_6_2 g_5 = gr_6_2 :=
  gap_loopR_step gRow6_1 grstep_6_2
set_option maxRecDepth 16384 in
private theorem gRow6_3 : addGapBin18.loopR g_5 6 1 gpref_6_3 g_5 = gr_6_3 :=
  gap_loopR_step gRow6_2 grstep_6_3
set_option maxRecDepth 16384 in
private theorem gRow6_4 : addGapBin18.loopR g_5 6 1 gpref_6_4 g_5 = gr_6_4 :=
  gap_loopR_step gRow6_3 grstep_6_4
set_option maxRecDepth 16384 in
private theorem gRow6_5 : addGapBin18.loopR g_5 6 1 gpref_6_5 g_5 = gr_6_5 :=
  gap_loopR_step gRow6_4 grstep_6_5
set_option maxRecDepth 16384 in
private theorem gRow6_6 : addGapBin18.loopR g_5 6 1 gpref_6_6 g_5 = gr_6_6 :=
  gap_loopR_step gRow6_5 grstep_6_6
set_option maxRecDepth 16384 in
private theorem gRow6_7 : addGapBin18.loopR g_5 6 1 gpref_6_7 g_5 = gr_6_7 :=
  gap_loopR_step gRow6_6 grstep_6_7
set_option maxRecDepth 16384 in
private theorem gState6 : runGapDp18 (bins18For 1) 6 919 = g_6 :=
  runGapDp18_oneBin_of_loopR gState5 gnonempty_6 gactive_6 gsurv_6 gcoeffs_6 gRow6_7 gfin_6
set_option maxRecDepth 16384 in
private theorem gRow7_0 : addGapBin18.loopR g_6 7 1 gpref_7_0 g_6 = gr_7_0 :=
  grstep_7_0
set_option maxRecDepth 16384 in
private theorem gRow7_1 : addGapBin18.loopR g_6 7 1 gpref_7_1 g_6 = gr_7_1 :=
  gap_loopR_step gRow7_0 grstep_7_1
set_option maxRecDepth 16384 in
private theorem gRow7_2 : addGapBin18.loopR g_6 7 1 gpref_7_2 g_6 = gr_7_2 :=
  gap_loopR_step gRow7_1 grstep_7_2
set_option maxRecDepth 16384 in
private theorem gRow7_3 : addGapBin18.loopR g_6 7 1 gpref_7_3 g_6 = gr_7_3 :=
  gap_loopR_step gRow7_2 grstep_7_3
set_option maxRecDepth 16384 in
private theorem gRow7_4 : addGapBin18.loopR g_6 7 1 gpref_7_4 g_6 = gr_7_4 :=
  gap_loopR_step gRow7_3 grstep_7_4
set_option maxRecDepth 16384 in
private theorem gRow7_5 : addGapBin18.loopR g_6 7 1 gpref_7_5 g_6 = gr_7_5 :=
  gap_loopR_step gRow7_4 grstep_7_5
set_option maxRecDepth 16384 in
private theorem gRow7_6 : addGapBin18.loopR g_6 7 1 gpref_7_6 g_6 = gr_7_6 :=
  gap_loopR_step gRow7_5 grstep_7_6
set_option maxRecDepth 16384 in
private theorem gRow7_7 : addGapBin18.loopR g_6 7 1 gpref_7_7 g_6 = gr_7_7 :=
  gap_loopR_step gRow7_6 grstep_7_7
set_option maxRecDepth 16384 in
private theorem gRow7_8 : addGapBin18.loopR g_6 7 1 gpref_7_8 g_6 = gr_7_8 :=
  gap_loopR_step gRow7_7 grstep_7_8
set_option maxRecDepth 16384 in
private theorem gRow7_9 : addGapBin18.loopR g_6 7 1 gpref_7_9 g_6 = gr_7_9 :=
  gap_loopR_step gRow7_8 grstep_7_9
set_option maxRecDepth 16384 in
private theorem gRow7_10 : addGapBin18.loopR g_6 7 1 gpref_7_10 g_6 = gr_7_10 :=
  gap_loopR_step gRow7_9 grstep_7_10
set_option maxRecDepth 16384 in
private theorem gRow7_11 : addGapBin18.loopR g_6 7 1 gpref_7_11 g_6 = gr_7_11 :=
  gap_loopR_step gRow7_10 grstep_7_11
set_option maxRecDepth 16384 in
private theorem gRow7_12 : addGapBin18.loopR g_6 7 1 gpref_7_12 g_6 = gr_7_12 :=
  gap_loopR_step gRow7_11 grstep_7_12
set_option maxRecDepth 16384 in
private theorem gState7 : runGapDp18 (bins18For 1) 7 919 = g_7 :=
  runGapDp18_oneBin_of_loopR gState6 gnonempty_7 gactive_7 gsurv_7 gcoeffs_7 gRow7_12 gfin_7
set_option maxRecDepth 16384 in
private theorem gRow8_0 : addGapBin18.loopR g_7 8 1 gpref_8_0 g_7 = gr_8_0 :=
  grstep_8_0
set_option maxRecDepth 16384 in
private theorem gRow8_1 : addGapBin18.loopR g_7 8 1 gpref_8_1 g_7 = gr_8_1 :=
  gap_loopR_step gRow8_0 grstep_8_1
set_option maxRecDepth 16384 in
private theorem gRow8_2 : addGapBin18.loopR g_7 8 1 gpref_8_2 g_7 = gr_8_2 :=
  gap_loopR_step gRow8_1 grstep_8_2
set_option maxRecDepth 16384 in
private theorem gRow8_3 : addGapBin18.loopR g_7 8 1 gpref_8_3 g_7 = gr_8_3 :=
  gap_loopR_step gRow8_2 grstep_8_3
set_option maxRecDepth 16384 in
private theorem gRow8_4 : addGapBin18.loopR g_7 8 1 gpref_8_4 g_7 = gr_8_4 :=
  gap_loopR_step gRow8_3 grstep_8_4
set_option maxRecDepth 16384 in
private theorem gRow8_5 : addGapBin18.loopR g_7 8 1 gpref_8_5 g_7 = gr_8_5 :=
  gap_loopR_step gRow8_4 grstep_8_5
set_option maxRecDepth 16384 in
private theorem gRow8_6 : addGapBin18.loopR g_7 8 1 gpref_8_6 g_7 = gr_8_6 :=
  gap_loopR_step gRow8_5 grstep_8_6
set_option maxRecDepth 16384 in
private theorem gRow8_7 : addGapBin18.loopR g_7 8 1 gpref_8_7 g_7 = gr_8_7 :=
  gap_loopR_step gRow8_6 grstep_8_7
set_option maxRecDepth 16384 in
private theorem gRow8_8 : addGapBin18.loopR g_7 8 1 gpref_8_8 g_7 = gr_8_8 :=
  gap_loopR_step gRow8_7 grstep_8_8
set_option maxRecDepth 16384 in
private theorem gRow8_9 : addGapBin18.loopR g_7 8 1 gpref_8_9 g_7 = gr_8_9 :=
  gap_loopR_step gRow8_8 grstep_8_9
set_option maxRecDepth 16384 in
private theorem gRow8_10 : addGapBin18.loopR g_7 8 1 gpref_8_10 g_7 = gr_8_10 :=
  gap_loopR_step gRow8_9 grstep_8_10
set_option maxRecDepth 16384 in
private theorem gState8 : runGapDp18 (bins18For 1) 8 919 = g_8 :=
  runGapDp18_oneBin_of_loopR gState7 gnonempty_8 gactive_8 gsurv_8 gcoeffs_8 gRow8_10 gfin_8
set_option maxRecDepth 16384 in
private theorem gRow9_0 : addGapBin18.loopR g_8 9 1 gpref_9_0 g_8 = gr_9_0 :=
  grstep_9_0
set_option maxRecDepth 16384 in
private theorem gRow9_1 : addGapBin18.loopR g_8 9 1 gpref_9_1 g_8 = gr_9_1 :=
  gap_loopR_step gRow9_0 grstep_9_1
set_option maxRecDepth 16384 in
private theorem gRow9_2 : addGapBin18.loopR g_8 9 1 gpref_9_2 g_8 = gr_9_2 :=
  gap_loopR_step gRow9_1 grstep_9_2
set_option maxRecDepth 16384 in
private theorem gRow9_3 : addGapBin18.loopR g_8 9 1 gpref_9_3 g_8 = gr_9_3 :=
  gap_loopR_step gRow9_2 grstep_9_3
set_option maxRecDepth 16384 in
private theorem gRow9_4 : addGapBin18.loopR g_8 9 1 gpref_9_4 g_8 = gr_9_4 :=
  gap_loopR_step gRow9_3 grstep_9_4
set_option maxRecDepth 16384 in
private theorem gRow9_5 : addGapBin18.loopR g_8 9 1 gpref_9_5 g_8 = gr_9_5 :=
  gap_loopR_step gRow9_4 grstep_9_5
set_option maxRecDepth 16384 in
private theorem gRow9_6 : addGapBin18.loopR g_8 9 1 gpref_9_6 g_8 = gr_9_6 :=
  gap_loopR_step gRow9_5 grstep_9_6
set_option maxRecDepth 16384 in
private theorem gRow9_7 : addGapBin18.loopR g_8 9 1 gpref_9_7 g_8 = gr_9_7 :=
  gap_loopR_step gRow9_6 grstep_9_7
set_option maxRecDepth 16384 in
private theorem gRow9_8 : addGapBin18.loopR g_8 9 1 gpref_9_8 g_8 = gr_9_8 :=
  gap_loopR_step gRow9_7 grstep_9_8
set_option maxRecDepth 16384 in
private theorem gRow9_9 : addGapBin18.loopR g_8 9 1 gpref_9_9 g_8 = gr_9_9 :=
  gap_loopR_step gRow9_8 grstep_9_9
set_option maxRecDepth 16384 in
private theorem gState9 : runGapDp18 (bins18For 1) 9 919 = g_9 :=
  runGapDp18_oneBin_of_loopR gState8 gnonempty_9 gactive_9 gsurv_9 gcoeffs_9 gRow9_9 gfin_9
set_option maxRecDepth 16384 in
private theorem gRow10_0 : addGapBin18.loopR g_9 10 1 gpref_10_0 g_9 = gr_10_0 :=
  grstep_10_0
set_option maxRecDepth 16384 in
private theorem gRow10_1 : addGapBin18.loopR g_9 10 1 gpref_10_1 g_9 = gr_10_1 :=
  gap_loopR_step gRow10_0 grstep_10_1
set_option maxRecDepth 16384 in
private theorem gRow10_2 : addGapBin18.loopR g_9 10 1 gpref_10_2 g_9 = gr_10_2 :=
  gap_loopR_step gRow10_1 grstep_10_2
set_option maxRecDepth 16384 in
private theorem gRow10_3 : addGapBin18.loopR g_9 10 1 gpref_10_3 g_9 = gr_10_3 :=
  gap_loopR_step gRow10_2 grstep_10_3
set_option maxRecDepth 16384 in
private theorem gRow10_4 : addGapBin18.loopR g_9 10 1 gpref_10_4 g_9 = gr_10_4 :=
  gap_loopR_step gRow10_3 grstep_10_4
set_option maxRecDepth 16384 in
private theorem gRow10_5 : addGapBin18.loopR g_9 10 1 gpref_10_5 g_9 = gr_10_5 :=
  gap_loopR_step gRow10_4 grstep_10_5
set_option maxRecDepth 16384 in
private theorem gRow10_6 : addGapBin18.loopR g_9 10 1 gpref_10_6 g_9 = gr_10_6 :=
  gap_loopR_step gRow10_5 grstep_10_6
set_option maxRecDepth 16384 in
private theorem gRow10_7 : addGapBin18.loopR g_9 10 1 gpref_10_7 g_9 = gr_10_7 :=
  gap_loopR_step gRow10_6 grstep_10_7
set_option maxRecDepth 16384 in
private theorem gRow10_8 : addGapBin18.loopR g_9 10 1 gpref_10_8 g_9 = gr_10_8 :=
  gap_loopR_step gRow10_7 grstep_10_8
set_option maxRecDepth 16384 in
private theorem gState10 : runGapDp18 (bins18For 1) 10 919 = g_10 :=
  runGapDp18_oneBin_of_loopR gState9 gnonempty_10 gactive_10 gsurv_10 gcoeffs_10 gRow10_8 gfin_10
set_option maxRecDepth 16384 in
private theorem gRow11_0 : addGapBin18.loopR g_10 11 1 gpref_11_0 g_10 = gr_11_0 :=
  grstep_11_0
set_option maxRecDepth 16384 in
private theorem gRow11_1 : addGapBin18.loopR g_10 11 1 gpref_11_1 g_10 = gr_11_1 :=
  gap_loopR_step gRow11_0 grstep_11_1
set_option maxRecDepth 16384 in
private theorem gRow11_2 : addGapBin18.loopR g_10 11 1 gpref_11_2 g_10 = gr_11_2 :=
  gap_loopR_step gRow11_1 grstep_11_2
set_option maxRecDepth 16384 in
private theorem gRow11_3 : addGapBin18.loopR g_10 11 1 gpref_11_3 g_10 = gr_11_3 :=
  gap_loopR_step gRow11_2 grstep_11_3
set_option maxRecDepth 16384 in
private theorem gRow11_4 : addGapBin18.loopR g_10 11 1 gpref_11_4 g_10 = gr_11_4 :=
  gap_loopR_step gRow11_3 grstep_11_4
set_option maxRecDepth 16384 in
private theorem gRow11_5 : addGapBin18.loopR g_10 11 1 gpref_11_5 g_10 = gr_11_5 :=
  gap_loopR_step gRow11_4 grstep_11_5
set_option maxRecDepth 16384 in
private theorem gRow11_6 : addGapBin18.loopR g_10 11 1 gpref_11_6 g_10 = gr_11_6 :=
  gap_loopR_step gRow11_5 grstep_11_6
set_option maxRecDepth 16384 in
private theorem gRow11_7 : addGapBin18.loopR g_10 11 1 gpref_11_7 g_10 = gr_11_7 :=
  gap_loopR_step gRow11_6 grstep_11_7
set_option maxRecDepth 16384 in
private theorem gState11 : runGapDp18 (bins18For 1) 11 919 = g_11 :=
  runGapDp18_oneBin_of_loopR gState10 gnonempty_11 gactive_11 gsurv_11 gcoeffs_11 gRow11_7 gfin_11
set_option maxRecDepth 16384 in
private theorem gRow12_0 : addGapBin18.loopR g_11 12 1 gpref_12_0 g_11 = gr_12_0 :=
  grstep_12_0
set_option maxRecDepth 16384 in
private theorem gRow12_1 : addGapBin18.loopR g_11 12 1 gpref_12_1 g_11 = gr_12_1 :=
  gap_loopR_step gRow12_0 grstep_12_1
set_option maxRecDepth 16384 in
private theorem gRow12_2 : addGapBin18.loopR g_11 12 1 gpref_12_2 g_11 = gr_12_2 :=
  gap_loopR_step gRow12_1 grstep_12_2
set_option maxRecDepth 16384 in
private theorem gRow12_3 : addGapBin18.loopR g_11 12 1 gpref_12_3 g_11 = gr_12_3 :=
  gap_loopR_step gRow12_2 grstep_12_3
set_option maxRecDepth 16384 in
private theorem gRow12_4 : addGapBin18.loopR g_11 12 1 gpref_12_4 g_11 = gr_12_4 :=
  gap_loopR_step gRow12_3 grstep_12_4
set_option maxRecDepth 16384 in
private theorem gRow12_5 : addGapBin18.loopR g_11 12 1 gpref_12_5 g_11 = gr_12_5 :=
  gap_loopR_step gRow12_4 grstep_12_5
set_option maxRecDepth 16384 in
private theorem gRow12_6 : addGapBin18.loopR g_11 12 1 gpref_12_6 g_11 = gr_12_6 :=
  gap_loopR_step gRow12_5 grstep_12_6
set_option maxRecDepth 16384 in
private theorem gRow12_7 : addGapBin18.loopR g_11 12 1 gpref_12_7 g_11 = gr_12_7 :=
  gap_loopR_step gRow12_6 grstep_12_7
set_option maxRecDepth 16384 in
private theorem gState12 : runGapDp18 (bins18For 1) 12 919 = g_12 :=
  runGapDp18_oneBin_of_loopR gState11 gnonempty_12 gactive_12 gsurv_12 gcoeffs_12 gRow12_7 gfin_12
set_option maxRecDepth 16384 in
private theorem gRow13_0 : addGapBin18.loopR g_12 13 1 gpref_13_0 g_12 = gr_13_0 :=
  grstep_13_0
set_option maxRecDepth 16384 in
private theorem gRow13_1 : addGapBin18.loopR g_12 13 1 gpref_13_1 g_12 = gr_13_1 :=
  gap_loopR_step gRow13_0 grstep_13_1
set_option maxRecDepth 16384 in
private theorem gRow13_2 : addGapBin18.loopR g_12 13 1 gpref_13_2 g_12 = gr_13_2 :=
  gap_loopR_step gRow13_1 grstep_13_2
set_option maxRecDepth 16384 in
private theorem gRow13_3 : addGapBin18.loopR g_12 13 1 gpref_13_3 g_12 = gr_13_3 :=
  gap_loopR_step gRow13_2 grstep_13_3
set_option maxRecDepth 16384 in
private theorem gRow13_4 : addGapBin18.loopR g_12 13 1 gpref_13_4 g_12 = gr_13_4 :=
  gap_loopR_step gRow13_3 grstep_13_4
set_option maxRecDepth 16384 in
private theorem gRow13_5 : addGapBin18.loopR g_12 13 1 gpref_13_5 g_12 = gr_13_5 :=
  gap_loopR_step gRow13_4 grstep_13_5
set_option maxRecDepth 16384 in
private theorem gRow13_6 : addGapBin18.loopR g_12 13 1 gpref_13_6 g_12 = gr_13_6 :=
  gap_loopR_step gRow13_5 grstep_13_6
set_option maxRecDepth 16384 in
private theorem gState13 : runGapDp18 (bins18For 1) 13 919 = g_13 :=
  runGapDp18_oneBin_of_loopR gState12 gnonempty_13 gactive_13 gsurv_13 gcoeffs_13 gRow13_6 gfin_13
set_option maxRecDepth 16384 in
private theorem gRow14_0 : addGapBin18.loopR g_13 14 1 gpref_14_0 g_13 = gr_14_0 :=
  grstep_14_0
set_option maxRecDepth 16384 in
private theorem gRow14_1 : addGapBin18.loopR g_13 14 1 gpref_14_1 g_13 = gr_14_1 :=
  gap_loopR_step gRow14_0 grstep_14_1
set_option maxRecDepth 16384 in
private theorem gRow14_2 : addGapBin18.loopR g_13 14 1 gpref_14_2 g_13 = gr_14_2 :=
  gap_loopR_step gRow14_1 grstep_14_2
set_option maxRecDepth 16384 in
private theorem gRow14_3 : addGapBin18.loopR g_13 14 1 gpref_14_3 g_13 = gr_14_3 :=
  gap_loopR_step gRow14_2 grstep_14_3
set_option maxRecDepth 16384 in
private theorem gRow14_4 : addGapBin18.loopR g_13 14 1 gpref_14_4 g_13 = gr_14_4 :=
  gap_loopR_step gRow14_3 grstep_14_4
set_option maxRecDepth 16384 in
private theorem gRow14_5 : addGapBin18.loopR g_13 14 1 gpref_14_5 g_13 = gr_14_5 :=
  gap_loopR_step gRow14_4 grstep_14_5
set_option maxRecDepth 16384 in
private theorem gState14 : runGapDp18 (bins18For 1) 14 919 = g_14 :=
  runGapDp18_oneBin_of_loopR gState13 gnonempty_14 gactive_14 gsurv_14 gcoeffs_14 gRow14_5 gfin_14
set_option maxRecDepth 16384 in
private theorem gRow15_0 : addGapBin18.loopR g_14 15 1 gpref_15_0 g_14 = gr_15_0 :=
  grstep_15_0
set_option maxRecDepth 16384 in
private theorem gRow15_1 : addGapBin18.loopR g_14 15 1 gpref_15_1 g_14 = gr_15_1 :=
  gap_loopR_step gRow15_0 grstep_15_1
set_option maxRecDepth 16384 in
private theorem gRow15_2 : addGapBin18.loopR g_14 15 1 gpref_15_2 g_14 = gr_15_2 :=
  gap_loopR_step gRow15_1 grstep_15_2
set_option maxRecDepth 16384 in
private theorem gRow15_3 : addGapBin18.loopR g_14 15 1 gpref_15_3 g_14 = gr_15_3 :=
  gap_loopR_step gRow15_2 grstep_15_3
set_option maxRecDepth 16384 in
private theorem gRow15_4 : addGapBin18.loopR g_14 15 1 gpref_15_4 g_14 = gr_15_4 :=
  gap_loopR_step gRow15_3 grstep_15_4
set_option maxRecDepth 16384 in
private theorem gRow15_5 : addGapBin18.loopR g_14 15 1 gpref_15_5 g_14 = gr_15_5 :=
  gap_loopR_step gRow15_4 grstep_15_5
set_option maxRecDepth 16384 in
private theorem gState15 : runGapDp18 (bins18For 1) 15 919 = g_15 :=
  runGapDp18_oneBin_of_loopR gState14 gnonempty_15 gactive_15 gsurv_15 gcoeffs_15 gRow15_5 gfin_15
set_option maxRecDepth 16384 in
private theorem gRow16_0 : addGapBin18.loopR g_15 16 1 gpref_16_0 g_15 = gr_16_0 :=
  grstep_16_0
set_option maxRecDepth 16384 in
private theorem gRow16_1 : addGapBin18.loopR g_15 16 1 gpref_16_1 g_15 = gr_16_1 :=
  gap_loopR_step gRow16_0 grstep_16_1
set_option maxRecDepth 16384 in
private theorem gRow16_2 : addGapBin18.loopR g_15 16 1 gpref_16_2 g_15 = gr_16_2 :=
  gap_loopR_step gRow16_1 grstep_16_2
set_option maxRecDepth 16384 in
private theorem gRow16_3 : addGapBin18.loopR g_15 16 1 gpref_16_3 g_15 = gr_16_3 :=
  gap_loopR_step gRow16_2 grstep_16_3
set_option maxRecDepth 16384 in
private theorem gRow16_4 : addGapBin18.loopR g_15 16 1 gpref_16_4 g_15 = gr_16_4 :=
  gap_loopR_step gRow16_3 grstep_16_4
set_option maxRecDepth 16384 in
private theorem gRow16_5 : addGapBin18.loopR g_15 16 1 gpref_16_5 g_15 = gr_16_5 :=
  gap_loopR_step gRow16_4 grstep_16_5
set_option maxRecDepth 16384 in
private theorem gState16 : runGapDp18 (bins18For 1) 16 919 = g_16 :=
  runGapDp18_oneBin_of_loopR gState15 gnonempty_16 gactive_16 gsurv_16 gcoeffs_16 gRow16_5 gfin_16
set_option maxRecDepth 16384 in
private theorem gRow17_0 : addGapBin18.loopR g_16 17 1 gpref_17_0 g_16 = gr_17_0 :=
  grstep_17_0
set_option maxRecDepth 16384 in
private theorem gRow17_1 : addGapBin18.loopR g_16 17 1 gpref_17_1 g_16 = gr_17_1 :=
  gap_loopR_step gRow17_0 grstep_17_1
set_option maxRecDepth 16384 in
private theorem gRow17_2 : addGapBin18.loopR g_16 17 1 gpref_17_2 g_16 = gr_17_2 :=
  gap_loopR_step gRow17_1 grstep_17_2
set_option maxRecDepth 16384 in
private theorem gRow17_3 : addGapBin18.loopR g_16 17 1 gpref_17_3 g_16 = gr_17_3 :=
  gap_loopR_step gRow17_2 grstep_17_3
set_option maxRecDepth 16384 in
private theorem gRow17_4 : addGapBin18.loopR g_16 17 1 gpref_17_4 g_16 = gr_17_4 :=
  gap_loopR_step gRow17_3 grstep_17_4
set_option maxRecDepth 16384 in
private theorem gState17 : runGapDp18 (bins18For 1) 17 919 = g_17 :=
  runGapDp18_oneBin_of_loopR gState16 gnonempty_17 gactive_17 gsurv_17 gcoeffs_17 gRow17_4 gfin_17
set_option maxRecDepth 16384 in
private theorem gRow18_0 : addGapBin18.loopR g_17 18 1 gpref_18_0 g_17 = gr_18_0 :=
  grstep_18_0
set_option maxRecDepth 16384 in
private theorem gRow18_1 : addGapBin18.loopR g_17 18 1 gpref_18_1 g_17 = gr_18_1 :=
  gap_loopR_step gRow18_0 grstep_18_1
set_option maxRecDepth 16384 in
private theorem gRow18_2 : addGapBin18.loopR g_17 18 1 gpref_18_2 g_17 = gr_18_2 :=
  gap_loopR_step gRow18_1 grstep_18_2
set_option maxRecDepth 16384 in
private theorem gRow18_3 : addGapBin18.loopR g_17 18 1 gpref_18_3 g_17 = gr_18_3 :=
  gap_loopR_step gRow18_2 grstep_18_3
set_option maxRecDepth 16384 in
private theorem gRow18_4 : addGapBin18.loopR g_17 18 1 gpref_18_4 g_17 = gr_18_4 :=
  gap_loopR_step gRow18_3 grstep_18_4
set_option maxRecDepth 16384 in
private theorem gState18 : runGapDp18 (bins18For 1) 18 919 = g_18 :=
  runGapDp18_oneBin_of_loopR gState17 gnonempty_18 gactive_18 gsurv_18 gcoeffs_18 gRow18_4 gfin_18
set_option maxRecDepth 16384 in
private theorem gRow19_0 : addGapBin18.loopR g_18 19 1 gpref_19_0 g_18 = gr_19_0 :=
  grstep_19_0
set_option maxRecDepth 16384 in
private theorem gRow19_1 : addGapBin18.loopR g_18 19 1 gpref_19_1 g_18 = gr_19_1 :=
  gap_loopR_step gRow19_0 grstep_19_1
set_option maxRecDepth 16384 in
private theorem gRow19_2 : addGapBin18.loopR g_18 19 1 gpref_19_2 g_18 = gr_19_2 :=
  gap_loopR_step gRow19_1 grstep_19_2
set_option maxRecDepth 16384 in
private theorem gRow19_3 : addGapBin18.loopR g_18 19 1 gpref_19_3 g_18 = gr_19_3 :=
  gap_loopR_step gRow19_2 grstep_19_3
set_option maxRecDepth 16384 in
private theorem gRow19_4 : addGapBin18.loopR g_18 19 1 gpref_19_4 g_18 = gr_19_4 :=
  gap_loopR_step gRow19_3 grstep_19_4
set_option maxRecDepth 16384 in
private theorem gState19 : runGapDp18 (bins18For 1) 19 919 = g_19 :=
  runGapDp18_oneBin_of_loopR gState18 gnonempty_19 gactive_19 gsurv_19 gcoeffs_19 gRow19_4 gfin_19
set_option maxRecDepth 16384 in
private theorem gRow20_0 : addGapBin18.loopR g_19 20 1 gpref_20_0 g_19 = gr_20_0 :=
  grstep_20_0
set_option maxRecDepth 16384 in
private theorem gRow20_1 : addGapBin18.loopR g_19 20 1 gpref_20_1 g_19 = gr_20_1 :=
  gap_loopR_step gRow20_0 grstep_20_1
set_option maxRecDepth 16384 in
private theorem gRow20_2 : addGapBin18.loopR g_19 20 1 gpref_20_2 g_19 = gr_20_2 :=
  gap_loopR_step gRow20_1 grstep_20_2
set_option maxRecDepth 16384 in
private theorem gRow20_3 : addGapBin18.loopR g_19 20 1 gpref_20_3 g_19 = gr_20_3 :=
  gap_loopR_step gRow20_2 grstep_20_3
set_option maxRecDepth 16384 in
private theorem gState20 : runGapDp18 (bins18For 1) 20 919 = g_20 :=
  runGapDp18_oneBin_of_loopR gState19 gnonempty_20 gactive_20 gsurv_20 gcoeffs_20 gRow20_3 gfin_20
set_option maxRecDepth 16384 in
private theorem gRow21_0 : addGapBin18.loopR g_20 21 1 gpref_21_0 g_20 = gr_21_0 :=
  grstep_21_0
set_option maxRecDepth 16384 in
private theorem gRow21_1 : addGapBin18.loopR g_20 21 1 gpref_21_1 g_20 = gr_21_1 :=
  gap_loopR_step gRow21_0 grstep_21_1
set_option maxRecDepth 16384 in
private theorem gRow21_2 : addGapBin18.loopR g_20 21 1 gpref_21_2 g_20 = gr_21_2 :=
  gap_loopR_step gRow21_1 grstep_21_2
set_option maxRecDepth 16384 in
private theorem gRow21_3 : addGapBin18.loopR g_20 21 1 gpref_21_3 g_20 = gr_21_3 :=
  gap_loopR_step gRow21_2 grstep_21_3
set_option maxRecDepth 16384 in
private theorem gState21 : runGapDp18 (bins18For 1) 21 919 = g_21 :=
  runGapDp18_oneBin_of_loopR gState20 gnonempty_21 gactive_21 gsurv_21 gcoeffs_21 gRow21_3 gfin_21
set_option maxRecDepth 16384 in
private theorem gRow22_0 : addGapBin18.loopR g_21 22 1 gpref_22_0 g_21 = gr_22_0 :=
  grstep_22_0
set_option maxRecDepth 16384 in
private theorem gRow22_1 : addGapBin18.loopR g_21 22 1 gpref_22_1 g_21 = gr_22_1 :=
  gap_loopR_step gRow22_0 grstep_22_1
set_option maxRecDepth 16384 in
private theorem gRow22_2 : addGapBin18.loopR g_21 22 1 gpref_22_2 g_21 = gr_22_2 :=
  gap_loopR_step gRow22_1 grstep_22_2
set_option maxRecDepth 16384 in
private theorem gRow22_3 : addGapBin18.loopR g_21 22 1 gpref_22_3 g_21 = gr_22_3 :=
  gap_loopR_step gRow22_2 grstep_22_3
set_option maxRecDepth 16384 in
private theorem gState22 : runGapDp18 (bins18For 1) 22 919 = g_22 :=
  runGapDp18_oneBin_of_loopR gState21 gnonempty_22 gactive_22 gsurv_22 gcoeffs_22 gRow22_3 gfin_22
set_option maxRecDepth 16384 in
private theorem gRow23_0 : addGapBin18.loopR g_22 23 1 gpref_23_0 g_22 = gr_23_0 :=
  grstep_23_0
set_option maxRecDepth 16384 in
private theorem gRow23_1 : addGapBin18.loopR g_22 23 1 gpref_23_1 g_22 = gr_23_1 :=
  gap_loopR_step gRow23_0 grstep_23_1
set_option maxRecDepth 16384 in
private theorem gRow23_2 : addGapBin18.loopR g_22 23 1 gpref_23_2 g_22 = gr_23_2 :=
  gap_loopR_step gRow23_1 grstep_23_2
set_option maxRecDepth 16384 in
private theorem gRow23_3 : addGapBin18.loopR g_22 23 1 gpref_23_3 g_22 = gr_23_3 :=
  gap_loopR_step gRow23_2 grstep_23_3
set_option maxRecDepth 16384 in
private theorem gState23 : runGapDp18 (bins18For 1) 23 919 = g_23 :=
  runGapDp18_oneBin_of_loopR gState22 gnonempty_23 gactive_23 gsurv_23 gcoeffs_23 gRow23_3 gfin_23
set_option maxRecDepth 16384 in
private theorem gRow24_0 : addGapBin18.loopR g_23 24 1 gpref_24_0 g_23 = gr_24_0 :=
  grstep_24_0
set_option maxRecDepth 16384 in
private theorem gRow24_1 : addGapBin18.loopR g_23 24 1 gpref_24_1 g_23 = gr_24_1 :=
  gap_loopR_step gRow24_0 grstep_24_1
set_option maxRecDepth 16384 in
private theorem gRow24_2 : addGapBin18.loopR g_23 24 1 gpref_24_2 g_23 = gr_24_2 :=
  gap_loopR_step gRow24_1 grstep_24_2
set_option maxRecDepth 16384 in
private theorem gRow24_3 : addGapBin18.loopR g_23 24 1 gpref_24_3 g_23 = gr_24_3 :=
  gap_loopR_step gRow24_2 grstep_24_3
set_option maxRecDepth 16384 in
private theorem gState24 : runGapDp18 (bins18For 1) 24 919 = g_24 :=
  runGapDp18_oneBin_of_loopR gState23 gnonempty_24 gactive_24 gsurv_24 gcoeffs_24 gRow24_3 gfin_24
set_option maxRecDepth 16384 in
private theorem gRow25_0 : addGapBin18.loopR g_24 25 1 gpref_25_0 g_24 = gr_25_0 :=
  grstep_25_0
set_option maxRecDepth 16384 in
private theorem gRow25_1 : addGapBin18.loopR g_24 25 1 gpref_25_1 g_24 = gr_25_1 :=
  gap_loopR_step gRow25_0 grstep_25_1
set_option maxRecDepth 16384 in
private theorem gRow25_2 : addGapBin18.loopR g_24 25 1 gpref_25_2 g_24 = gr_25_2 :=
  gap_loopR_step gRow25_1 grstep_25_2
set_option maxRecDepth 16384 in
private theorem gRow25_3 : addGapBin18.loopR g_24 25 1 gpref_25_3 g_24 = gr_25_3 :=
  gap_loopR_step gRow25_2 grstep_25_3
set_option maxRecDepth 16384 in
private theorem gState25 : runGapDp18 (bins18For 1) 25 919 = g_25 :=
  runGapDp18_oneBin_of_loopR gState24 gnonempty_25 gactive_25 gsurv_25 gcoeffs_25 gRow25_3 gfin_25
set_option maxRecDepth 16384 in
private theorem gRow26_0 : addGapBin18.loopR g_25 26 1 gpref_26_0 g_25 = gr_26_0 :=
  grstep_26_0
set_option maxRecDepth 16384 in
private theorem gRow26_1 : addGapBin18.loopR g_25 26 1 gpref_26_1 g_25 = gr_26_1 :=
  gap_loopR_step gRow26_0 grstep_26_1
set_option maxRecDepth 16384 in
private theorem gRow26_2 : addGapBin18.loopR g_25 26 1 gpref_26_2 g_25 = gr_26_2 :=
  gap_loopR_step gRow26_1 grstep_26_2
set_option maxRecDepth 16384 in
private theorem gState26 : runGapDp18 (bins18For 1) 26 919 = g_26 :=
  runGapDp18_oneBin_of_loopR gState25 gnonempty_26 gactive_26 gsurv_26 gcoeffs_26 gRow26_2 gfin_26
set_option maxRecDepth 16384 in
private theorem gRow27_0 : addGapBin18.loopR g_26 27 1 gpref_27_0 g_26 = gr_27_0 :=
  grstep_27_0
set_option maxRecDepth 16384 in
private theorem gRow27_1 : addGapBin18.loopR g_26 27 1 gpref_27_1 g_26 = gr_27_1 :=
  gap_loopR_step gRow27_0 grstep_27_1
set_option maxRecDepth 16384 in
private theorem gRow27_2 : addGapBin18.loopR g_26 27 1 gpref_27_2 g_26 = gr_27_2 :=
  gap_loopR_step gRow27_1 grstep_27_2
set_option maxRecDepth 16384 in
private theorem gState27 : runGapDp18 (bins18For 1) 27 919 = g_27 :=
  runGapDp18_oneBin_of_loopR gState26 gnonempty_27 gactive_27 gsurv_27 gcoeffs_27 gRow27_2 gfin_27
set_option maxRecDepth 16384 in
private theorem gRow28_0 : addGapBin18.loopR g_27 28 1 gpref_28_0 g_27 = gr_28_0 :=
  grstep_28_0
set_option maxRecDepth 16384 in
private theorem gRow28_1 : addGapBin18.loopR g_27 28 1 gpref_28_1 g_27 = gr_28_1 :=
  gap_loopR_step gRow28_0 grstep_28_1
set_option maxRecDepth 16384 in
private theorem gRow28_2 : addGapBin18.loopR g_27 28 1 gpref_28_2 g_27 = gr_28_2 :=
  gap_loopR_step gRow28_1 grstep_28_2
set_option maxRecDepth 16384 in
private theorem gState28 : runGapDp18 (bins18For 1) 28 919 = g_28 :=
  runGapDp18_oneBin_of_loopR gState27 gnonempty_28 gactive_28 gsurv_28 gcoeffs_28 gRow28_2 gfin_28
set_option maxRecDepth 16384 in
private theorem gRow29_0 : addGapBin18.loopR g_28 29 1 gpref_29_0 g_28 = gr_29_0 :=
  grstep_29_0
set_option maxRecDepth 16384 in
private theorem gRow29_1 : addGapBin18.loopR g_28 29 1 gpref_29_1 g_28 = gr_29_1 :=
  gap_loopR_step gRow29_0 grstep_29_1
set_option maxRecDepth 16384 in
private theorem gRow29_2 : addGapBin18.loopR g_28 29 1 gpref_29_2 g_28 = gr_29_2 :=
  gap_loopR_step gRow29_1 grstep_29_2
set_option maxRecDepth 16384 in
private theorem gState29 : runGapDp18 (bins18For 1) 29 919 = g_29 :=
  runGapDp18_oneBin_of_loopR gState28 gnonempty_29 gactive_29 gsurv_29 gcoeffs_29 gRow29_2 gfin_29
set_option maxRecDepth 16384 in
private theorem gRow30_0 : addGapBin18.loopR g_29 30 1 gpref_30_0 g_29 = gr_30_0 :=
  grstep_30_0
set_option maxRecDepth 16384 in
private theorem gRow30_1 : addGapBin18.loopR g_29 30 1 gpref_30_1 g_29 = gr_30_1 :=
  gap_loopR_step gRow30_0 grstep_30_1
set_option maxRecDepth 16384 in
private theorem gRow30_2 : addGapBin18.loopR g_29 30 1 gpref_30_2 g_29 = gr_30_2 :=
  gap_loopR_step gRow30_1 grstep_30_2
set_option maxRecDepth 16384 in
private theorem gState30 : runGapDp18 (bins18For 1) 30 919 = g_30 :=
  runGapDp18_oneBin_of_loopR gState29 gnonempty_30 gactive_30 gsurv_30 gcoeffs_30 gRow30_2 gfin_30
set_option maxRecDepth 16384 in
private theorem gRow31_0 : addGapBin18.loopR g_30 31 1 gpref_31_0 g_30 = gr_31_0 :=
  grstep_31_0
set_option maxRecDepth 16384 in
private theorem gRow31_1 : addGapBin18.loopR g_30 31 1 gpref_31_1 g_30 = gr_31_1 :=
  gap_loopR_step gRow31_0 grstep_31_1
set_option maxRecDepth 16384 in
private theorem gRow31_2 : addGapBin18.loopR g_30 31 1 gpref_31_2 g_30 = gr_31_2 :=
  gap_loopR_step gRow31_1 grstep_31_2
set_option maxRecDepth 16384 in
private theorem gState31 : runGapDp18 (bins18For 1) 31 919 = g_31 :=
  runGapDp18_oneBin_of_loopR gState30 gnonempty_31 gactive_31 gsurv_31 gcoeffs_31 gRow31_2 gfin_31
set_option maxRecDepth 16384 in
private theorem gRow32_0 : addGapBin18.loopR g_31 32 1 gpref_32_0 g_31 = gr_32_0 :=
  grstep_32_0
set_option maxRecDepth 16384 in
private theorem gRow32_1 : addGapBin18.loopR g_31 32 1 gpref_32_1 g_31 = gr_32_1 :=
  gap_loopR_step gRow32_0 grstep_32_1
set_option maxRecDepth 16384 in
private theorem gRow32_2 : addGapBin18.loopR g_31 32 1 gpref_32_2 g_31 = gr_32_2 :=
  gap_loopR_step gRow32_1 grstep_32_2
set_option maxRecDepth 16384 in
private theorem gState32 : runGapDp18 (bins18For 1) 32 919 = g_32 :=
  runGapDp18_oneBin_of_loopR gState31 gnonempty_32 gactive_32 gsurv_32 gcoeffs_32 gRow32_2 gfin_32
set_option maxRecDepth 16384 in
private theorem gRow33_0 : addGapBin18.loopR g_32 33 1 gpref_33_0 g_32 = gr_33_0 :=
  grstep_33_0
set_option maxRecDepth 16384 in
private theorem gRow33_1 : addGapBin18.loopR g_32 33 1 gpref_33_1 g_32 = gr_33_1 :=
  gap_loopR_step gRow33_0 grstep_33_1
set_option maxRecDepth 16384 in
private theorem gRow33_2 : addGapBin18.loopR g_32 33 1 gpref_33_2 g_32 = gr_33_2 :=
  gap_loopR_step gRow33_1 grstep_33_2
set_option maxRecDepth 16384 in
private theorem gState33 : runGapDp18 (bins18For 1) 33 919 = g_33 :=
  runGapDp18_oneBin_of_loopR gState32 gnonempty_33 gactive_33 gsurv_33 gcoeffs_33 gRow33_2 gfin_33
set_option maxRecDepth 16384 in
private theorem gRow34_0 : addGapBin18.loopR g_33 34 1 gpref_34_0 g_33 = gr_34_0 :=
  grstep_34_0
set_option maxRecDepth 16384 in
private theorem gRow34_1 : addGapBin18.loopR g_33 34 1 gpref_34_1 g_33 = gr_34_1 :=
  gap_loopR_step gRow34_0 grstep_34_1
set_option maxRecDepth 16384 in
private theorem gRow34_2 : addGapBin18.loopR g_33 34 1 gpref_34_2 g_33 = gr_34_2 :=
  gap_loopR_step gRow34_1 grstep_34_2
set_option maxRecDepth 16384 in
private theorem gState34 : runGapDp18 (bins18For 1) 34 919 = g_34 :=
  runGapDp18_oneBin_of_loopR gState33 gnonempty_34 gactive_34 gsurv_34 gcoeffs_34 gRow34_2 gfin_34
set_option maxRecDepth 16384 in
private theorem gRow35_0 : addGapBin18.loopR g_34 35 1 gpref_35_0 g_34 = gr_35_0 :=
  grstep_35_0
set_option maxRecDepth 16384 in
private theorem gRow35_1 : addGapBin18.loopR g_34 35 1 gpref_35_1 g_34 = gr_35_1 :=
  gap_loopR_step gRow35_0 grstep_35_1
set_option maxRecDepth 16384 in
private theorem gRow35_2 : addGapBin18.loopR g_34 35 1 gpref_35_2 g_34 = gr_35_2 :=
  gap_loopR_step gRow35_1 grstep_35_2
set_option maxRecDepth 16384 in
private theorem gState35 : runGapDp18 (bins18For 1) 35 919 = g_35 :=
  runGapDp18_oneBin_of_loopR gState34 gnonempty_35 gactive_35 gsurv_35 gcoeffs_35 gRow35_2 gfin_35
set_option maxRecDepth 16384 in
private theorem gRow36_0 : addGapBin18.loopR g_35 36 1 gpref_36_0 g_35 = gr_36_0 :=
  grstep_36_0
set_option maxRecDepth 16384 in
private theorem gRow36_1 : addGapBin18.loopR g_35 36 1 gpref_36_1 g_35 = gr_36_1 :=
  gap_loopR_step gRow36_0 grstep_36_1
set_option maxRecDepth 16384 in
private theorem gRow36_2 : addGapBin18.loopR g_35 36 1 gpref_36_2 g_35 = gr_36_2 :=
  gap_loopR_step gRow36_1 grstep_36_2
set_option maxRecDepth 16384 in
private theorem gState36 : runGapDp18 (bins18For 1) 36 919 = g_36 :=
  runGapDp18_oneBin_of_loopR gState35 gnonempty_36 gactive_36 gsurv_36 gcoeffs_36 gRow36_2 gfin_36
set_option maxRecDepth 16384 in
private theorem gRow37_0 : addGapBin18.loopR g_36 37 1 gpref_37_0 g_36 = gr_37_0 :=
  grstep_37_0
set_option maxRecDepth 16384 in
private theorem gRow37_1 : addGapBin18.loopR g_36 37 1 gpref_37_1 g_36 = gr_37_1 :=
  gap_loopR_step gRow37_0 grstep_37_1
set_option maxRecDepth 16384 in
private theorem gRow37_2 : addGapBin18.loopR g_36 37 1 gpref_37_2 g_36 = gr_37_2 :=
  gap_loopR_step gRow37_1 grstep_37_2
set_option maxRecDepth 16384 in
private theorem gState37 : runGapDp18 (bins18For 1) 37 919 = g_37 :=
  runGapDp18_oneBin_of_loopR gState36 gnonempty_37 gactive_37 gsurv_37 gcoeffs_37 gRow37_2 gfin_37
set_option maxRecDepth 16384 in
private theorem gRow38_0 : addGapBin18.loopR g_37 38 1 gpref_38_0 g_37 = gr_38_0 :=
  grstep_38_0
set_option maxRecDepth 16384 in
private theorem gRow38_1 : addGapBin18.loopR g_37 38 1 gpref_38_1 g_37 = gr_38_1 :=
  gap_loopR_step gRow38_0 grstep_38_1
set_option maxRecDepth 16384 in
private theorem gState38 : runGapDp18 (bins18For 1) 38 919 = g_38 :=
  runGapDp18_oneBin_of_loopR gState37 gnonempty_38 gactive_38 gsurv_38 gcoeffs_38 gRow38_1 gfin_38
set_option maxRecDepth 16384 in
private theorem gRow39_0 : addGapBin18.loopR g_38 39 1 gpref_39_0 g_38 = gr_39_0 :=
  grstep_39_0
set_option maxRecDepth 16384 in
private theorem gRow39_1 : addGapBin18.loopR g_38 39 1 gpref_39_1 g_38 = gr_39_1 :=
  gap_loopR_step gRow39_0 grstep_39_1
set_option maxRecDepth 16384 in
private theorem gState39 : runGapDp18 (bins18For 1) 39 919 = g_39 :=
  runGapDp18_oneBin_of_loopR gState38 gnonempty_39 gactive_39 gsurv_39 gcoeffs_39 gRow39_1 gfin_39
set_option maxRecDepth 16384 in
private theorem gRow40_0 : addGapBin18.loopR g_39 40 1 gpref_40_0 g_39 = gr_40_0 :=
  grstep_40_0
set_option maxRecDepth 16384 in
private theorem gRow40_1 : addGapBin18.loopR g_39 40 1 gpref_40_1 g_39 = gr_40_1 :=
  gap_loopR_step gRow40_0 grstep_40_1
set_option maxRecDepth 16384 in
private theorem gState40 : runGapDp18 (bins18For 1) 40 919 = g_40 :=
  runGapDp18_oneBin_of_loopR gState39 gnonempty_40 gactive_40 gsurv_40 gcoeffs_40 gRow40_1 gfin_40
set_option maxRecDepth 16384 in
private theorem gRow41_0 : addGapBin18.loopR g_40 41 1 gpref_41_0 g_40 = gr_41_0 :=
  grstep_41_0
set_option maxRecDepth 16384 in
private theorem gRow41_1 : addGapBin18.loopR g_40 41 1 gpref_41_1 g_40 = gr_41_1 :=
  gap_loopR_step gRow41_0 grstep_41_1
set_option maxRecDepth 16384 in
private theorem gState41 : runGapDp18 (bins18For 1) 41 919 = g_41 :=
  runGapDp18_oneBin_of_loopR gState40 gnonempty_41 gactive_41 gsurv_41 gcoeffs_41 gRow41_1 gfin_41
set_option maxRecDepth 16384 in
private theorem gRow42_0 : addGapBin18.loopR g_41 42 1 gpref_42_0 g_41 = gr_42_0 :=
  grstep_42_0
set_option maxRecDepth 16384 in
private theorem gRow42_1 : addGapBin18.loopR g_41 42 1 gpref_42_1 g_41 = gr_42_1 :=
  gap_loopR_step gRow42_0 grstep_42_1
set_option maxRecDepth 16384 in
private theorem gState42 : runGapDp18 (bins18For 1) 42 919 = g_42 :=
  runGapDp18_oneBin_of_loopR gState41 gnonempty_42 gactive_42 gsurv_42 gcoeffs_42 gRow42_1 gfin_42
set_option maxRecDepth 16384 in
private theorem gRow43_0 : addGapBin18.loopR g_42 43 1 gpref_43_0 g_42 = gr_43_0 :=
  grstep_43_0
set_option maxRecDepth 16384 in
private theorem gRow43_1 : addGapBin18.loopR g_42 43 1 gpref_43_1 g_42 = gr_43_1 :=
  gap_loopR_step gRow43_0 grstep_43_1
set_option maxRecDepth 16384 in
private theorem gState43 : runGapDp18 (bins18For 1) 43 919 = g_43 :=
  runGapDp18_oneBin_of_loopR gState42 gnonempty_43 gactive_43 gsurv_43 gcoeffs_43 gRow43_1 gfin_43
set_option maxRecDepth 16384 in
private theorem gRow44_0 : addGapBin18.loopR g_43 44 1 gpref_44_0 g_43 = gr_44_0 :=
  grstep_44_0
set_option maxRecDepth 16384 in
private theorem gRow44_1 : addGapBin18.loopR g_43 44 1 gpref_44_1 g_43 = gr_44_1 :=
  gap_loopR_step gRow44_0 grstep_44_1
set_option maxRecDepth 16384 in
private theorem gState44 : runGapDp18 (bins18For 1) 44 919 = g_44 :=
  runGapDp18_oneBin_of_loopR gState43 gnonempty_44 gactive_44 gsurv_44 gcoeffs_44 gRow44_1 gfin_44
set_option maxRecDepth 16384 in
private theorem gRow45_0 : addGapBin18.loopR g_44 45 1 gpref_45_0 g_44 = gr_45_0 :=
  grstep_45_0
set_option maxRecDepth 16384 in
private theorem gRow45_1 : addGapBin18.loopR g_44 45 1 gpref_45_1 g_44 = gr_45_1 :=
  gap_loopR_step gRow45_0 grstep_45_1
set_option maxRecDepth 16384 in
private theorem gState45 : runGapDp18 (bins18For 1) 45 919 = g_45 :=
  runGapDp18_oneBin_of_loopR gState44 gnonempty_45 gactive_45 gsurv_45 gcoeffs_45 gRow45_1 gfin_45
set_option maxRecDepth 16384 in
private theorem gRow46_0 : addGapBin18.loopR g_45 46 1 gpref_46_0 g_45 = gr_46_0 :=
  grstep_46_0
set_option maxRecDepth 16384 in
private theorem gRow46_1 : addGapBin18.loopR g_45 46 1 gpref_46_1 g_45 = gr_46_1 :=
  gap_loopR_step gRow46_0 grstep_46_1
set_option maxRecDepth 16384 in
private theorem gState46 : runGapDp18 (bins18For 1) 46 919 = g_46 :=
  runGapDp18_oneBin_of_loopR gState45 gnonempty_46 gactive_46 gsurv_46 gcoeffs_46 gRow46_1 gfin_46
set_option maxRecDepth 16384 in
private theorem gRow47_0 : addGapBin18.loopR g_46 47 1 gpref_47_0 g_46 = gr_47_0 :=
  grstep_47_0
set_option maxRecDepth 16384 in
private theorem gRow47_1 : addGapBin18.loopR g_46 47 1 gpref_47_1 g_46 = gr_47_1 :=
  gap_loopR_step gRow47_0 grstep_47_1
set_option maxRecDepth 16384 in
private theorem gState47 : runGapDp18 (bins18For 1) 47 919 = g_47 :=
  runGapDp18_oneBin_of_loopR gState46 gnonempty_47 gactive_47 gsurv_47 gcoeffs_47 gRow47_1 gfin_47
set_option maxRecDepth 16384 in
private theorem gRow48_0 : addGapBin18.loopR g_47 48 1 gpref_48_0 g_47 = gr_48_0 :=
  grstep_48_0
set_option maxRecDepth 16384 in
private theorem gRow48_1 : addGapBin18.loopR g_47 48 1 gpref_48_1 g_47 = gr_48_1 :=
  gap_loopR_step gRow48_0 grstep_48_1
set_option maxRecDepth 16384 in
private theorem gState48 : runGapDp18 (bins18For 1) 48 919 = g_48 :=
  runGapDp18_oneBin_of_loopR gState47 gnonempty_48 gactive_48 gsurv_48 gcoeffs_48 gRow48_1 gfin_48
set_option maxRecDepth 16384 in
private theorem gRow49_0 : addGapBin18.loopR g_48 49 1 gpref_49_0 g_48 = gr_49_0 :=
  grstep_49_0
set_option maxRecDepth 16384 in
private theorem gRow49_1 : addGapBin18.loopR g_48 49 1 gpref_49_1 g_48 = gr_49_1 :=
  gap_loopR_step gRow49_0 grstep_49_1
set_option maxRecDepth 16384 in
private theorem gState49 : runGapDp18 (bins18For 1) 49 919 = g_49 :=
  runGapDp18_oneBin_of_loopR gState48 gnonempty_49 gactive_49 gsurv_49 gcoeffs_49 gRow49_1 gfin_49
set_option maxRecDepth 16384 in
private theorem gRow50_0 : addGapBin18.loopR g_49 50 1 gpref_50_0 g_49 = gr_50_0 :=
  grstep_50_0
set_option maxRecDepth 16384 in
private theorem gRow50_1 : addGapBin18.loopR g_49 50 1 gpref_50_1 g_49 = gr_50_1 :=
  gap_loopR_step gRow50_0 grstep_50_1
set_option maxRecDepth 16384 in
private theorem gState50 : runGapDp18 (bins18For 1) 50 919 = g_50 :=
  runGapDp18_oneBin_of_loopR gState49 gnonempty_50 gactive_50 gsurv_50 gcoeffs_50 gRow50_1 gfin_50
set_option maxRecDepth 16384 in
private theorem gRow51_0 : addGapBin18.loopR g_50 51 1 gpref_51_0 g_50 = gr_51_0 :=
  grstep_51_0
set_option maxRecDepth 16384 in
private theorem gRow51_1 : addGapBin18.loopR g_50 51 1 gpref_51_1 g_50 = gr_51_1 :=
  gap_loopR_step gRow51_0 grstep_51_1
set_option maxRecDepth 16384 in
private theorem gState51 : runGapDp18 (bins18For 1) 51 919 = g_51 :=
  runGapDp18_oneBin_of_loopR gState50 gnonempty_51 gactive_51 gsurv_51 gcoeffs_51 gRow51_1 gfin_51
set_option maxRecDepth 16384 in
private theorem gRow52_0 : addGapBin18.loopR g_51 52 1 gpref_52_0 g_51 = gr_52_0 :=
  grstep_52_0
set_option maxRecDepth 16384 in
private theorem gRow52_1 : addGapBin18.loopR g_51 52 1 gpref_52_1 g_51 = gr_52_1 :=
  gap_loopR_step gRow52_0 grstep_52_1
set_option maxRecDepth 16384 in
private theorem gState52 : runGapDp18 (bins18For 1) 52 919 = g_52 :=
  runGapDp18_oneBin_of_loopR gState51 gnonempty_52 gactive_52 gsurv_52 gcoeffs_52 gRow52_1 gfin_52
set_option maxRecDepth 16384 in
private theorem gRow53_0 : addGapBin18.loopR g_52 53 1 gpref_53_0 g_52 = gr_53_0 :=
  grstep_53_0
set_option maxRecDepth 16384 in
private theorem gRow53_1 : addGapBin18.loopR g_52 53 1 gpref_53_1 g_52 = gr_53_1 :=
  gap_loopR_step gRow53_0 grstep_53_1
set_option maxRecDepth 16384 in
private theorem gState53 : runGapDp18 (bins18For 1) 53 919 = g_53 :=
  runGapDp18_oneBin_of_loopR gState52 gnonempty_53 gactive_53 gsurv_53 gcoeffs_53 gRow53_1 gfin_53
set_option maxRecDepth 16384 in
private theorem gRow54_0 : addGapBin18.loopR g_53 54 1 gpref_54_0 g_53 = gr_54_0 :=
  grstep_54_0
set_option maxRecDepth 16384 in
private theorem gRow54_1 : addGapBin18.loopR g_53 54 1 gpref_54_1 g_53 = gr_54_1 :=
  gap_loopR_step gRow54_0 grstep_54_1
set_option maxRecDepth 16384 in
private theorem gState54 : runGapDp18 (bins18For 1) 54 919 = g_54 :=
  runGapDp18_oneBin_of_loopR gState53 gnonempty_54 gactive_54 gsurv_54 gcoeffs_54 gRow54_1 gfin_54
set_option maxRecDepth 16384 in
private theorem gRow55_0 : addGapBin18.loopR g_54 55 1 gpref_55_0 g_54 = gr_55_0 :=
  grstep_55_0
set_option maxRecDepth 16384 in
private theorem gRow55_1 : addGapBin18.loopR g_54 55 1 gpref_55_1 g_54 = gr_55_1 :=
  gap_loopR_step gRow55_0 grstep_55_1
set_option maxRecDepth 16384 in
private theorem gState55 : runGapDp18 (bins18For 1) 55 919 = g_55 :=
  runGapDp18_oneBin_of_loopR gState54 gnonempty_55 gactive_55 gsurv_55 gcoeffs_55 gRow55_1 gfin_55
set_option maxRecDepth 16384 in
private theorem gRow56_0 : addGapBin18.loopR g_55 56 1 gpref_56_0 g_55 = gr_56_0 :=
  grstep_56_0
set_option maxRecDepth 16384 in
private theorem gRow56_1 : addGapBin18.loopR g_55 56 1 gpref_56_1 g_55 = gr_56_1 :=
  gap_loopR_step gRow56_0 grstep_56_1
set_option maxRecDepth 16384 in
private theorem gState56 : runGapDp18 (bins18For 1) 56 919 = g_56 :=
  runGapDp18_oneBin_of_loopR gState55 gnonempty_56 gactive_56 gsurv_56 gcoeffs_56 gRow56_1 gfin_56
set_option maxRecDepth 16384 in
private theorem gRow57_0 : addGapBin18.loopR g_56 57 1 gpref_57_0 g_56 = gr_57_0 :=
  grstep_57_0
set_option maxRecDepth 16384 in
private theorem gRow57_1 : addGapBin18.loopR g_56 57 1 gpref_57_1 g_56 = gr_57_1 :=
  gap_loopR_step gRow57_0 grstep_57_1
set_option maxRecDepth 16384 in
private theorem gState57 : runGapDp18 (bins18For 1) 57 919 = g_57 :=
  runGapDp18_oneBin_of_loopR gState56 gnonempty_57 gactive_57 gsurv_57 gcoeffs_57 gRow57_1 gfin_57
set_option maxRecDepth 16384 in
private theorem gRow58_0 : addGapBin18.loopR g_57 58 1 gpref_58_0 g_57 = gr_58_0 :=
  grstep_58_0
set_option maxRecDepth 16384 in
private theorem gRow58_1 : addGapBin18.loopR g_57 58 1 gpref_58_1 g_57 = gr_58_1 :=
  gap_loopR_step gRow58_0 grstep_58_1
set_option maxRecDepth 16384 in
private theorem gState58 : runGapDp18 (bins18For 1) 58 919 = g_58 :=
  runGapDp18_oneBin_of_loopR gState57 gnonempty_58 gactive_58 gsurv_58 gcoeffs_58 gRow58_1 gfin_58
set_option maxRecDepth 16384 in
private theorem gRow59_0 : addGapBin18.loopR g_58 59 1 gpref_59_0 g_58 = gr_59_0 :=
  grstep_59_0
set_option maxRecDepth 16384 in
private theorem gRow59_1 : addGapBin18.loopR g_58 59 1 gpref_59_1 g_58 = gr_59_1 :=
  gap_loopR_step gRow59_0 grstep_59_1
set_option maxRecDepth 16384 in
private theorem gState59 : runGapDp18 (bins18For 1) 59 919 = g_59 :=
  runGapDp18_oneBin_of_loopR gState58 gnonempty_59 gactive_59 gsurv_59 gcoeffs_59 gRow59_1 gfin_59
set_option maxRecDepth 16384 in
private theorem gRow60_0 : addGapBin18.loopR g_59 60 1 gpref_60_0 g_59 = gr_60_0 :=
  grstep_60_0
set_option maxRecDepth 16384 in
private theorem gRow60_1 : addGapBin18.loopR g_59 60 1 gpref_60_1 g_59 = gr_60_1 :=
  gap_loopR_step gRow60_0 grstep_60_1
set_option maxRecDepth 16384 in
private theorem gState60 : runGapDp18 (bins18For 1) 60 919 = g_60 :=
  runGapDp18_oneBin_of_loopR gState59 gnonempty_60 gactive_60 gsurv_60 gcoeffs_60 gRow60_1 gfin_60
set_option maxRecDepth 16384 in
private theorem gRow61_0 : addGapBin18.loopR g_60 61 1 gpref_61_0 g_60 = gr_61_0 :=
  grstep_61_0
set_option maxRecDepth 16384 in
private theorem gRow61_1 : addGapBin18.loopR g_60 61 1 gpref_61_1 g_60 = gr_61_1 :=
  gap_loopR_step gRow61_0 grstep_61_1
set_option maxRecDepth 16384 in
private theorem gState61 : runGapDp18 (bins18For 1) 61 919 = g_61 :=
  runGapDp18_oneBin_of_loopR gState60 gnonempty_61 gactive_61 gsurv_61 gcoeffs_61 gRow61_1 gfin_61
set_option maxRecDepth 16384 in
private theorem gRow62_0 : addGapBin18.loopR g_61 62 1 gpref_62_0 g_61 = gr_62_0 :=
  grstep_62_0
set_option maxRecDepth 16384 in
private theorem gRow62_1 : addGapBin18.loopR g_61 62 1 gpref_62_1 g_61 = gr_62_1 :=
  gap_loopR_step gRow62_0 grstep_62_1
set_option maxRecDepth 16384 in
private theorem gState62 : runGapDp18 (bins18For 1) 62 919 = g_62 :=
  runGapDp18_oneBin_of_loopR gState61 gnonempty_62 gactive_62 gsurv_62 gcoeffs_62 gRow62_1 gfin_62
set_option maxRecDepth 16384 in
private theorem gRow63_0 : addGapBin18.loopR g_62 63 1 gpref_63_0 g_62 = gr_63_0 :=
  grstep_63_0
set_option maxRecDepth 16384 in
private theorem gRow63_1 : addGapBin18.loopR g_62 63 1 gpref_63_1 g_62 = gr_63_1 :=
  gap_loopR_step gRow63_0 grstep_63_1
set_option maxRecDepth 16384 in
private theorem gState63 : runGapDp18 (bins18For 1) 63 919 = g_63 :=
  runGapDp18_oneBin_of_loopR gState62 gnonempty_63 gactive_63 gsurv_63 gcoeffs_63 gRow63_1 gfin_63
set_option maxRecDepth 16384 in
private theorem gState64 : runGapDp18 (bins18For 1) 64 919 = g_64 :=
  runGapDp18_step (by decide) gState63 gstep_64
set_option maxRecDepth 16384 in
private theorem gState65 : runGapDp18 (bins18For 1) 65 919 = g_65 :=
  runGapDp18_step (by decide) gState64 gstep_65
set_option maxRecDepth 16384 in
private theorem gState66 : runGapDp18 (bins18For 1) 66 919 = g_66 :=
  runGapDp18_step (by decide) gState65 gstep_66
set_option maxRecDepth 16384 in
private theorem gState67 : runGapDp18 (bins18For 1) 67 919 = g_67 :=
  runGapDp18_step (by decide) gState66 gstep_67
set_option maxRecDepth 16384 in
private theorem gState68 : runGapDp18 (bins18For 1) 68 919 = g_68 :=
  runGapDp18_step (by decide) gState67 gstep_68
set_option maxRecDepth 16384 in
private theorem gState69 : runGapDp18 (bins18For 1) 69 919 = g_69 :=
  runGapDp18_step (by decide) gState68 gstep_69
set_option maxRecDepth 16384 in
private theorem gState70 : runGapDp18 (bins18For 1) 70 919 = g_70 :=
  runGapDp18_step (by decide) gState69 gstep_70
set_option maxRecDepth 16384 in
private theorem gState71 : runGapDp18 (bins18For 1) 71 919 = g_71 :=
  runGapDp18_step (by decide) gState70 gstep_71
set_option maxRecDepth 16384 in
private theorem gState72 : runGapDp18 (bins18For 1) 72 919 = g_72 :=
  runGapDp18_step (by decide) gState71 gstep_72
set_option maxRecDepth 16384 in
private theorem gState73 : runGapDp18 (bins18For 1) 73 919 = g_73 :=
  runGapDp18_step (by decide) gState72 gstep_73
set_option maxRecDepth 16384 in
private theorem gState74 : runGapDp18 (bins18For 1) 74 919 = g_74 :=
  runGapDp18_step (by decide) gState73 gstep_74
set_option maxRecDepth 16384 in
private theorem gState75 : runGapDp18 (bins18For 1) 75 919 = g_75 :=
  runGapDp18_step (by decide) gState74 gstep_75
set_option maxRecDepth 16384 in
private theorem gState76 : runGapDp18 (bins18For 1) 76 919 = g_76 :=
  runGapDp18_step (by decide) gState75 gstep_76
set_option maxRecDepth 16384 in
private theorem gState77 : runGapDp18 (bins18For 1) 77 919 = g_77 :=
  runGapDp18_step (by decide) gState76 gstep_77
set_option maxRecDepth 16384 in
private theorem gState78 : runGapDp18 (bins18For 1) 78 919 = g_78 :=
  runGapDp18_step (by decide) gState77 gstep_78
set_option maxRecDepth 16384 in
private theorem gState79 : runGapDp18 (bins18For 1) 79 919 = g_79 :=
  runGapDp18_step (by decide) gState78 gstep_79
set_option maxRecDepth 16384 in
private theorem gState80 : runGapDp18 (bins18For 1) 80 919 = g_80 :=
  runGapDp18_step (by decide) gState79 gstep_80
set_option maxRecDepth 16384 in
private theorem gState81 : runGapDp18 (bins18For 1) 81 919 = g_81 :=
  runGapDp18_step (by decide) gState80 gstep_81
set_option maxRecDepth 16384 in
private theorem gState82 : runGapDp18 (bins18For 1) 82 919 = g_82 :=
  runGapDp18_step (by decide) gState81 gstep_82
set_option maxRecDepth 16384 in
private theorem gState83 : runGapDp18 (bins18For 1) 83 919 = g_83 :=
  runGapDp18_step (by decide) gState82 gstep_83
set_option maxRecDepth 16384 in
private theorem gState84 : runGapDp18 (bins18For 1) 84 919 = g_84 :=
  runGapDp18_step (by decide) gState83 gstep_84
set_option maxRecDepth 16384 in
private theorem gState85 : runGapDp18 (bins18For 1) 85 919 = g_85 :=
  runGapDp18_step (by decide) gState84 gstep_85
set_option maxRecDepth 16384 in
private theorem gState86 : runGapDp18 (bins18For 1) 86 919 = g_86 :=
  runGapDp18_step (by decide) gState85 gstep_86
set_option maxRecDepth 16384 in
private theorem gState87 : runGapDp18 (bins18For 1) 87 919 = g_87 :=
  runGapDp18_step (by decide) gState86 gstep_87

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

-- Each remaining cell has its own checkpoint. No intervening bins are recomputed.
set_option maxRecDepth 16384 in
private theorem sweep73 :
    checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
      2 961 WeightMode.linear [Chunk16Internal.c73] 144
      TrajT2.g_144 TrajT2.c_144 [(144, 240)] = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem cell73 :
    OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) Chunk16Internal.c73 :=
  checkPlainSweepCerts_sound (grid := SharedDataInternal.sharedGrid2) (si := 2)
    (md := WeightMode.linear) (certs := [Chunk16Internal.c73])
    (by decide) noPruned_ch16 144 TrajT2.g_144 TrajT2.c_144 [(144, 240)]
    TrajT2.g_144_eq TrajT2.c_144_eq sweep73 Chunk16Internal.c73 (List.mem_singleton.mpr rfl) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem sweep74 :
    checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
      2 961 WeightMode.linear [Chunk16Internal.c74] 145
      TrajT2.g_145 TrajT2.c_145 [(145, 241)] = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem cell74 :
    OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) Chunk16Internal.c74 :=
  checkPlainSweepCerts_sound (grid := SharedDataInternal.sharedGrid2) (si := 2)
    (md := WeightMode.linear) (certs := [Chunk16Internal.c74])
    (by decide) noPruned_ch16 145 TrajT2.g_145 TrajT2.c_145 [(145, 241)]
    TrajT2.g_145_eq TrajT2.c_145_eq sweep74 Chunk16Internal.c74 (List.mem_singleton.mpr rfl) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem sweep75 :
    checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
      2 961 WeightMode.linear [Chunk16Internal.c75] 147
      TrajT2.g_147 TrajT2.c_147 [(147, 242)] = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem cell75 :
    OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) Chunk16Internal.c75 :=
  checkPlainSweepCerts_sound (grid := SharedDataInternal.sharedGrid2) (si := 2)
    (md := WeightMode.linear) (certs := [Chunk16Internal.c75])
    (by decide) noPruned_ch16 147 TrajT2.g_147 TrajT2.c_147 [(147, 242)]
    TrajT2.g_147_eq TrajT2.c_147_eq sweep75 Chunk16Internal.c75 (List.mem_singleton.mpr rfl) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem sweep76 :
    checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
      2 961 WeightMode.linear [Chunk16Internal.c76] 149
      TrajT2.g_149 TrajT2.c_149 [(149, 243)] = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem cell76 :
    OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) Chunk16Internal.c76 :=
  checkPlainSweepCerts_sound (grid := SharedDataInternal.sharedGrid2) (si := 2)
    (md := WeightMode.linear) (certs := [Chunk16Internal.c76])
    (by decide) noPruned_ch16 149 TrajT2.g_149 TrajT2.c_149 [(149, 243)]
    TrajT2.g_149_eq TrajT2.c_149_eq sweep76 Chunk16Internal.c76 (List.mem_singleton.mpr rfl) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem sweep77 :
    checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
      2 961 WeightMode.linear [Chunk16Internal.c77] 151
      TrajT2.g_151 TrajT2.c_151 [(151, 244)] = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem cell77 :
    OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) Chunk16Internal.c77 :=
  checkPlainSweepCerts_sound (grid := SharedDataInternal.sharedGrid2) (si := 2)
    (md := WeightMode.linear) (certs := [Chunk16Internal.c77])
    (by decide) noPruned_ch16 151 TrajT2.g_151 TrajT2.c_151 [(151, 244)]
    TrajT2.g_151_eq TrajT2.c_151_eq sweep77 Chunk16Internal.c77 (List.mem_singleton.mpr rfl) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem sweep78 :
    checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
      2 961 WeightMode.linear [Chunk16Internal.c78] 153
      TrajT2.g_153 TrajT2.c_153 [(153, 245)] = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem cell78 :
    OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) Chunk16Internal.c78 :=
  checkPlainSweepCerts_sound (grid := SharedDataInternal.sharedGrid2) (si := 2)
    (md := WeightMode.linear) (certs := [Chunk16Internal.c78])
    (by decide) noPruned_ch16 153 TrajT2.g_153 TrajT2.c_153 [(153, 245)]
    TrajT2.g_153_eq TrajT2.c_153_eq sweep78 Chunk16Internal.c78 (List.mem_singleton.mpr rfl) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem sweep79 :
    checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
      2 961 WeightMode.linear [Chunk16Internal.c79] 155
      TrajT2.g_155 TrajT2.c_155 [(155, 246)] = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem cell79 :
    OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) Chunk16Internal.c79 :=
  checkPlainSweepCerts_sound (grid := SharedDataInternal.sharedGrid2) (si := 2)
    (md := WeightMode.linear) (certs := [Chunk16Internal.c79])
    (by decide) noPruned_ch16 155 TrajT2.g_155 TrajT2.c_155 [(155, 246)]
    TrajT2.g_155_eq TrajT2.c_155_eq sweep79 Chunk16Internal.c79 (List.mem_singleton.mpr rfl) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem sweep80 :
    checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
      2 961 WeightMode.linear [Chunk16Internal.c80] 157
      TrajT2.g_157 TrajT2.c_157 [(157, 247)] = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem cell80 :
    OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) Chunk16Internal.c80 :=
  checkPlainSweepCerts_sound (grid := SharedDataInternal.sharedGrid2) (si := 2)
    (md := WeightMode.linear) (certs := [Chunk16Internal.c80])
    (by decide) noPruned_ch16 157 TrajT2.g_157 TrajT2.c_157 [(157, 247)]
    TrajT2.g_157_eq TrajT2.c_157_eq sweep80 Chunk16Internal.c80 (List.mem_singleton.mpr rfl) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem sweep81 :
    checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
      2 961 WeightMode.linear [Chunk16Internal.c81] 159
      TrajT2.g_159 TrajT2.c_159 [(159, 248)] = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem cell81 :
    OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) Chunk16Internal.c81 :=
  checkPlainSweepCerts_sound (grid := SharedDataInternal.sharedGrid2) (si := 2)
    (md := WeightMode.linear) (certs := [Chunk16Internal.c81])
    (by decide) noPruned_ch16 159 TrajT2.g_159 TrajT2.c_159 [(159, 248)]
    TrajT2.g_159_eq TrajT2.c_159_eq sweep81 Chunk16Internal.c81 (List.mem_singleton.mpr rfl) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem sweep82 :
    checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
      2 961 WeightMode.linear [Chunk16Internal.c82] 161
      TrajT2.g_161 TrajT2.c_161 [(161, 249)] = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem cell82 :
    OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) Chunk16Internal.c82 :=
  checkPlainSweepCerts_sound (grid := SharedDataInternal.sharedGrid2) (si := 2)
    (md := WeightMode.linear) (certs := [Chunk16Internal.c82])
    (by decide) noPruned_ch16 161 TrajT2.g_161 TrajT2.c_161 [(161, 249)]
    TrajT2.g_161_eq TrajT2.c_161_eq sweep82 Chunk16Internal.c82 (List.mem_singleton.mpr rfl) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem sweep83 :
    checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
      2 961 WeightMode.linear [Chunk16Internal.c83] 163
      TrajT2.g_163 TrajT2.c_163 [(163, 250)] = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem cell83 :
    OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) Chunk16Internal.c83 :=
  checkPlainSweepCerts_sound (grid := SharedDataInternal.sharedGrid2) (si := 2)
    (md := WeightMode.linear) (certs := [Chunk16Internal.c83])
    (by decide) noPruned_ch16 163 TrajT2.g_163 TrajT2.c_163 [(163, 250)]
    TrajT2.g_163_eq TrajT2.c_163_eq sweep83 Chunk16Internal.c83 (List.mem_singleton.mpr rfl) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem sweep84 :
    checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
      2 961 WeightMode.linear [Chunk16Internal.c84] 165
      TrajT2.g_165 TrajT2.c_165 [(165, 251)] = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem cell84 :
    OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) Chunk16Internal.c84 :=
  checkPlainSweepCerts_sound (grid := SharedDataInternal.sharedGrid2) (si := 2)
    (md := WeightMode.linear) (certs := [Chunk16Internal.c84])
    (by decide) noPruned_ch16 165 TrajT2.g_165 TrajT2.c_165 [(165, 251)]
    TrajT2.g_165_eq TrajT2.c_165_eq sweep84 Chunk16Internal.c84 (List.mem_singleton.mpr rfl) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem sweep85 :
    checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
      2 961 WeightMode.linear [Chunk16Internal.c85] 167
      TrajT2.g_167 TrajT2.c_167 [(167, 252)] = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem cell85 :
    OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) Chunk16Internal.c85 :=
  checkPlainSweepCerts_sound (grid := SharedDataInternal.sharedGrid2) (si := 2)
    (md := WeightMode.linear) (certs := [Chunk16Internal.c85])
    (by decide) noPruned_ch16 167 TrajT2.g_167 TrajT2.c_167 [(167, 252)]
    TrajT2.g_167_eq TrajT2.c_167_eq sweep85 Chunk16Internal.c85 (List.mem_singleton.mpr rfl) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem sweep86 :
    checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
      2 961 WeightMode.linear [Chunk16Internal.c86] 168
      TrajT2.g_168 TrajT2.c_168 [(168, 253)] = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem cell86 :
    OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) Chunk16Internal.c86 :=
  checkPlainSweepCerts_sound (grid := SharedDataInternal.sharedGrid2) (si := 2)
    (md := WeightMode.linear) (certs := [Chunk16Internal.c86])
    (by decide) noPruned_ch16 168 TrajT2.g_168 TrajT2.c_168 [(168, 253)]
    TrajT2.g_168_eq TrajT2.c_168_eq sweep86 Chunk16Internal.c86 (List.mem_singleton.mpr rfl) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem sweep87 :
    checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab
      2 961 WeightMode.linear [Chunk16Internal.c87] 170
      TrajT2.g_170 TrajT2.c_170 [(170, 254)] = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem cell87 :
    OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) Chunk16Internal.c87 :=
  checkPlainSweepCerts_sound (grid := SharedDataInternal.sharedGrid2) (si := 2)
    (md := WeightMode.linear) (certs := [Chunk16Internal.c87])
    (by decide) noPruned_ch16 170 TrajT2.g_170 TrajT2.c_170 [(170, 254)]
    TrajT2.g_170_eq TrajT2.c_170_eq sweep87 Chunk16Internal.c87 (List.mem_singleton.mpr rfl) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem sweep88 :
    checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk16.dpTab
      1 919 WeightMode.linear [Chunk16Internal.c88] 86
      TrajT1Lo.g_86 TrajT1Lo.c_86 [(86, 255)] = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem cell88 :
    OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) Chunk16Internal.c88 :=
  checkPlainSweepCerts_sound (grid := sharedGridExt1) (si := 1)
    (md := WeightMode.linear) (certs := [Chunk16Internal.c88])
    (by decide) noPruned_ch16 86 TrajT1Lo.g_86 TrajT1Lo.c_86 [(86, 255)]
    gState86 cState86 sweep88 Chunk16Internal.c88 (List.mem_singleton.mpr rfl) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem sweep89 :
    checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk16.dpTab
      1 919 WeightMode.linear [Chunk16Internal.c89] 87
      TrajT1Lo.g_87 TrajT1Lo.c_87 [(87, 256)] = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem cell89 :
    OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) Chunk16Internal.c89 :=
  checkPlainSweepCerts_sound (grid := sharedGridExt1) (si := 1)
    (md := WeightMode.linear) (certs := [Chunk16Internal.c89])
    (by decide) noPruned_ch16 87 TrajT1Lo.g_87 TrajT1Lo.c_87 [(87, 256)]
    gState87 cState87 sweep89 Chunk16Internal.c89 (List.mem_singleton.mpr rfl) (by decide +kernel)

-- Split the published list itself so that membership covers every cell.
set_option maxRecDepth 16384 in
private theorem assemble (c : FiniteCellCert) (hc : c ∈ chunk16.certs) :
    OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := by
  have hSplit : chunk16.certs =
      ((chunk16.certs.drop 0).take 17 ++
      ((chunk16.certs.drop 17).take 22 ++
      ((chunk16.certs.drop 39).take 17 ++
      ((chunk16.certs.drop 56).take 17 ++
      [Chunk16Internal.c73,
       Chunk16Internal.c74,
       Chunk16Internal.c75,
       Chunk16Internal.c76,
       Chunk16Internal.c77,
       Chunk16Internal.c78,
       Chunk16Internal.c79,
       Chunk16Internal.c80,
       Chunk16Internal.c81,
       Chunk16Internal.c82,
       Chunk16Internal.c83,
       Chunk16Internal.c84,
       Chunk16Internal.c85,
       Chunk16Internal.c86,
       Chunk16Internal.c87,
       Chunk16Internal.c88,
       Chunk16Internal.c89])))) := by rfl
  rw [hSplit] at hc
  rcases List.mem_append.mp hc with h | hc
  · exact Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk16Slice1 c h
  rcases List.mem_append.mp hc with h | hc
  · exact Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk16Slice2 c h
  rcases List.mem_append.mp hc with h | hc
  · exact Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk16Slice3 c h
  rcases List.mem_append.mp hc with h | hc
  · exact Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk16Slice4 c h
  rcases List.mem_cons.mp hc with h | hc
  · subst c
    exact cell73
  rcases List.mem_cons.mp hc with h | hc
  · subst c
    exact cell74
  rcases List.mem_cons.mp hc with h | hc
  · subst c
    exact cell75
  rcases List.mem_cons.mp hc with h | hc
  · subst c
    exact cell76
  rcases List.mem_cons.mp hc with h | hc
  · subst c
    exact cell77
  rcases List.mem_cons.mp hc with h | hc
  · subst c
    exact cell78
  rcases List.mem_cons.mp hc with h | hc
  · subst c
    exact cell79
  rcases List.mem_cons.mp hc with h | hc
  · subst c
    exact cell80
  rcases List.mem_cons.mp hc with h | hc
  · subst c
    exact cell81
  rcases List.mem_cons.mp hc with h | hc
  · subst c
    exact cell82
  rcases List.mem_cons.mp hc with h | hc
  · subst c
    exact cell83
  rcases List.mem_cons.mp hc with h | hc
  · subst c
    exact cell84
  rcases List.mem_cons.mp hc with h | hc
  · subst c
    exact cell85
  rcases List.mem_cons.mp hc with h | hc
  · subst c
    exact cell86
  rcases List.mem_cons.mp hc with h | hc
  · subst c
    exact cell87
  rcases List.mem_cons.mp hc with h | hc
  · subst c
    exact cell88
  rcases List.mem_cons.mp hc with h | hc
  · subst c
    exact cell89
  cases hc

end CompleteBlockSixteen
end BuchstabSwitchingK2.FiniteSlabs

open BuchstabSwitchingK2.FiniteSlabs

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk16Slice5 :
  (∀ c ∈ (BuchstabSwitchingK2.FiniteSlabs.chunk16.certs.drop 73).take 17,
  BuchstabSwitchingK2.FiniteSlabs.OrdCellCertOK BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt BuchstabSwitchingK2.FiniteSlabs.chunk16.dpTab (fun _ => 0) c) := by
  intro c hc
  have hc' : c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk16.certs := by
    exact List.mem_of_mem_drop (List.mem_of_mem_take hc)
  exact BuchstabSwitchingK2.FiniteSlabs.CompleteBlockSixteen.assemble c hc'
