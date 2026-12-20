import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks.HighCount1

namespace BuchstabSwitchingK2.FiniteSlabs
namespace K2Combined.High
open TrajT1Hi

set_option maxRecDepth 16384 in
theorem cSeg64_2 : addCountBin18.loopR c_63 64 1 cpref_64_2 c_63 = cr_64_2 :=
  cnt_loopR_step cSeg64_1 crstep_64_2

set_option maxRecDepth 16384 in
theorem cSeg64_3 : addCountBin18.loopR c_63 64 1 cpref_64_3 c_63 = c_64 :=
  cnt_loopR_step cSeg64_2 crstep_64_3

set_option maxRecDepth 16384 in
theorem c64 : runCountDp18 (bins18For 1) 64 1962 = c_64 :=
  runCountDp18_oneBin_of_loopR c63 cnonempty_64 crmax_64 ccoeffs_64 cSeg64_3

set_option maxRecDepth 16384 in
theorem cSeg65_0 : addCountBin18.loopR c_64 65 1 cpref_65_0 c_64 = cr_65_0 :=
  crstep_65_0

set_option maxRecDepth 16384 in
theorem cSeg65_1 : addCountBin18.loopR c_64 65 1 cpref_65_1 c_64 = cr_65_1 :=
  cnt_loopR_step cSeg65_0 crstep_65_1

set_option maxRecDepth 16384 in
theorem cSeg65_2 : addCountBin18.loopR c_64 65 1 cpref_65_2 c_64 = cr_65_2 :=
  cnt_loopR_step cSeg65_1 crstep_65_2

set_option maxRecDepth 16384 in
theorem cSeg65_3 : addCountBin18.loopR c_64 65 1 cpref_65_3 c_64 = c_65 :=
  cnt_loopR_step cSeg65_2 crstep_65_3

set_option maxRecDepth 16384 in
theorem c65 : runCountDp18 (bins18For 1) 65 1962 = c_65 :=
  runCountDp18_oneBin_of_loopR c64 cnonempty_65 crmax_65 ccoeffs_65 cSeg65_3

set_option maxRecDepth 16384 in
theorem cSeg66_0 : addCountBin18.loopR c_65 66 1 cpref_66_0 c_65 = cr_66_0 :=
  crstep_66_0

set_option maxRecDepth 16384 in
theorem cSeg66_1 : addCountBin18.loopR c_65 66 1 cpref_66_1 c_65 = cr_66_1 :=
  cnt_loopR_step cSeg66_0 crstep_66_1

set_option maxRecDepth 16384 in
theorem cSeg66_2 : addCountBin18.loopR c_65 66 1 cpref_66_2 c_65 = cr_66_2 :=
  cnt_loopR_step cSeg66_1 crstep_66_2

set_option maxRecDepth 16384 in
theorem cSeg66_3 : addCountBin18.loopR c_65 66 1 cpref_66_3 c_65 = c_66 :=
  cnt_loopR_step cSeg66_2 crstep_66_3

set_option maxRecDepth 16384 in
theorem c66 : runCountDp18 (bins18For 1) 66 1962 = c_66 :=
  runCountDp18_oneBin_of_loopR c65 cnonempty_66 crmax_66 ccoeffs_66 cSeg66_3

set_option maxRecDepth 16384 in
theorem cSeg67_0 : addCountBin18.loopR c_66 67 1 cpref_67_0 c_66 = cr_67_0 :=
  crstep_67_0

set_option maxRecDepth 16384 in
theorem cSeg67_1 : addCountBin18.loopR c_66 67 1 cpref_67_1 c_66 = cr_67_1 :=
  cnt_loopR_step cSeg67_0 crstep_67_1

set_option maxRecDepth 16384 in
theorem cSeg67_2 : addCountBin18.loopR c_66 67 1 cpref_67_2 c_66 = cr_67_2 :=
  cnt_loopR_step cSeg67_1 crstep_67_2

set_option maxRecDepth 16384 in
theorem cSeg67_3 : addCountBin18.loopR c_66 67 1 cpref_67_3 c_66 = c_67 :=
  cnt_loopR_step cSeg67_2 crstep_67_3

set_option maxRecDepth 16384 in
theorem c67 : runCountDp18 (bins18For 1) 67 1962 = c_67 :=
  runCountDp18_oneBin_of_loopR c66 cnonempty_67 crmax_67 ccoeffs_67 cSeg67_3

set_option maxRecDepth 16384 in
theorem cSeg68_0 : addCountBin18.loopR c_67 68 1 cpref_68_0 c_67 = cr_68_0 :=
  crstep_68_0

set_option maxRecDepth 16384 in
theorem cSeg68_1 : addCountBin18.loopR c_67 68 1 cpref_68_1 c_67 = cr_68_1 :=
  cnt_loopR_step cSeg68_0 crstep_68_1

set_option maxRecDepth 16384 in
theorem cSeg68_2 : addCountBin18.loopR c_67 68 1 cpref_68_2 c_67 = cr_68_2 :=
  cnt_loopR_step cSeg68_1 crstep_68_2

set_option maxRecDepth 16384 in
theorem cSeg68_3 : addCountBin18.loopR c_67 68 1 cpref_68_3 c_67 = c_68 :=
  cnt_loopR_step cSeg68_2 crstep_68_3

set_option maxRecDepth 16384 in
theorem c68 : runCountDp18 (bins18For 1) 68 1962 = c_68 :=
  runCountDp18_oneBin_of_loopR c67 cnonempty_68 crmax_68 ccoeffs_68 cSeg68_3

set_option maxRecDepth 16384 in
theorem cSeg69_0 : addCountBin18.loopR c_68 69 1 cpref_69_0 c_68 = cr_69_0 :=
  crstep_69_0

set_option maxRecDepth 16384 in
theorem cSeg69_1 : addCountBin18.loopR c_68 69 1 cpref_69_1 c_68 = cr_69_1 :=
  cnt_loopR_step cSeg69_0 crstep_69_1

set_option maxRecDepth 16384 in
theorem cSeg69_2 : addCountBin18.loopR c_68 69 1 cpref_69_2 c_68 = cr_69_2 :=
  cnt_loopR_step cSeg69_1 crstep_69_2

set_option maxRecDepth 16384 in
theorem cSeg69_3 : addCountBin18.loopR c_68 69 1 cpref_69_3 c_68 = c_69 :=
  cnt_loopR_step cSeg69_2 crstep_69_3

set_option maxRecDepth 16384 in
theorem c69 : runCountDp18 (bins18For 1) 69 1962 = c_69 :=
  runCountDp18_oneBin_of_loopR c68 cnonempty_69 crmax_69 ccoeffs_69 cSeg69_3

set_option maxRecDepth 16384 in
theorem cSeg70_0 : addCountBin18.loopR c_69 70 1 cpref_70_0 c_69 = cr_70_0 :=
  crstep_70_0

set_option maxRecDepth 16384 in
theorem cSeg70_1 : addCountBin18.loopR c_69 70 1 cpref_70_1 c_69 = cr_70_1 :=
  cnt_loopR_step cSeg70_0 crstep_70_1

set_option maxRecDepth 16384 in
theorem cSeg70_2 : addCountBin18.loopR c_69 70 1 cpref_70_2 c_69 = cr_70_2 :=
  cnt_loopR_step cSeg70_1 crstep_70_2

set_option maxRecDepth 16384 in
theorem cSeg70_3 : addCountBin18.loopR c_69 70 1 cpref_70_3 c_69 = c_70 :=
  cnt_loopR_step cSeg70_2 crstep_70_3

set_option maxRecDepth 16384 in
theorem c70 : runCountDp18 (bins18For 1) 70 1962 = c_70 :=
  runCountDp18_oneBin_of_loopR c69 cnonempty_70 crmax_70 ccoeffs_70 cSeg70_3

set_option maxRecDepth 16384 in
theorem cSeg71_0 : addCountBin18.loopR c_70 71 1 cpref_71_0 c_70 = cr_71_0 :=
  crstep_71_0

set_option maxRecDepth 16384 in
theorem cSeg71_1 : addCountBin18.loopR c_70 71 1 cpref_71_1 c_70 = cr_71_1 :=
  cnt_loopR_step cSeg71_0 crstep_71_1

set_option maxRecDepth 16384 in
theorem cSeg71_2 : addCountBin18.loopR c_70 71 1 cpref_71_2 c_70 = cr_71_2 :=
  cnt_loopR_step cSeg71_1 crstep_71_2

set_option maxRecDepth 16384 in
theorem cSeg71_3 : addCountBin18.loopR c_70 71 1 cpref_71_3 c_70 = c_71 :=
  cnt_loopR_step cSeg71_2 crstep_71_3

set_option maxRecDepth 16384 in
theorem c71 : runCountDp18 (bins18For 1) 71 1962 = c_71 :=
  runCountDp18_oneBin_of_loopR c70 cnonempty_71 crmax_71 ccoeffs_71 cSeg71_3

set_option maxRecDepth 16384 in
theorem cSeg72_0 : addCountBin18.loopR c_71 72 1 cpref_72_0 c_71 = cr_72_0 :=
  crstep_72_0

set_option maxRecDepth 16384 in
theorem cSeg72_1 : addCountBin18.loopR c_71 72 1 cpref_72_1 c_71 = cr_72_1 :=
  cnt_loopR_step cSeg72_0 crstep_72_1

set_option maxRecDepth 16384 in
theorem cSeg72_2 : addCountBin18.loopR c_71 72 1 cpref_72_2 c_71 = cr_72_2 :=
  cnt_loopR_step cSeg72_1 crstep_72_2

set_option maxRecDepth 16384 in
theorem cSeg72_3 : addCountBin18.loopR c_71 72 1 cpref_72_3 c_71 = c_72 :=
  cnt_loopR_step cSeg72_2 crstep_72_3

set_option maxRecDepth 16384 in
theorem c72 : runCountDp18 (bins18For 1) 72 1962 = c_72 :=
  runCountDp18_oneBin_of_loopR c71 cnonempty_72 crmax_72 ccoeffs_72 cSeg72_3

set_option maxRecDepth 16384 in
theorem cSeg73_0 : addCountBin18.loopR c_72 73 1 cpref_73_0 c_72 = cr_73_0 :=
  crstep_73_0

set_option maxRecDepth 16384 in
theorem cSeg73_1 : addCountBin18.loopR c_72 73 1 cpref_73_1 c_72 = cr_73_1 :=
  cnt_loopR_step cSeg73_0 crstep_73_1

set_option maxRecDepth 16384 in
theorem cSeg73_2 : addCountBin18.loopR c_72 73 1 cpref_73_2 c_72 = cr_73_2 :=
  cnt_loopR_step cSeg73_1 crstep_73_2

set_option maxRecDepth 16384 in
theorem cSeg73_3 : addCountBin18.loopR c_72 73 1 cpref_73_3 c_72 = c_73 :=
  cnt_loopR_step cSeg73_2 crstep_73_3

set_option maxRecDepth 16384 in
theorem c73 : runCountDp18 (bins18For 1) 73 1962 = c_73 :=
  runCountDp18_oneBin_of_loopR c72 cnonempty_73 crmax_73 ccoeffs_73 cSeg73_3

set_option maxRecDepth 16384 in
theorem cSeg74_0 : addCountBin18.loopR c_73 74 1 cpref_74_0 c_73 = cr_74_0 :=
  crstep_74_0

set_option maxRecDepth 16384 in
theorem cSeg74_1 : addCountBin18.loopR c_73 74 1 cpref_74_1 c_73 = cr_74_1 :=
  cnt_loopR_step cSeg74_0 crstep_74_1

set_option maxRecDepth 16384 in
theorem cSeg74_2 : addCountBin18.loopR c_73 74 1 cpref_74_2 c_73 = cr_74_2 :=
  cnt_loopR_step cSeg74_1 crstep_74_2

set_option maxRecDepth 16384 in
theorem cSeg74_3 : addCountBin18.loopR c_73 74 1 cpref_74_3 c_73 = c_74 :=
  cnt_loopR_step cSeg74_2 crstep_74_3

set_option maxRecDepth 16384 in
theorem c74 : runCountDp18 (bins18For 1) 74 1962 = c_74 :=
  runCountDp18_oneBin_of_loopR c73 cnonempty_74 crmax_74 ccoeffs_74 cSeg74_3

set_option maxRecDepth 16384 in
theorem cSeg75_0 : addCountBin18.loopR c_74 75 1 cpref_75_0 c_74 = cr_75_0 :=
  crstep_75_0

set_option maxRecDepth 16384 in
theorem cSeg75_1 : addCountBin18.loopR c_74 75 1 cpref_75_1 c_74 = cr_75_1 :=
  cnt_loopR_step cSeg75_0 crstep_75_1

set_option maxRecDepth 16384 in
theorem cSeg75_2 : addCountBin18.loopR c_74 75 1 cpref_75_2 c_74 = cr_75_2 :=
  cnt_loopR_step cSeg75_1 crstep_75_2

set_option maxRecDepth 16384 in
theorem cSeg75_3 : addCountBin18.loopR c_74 75 1 cpref_75_3 c_74 = c_75 :=
  cnt_loopR_step cSeg75_2 crstep_75_3

set_option maxRecDepth 16384 in
theorem c75 : runCountDp18 (bins18For 1) 75 1962 = c_75 :=
  runCountDp18_oneBin_of_loopR c74 cnonempty_75 crmax_75 ccoeffs_75 cSeg75_3

set_option maxRecDepth 16384 in
theorem cSeg76_0 : addCountBin18.loopR c_75 76 1 cpref_76_0 c_75 = cr_76_0 :=
  crstep_76_0

set_option maxRecDepth 16384 in
theorem cSeg76_1 : addCountBin18.loopR c_75 76 1 cpref_76_1 c_75 = cr_76_1 :=
  cnt_loopR_step cSeg76_0 crstep_76_1

set_option maxRecDepth 16384 in
theorem cSeg76_2 : addCountBin18.loopR c_75 76 1 cpref_76_2 c_75 = cr_76_2 :=
  cnt_loopR_step cSeg76_1 crstep_76_2

set_option maxRecDepth 16384 in
theorem cSeg76_3 : addCountBin18.loopR c_75 76 1 cpref_76_3 c_75 = c_76 :=
  cnt_loopR_step cSeg76_2 crstep_76_3

set_option maxRecDepth 16384 in
theorem c76 : runCountDp18 (bins18For 1) 76 1962 = c_76 :=
  runCountDp18_oneBin_of_loopR c75 cnonempty_76 crmax_76 ccoeffs_76 cSeg76_3

set_option maxRecDepth 16384 in
theorem cSeg77_0 : addCountBin18.loopR c_76 77 1 cpref_77_0 c_76 = cr_77_0 :=
  crstep_77_0

set_option maxRecDepth 16384 in
theorem cSeg77_1 : addCountBin18.loopR c_76 77 1 cpref_77_1 c_76 = cr_77_1 :=
  cnt_loopR_step cSeg77_0 crstep_77_1

set_option maxRecDepth 16384 in
theorem cSeg77_2 : addCountBin18.loopR c_76 77 1 cpref_77_2 c_76 = cr_77_2 :=
  cnt_loopR_step cSeg77_1 crstep_77_2

set_option maxRecDepth 16384 in
theorem cSeg77_3 : addCountBin18.loopR c_76 77 1 cpref_77_3 c_76 = c_77 :=
  cnt_loopR_step cSeg77_2 crstep_77_3

set_option maxRecDepth 16384 in
theorem c77 : runCountDp18 (bins18For 1) 77 1962 = c_77 :=
  runCountDp18_oneBin_of_loopR c76 cnonempty_77 crmax_77 ccoeffs_77 cSeg77_3

set_option maxRecDepth 16384 in
theorem cSeg78_0 : addCountBin18.loopR c_77 78 1 cpref_78_0 c_77 = cr_78_0 :=
  crstep_78_0

set_option maxRecDepth 16384 in
theorem cSeg78_1 : addCountBin18.loopR c_77 78 1 cpref_78_1 c_77 = cr_78_1 :=
  cnt_loopR_step cSeg78_0 crstep_78_1

set_option maxRecDepth 16384 in
theorem cSeg78_2 : addCountBin18.loopR c_77 78 1 cpref_78_2 c_77 = cr_78_2 :=
  cnt_loopR_step cSeg78_1 crstep_78_2

set_option maxRecDepth 16384 in
theorem cSeg78_3 : addCountBin18.loopR c_77 78 1 cpref_78_3 c_77 = c_78 :=
  cnt_loopR_step cSeg78_2 crstep_78_3

set_option maxRecDepth 16384 in
theorem c78 : runCountDp18 (bins18For 1) 78 1962 = c_78 :=
  runCountDp18_oneBin_of_loopR c77 cnonempty_78 crmax_78 ccoeffs_78 cSeg78_3

set_option maxRecDepth 16384 in
theorem cSeg79_0 : addCountBin18.loopR c_78 79 1 cpref_79_0 c_78 = cr_79_0 :=
  crstep_79_0

set_option maxRecDepth 16384 in
theorem cSeg79_1 : addCountBin18.loopR c_78 79 1 cpref_79_1 c_78 = cr_79_1 :=
  cnt_loopR_step cSeg79_0 crstep_79_1

set_option maxRecDepth 16384 in
theorem cSeg79_2 : addCountBin18.loopR c_78 79 1 cpref_79_2 c_78 = cr_79_2 :=
  cnt_loopR_step cSeg79_1 crstep_79_2

set_option maxRecDepth 16384 in
theorem cSeg79_3 : addCountBin18.loopR c_78 79 1 cpref_79_3 c_78 = c_79 :=
  cnt_loopR_step cSeg79_2 crstep_79_3

set_option maxRecDepth 16384 in
theorem c79 : runCountDp18 (bins18For 1) 79 1962 = c_79 :=
  runCountDp18_oneBin_of_loopR c78 cnonempty_79 crmax_79 ccoeffs_79 cSeg79_3

set_option maxRecDepth 16384 in
theorem cSeg80_0 : addCountBin18.loopR c_79 80 1 cpref_80_0 c_79 = cr_80_0 :=
  crstep_80_0

set_option maxRecDepth 16384 in
theorem cSeg80_1 : addCountBin18.loopR c_79 80 1 cpref_80_1 c_79 = cr_80_1 :=
  cnt_loopR_step cSeg80_0 crstep_80_1

set_option maxRecDepth 16384 in
theorem cSeg80_2 : addCountBin18.loopR c_79 80 1 cpref_80_2 c_79 = cr_80_2 :=
  cnt_loopR_step cSeg80_1 crstep_80_2

set_option maxRecDepth 16384 in
theorem cSeg80_3 : addCountBin18.loopR c_79 80 1 cpref_80_3 c_79 = c_80 :=
  cnt_loopR_step cSeg80_2 crstep_80_3

set_option maxRecDepth 16384 in
theorem c80 : runCountDp18 (bins18For 1) 80 1962 = c_80 :=
  runCountDp18_oneBin_of_loopR c79 cnonempty_80 crmax_80 ccoeffs_80 cSeg80_3

set_option maxRecDepth 16384 in
theorem cSeg81_0 : addCountBin18.loopR c_80 81 1 cpref_81_0 c_80 = cr_81_0 :=
  crstep_81_0

set_option maxRecDepth 16384 in
theorem cSeg81_1 : addCountBin18.loopR c_80 81 1 cpref_81_1 c_80 = cr_81_1 :=
  cnt_loopR_step cSeg81_0 crstep_81_1

set_option maxRecDepth 16384 in
theorem cSeg81_2 : addCountBin18.loopR c_80 81 1 cpref_81_2 c_80 = cr_81_2 :=
  cnt_loopR_step cSeg81_1 crstep_81_2

set_option maxRecDepth 16384 in
theorem cSeg81_3 : addCountBin18.loopR c_80 81 1 cpref_81_3 c_80 = c_81 :=
  cnt_loopR_step cSeg81_2 crstep_81_3

set_option maxRecDepth 16384 in
theorem c81 : runCountDp18 (bins18For 1) 81 1962 = c_81 :=
  runCountDp18_oneBin_of_loopR c80 cnonempty_81 crmax_81 ccoeffs_81 cSeg81_3

set_option maxRecDepth 16384 in
theorem cSeg82_0 : addCountBin18.loopR c_81 82 1 cpref_82_0 c_81 = cr_82_0 :=
  crstep_82_0

set_option maxRecDepth 16384 in
theorem cSeg82_1 : addCountBin18.loopR c_81 82 1 cpref_82_1 c_81 = cr_82_1 :=
  cnt_loopR_step cSeg82_0 crstep_82_1

set_option maxRecDepth 16384 in
theorem cSeg82_2 : addCountBin18.loopR c_81 82 1 cpref_82_2 c_81 = c_82 :=
  cnt_loopR_step cSeg82_1 crstep_82_2

set_option maxRecDepth 16384 in
theorem c82 : runCountDp18 (bins18For 1) 82 1962 = c_82 :=
  runCountDp18_oneBin_of_loopR c81 cnonempty_82 crmax_82 ccoeffs_82 cSeg82_2

set_option maxRecDepth 16384 in
theorem cSeg83_0 : addCountBin18.loopR c_82 83 1 cpref_83_0 c_82 = cr_83_0 :=
  crstep_83_0

set_option maxRecDepth 16384 in
theorem cSeg83_1 : addCountBin18.loopR c_82 83 1 cpref_83_1 c_82 = cr_83_1 :=
  cnt_loopR_step cSeg83_0 crstep_83_1

set_option maxRecDepth 16384 in
theorem cSeg83_2 : addCountBin18.loopR c_82 83 1 cpref_83_2 c_82 = c_83 :=
  cnt_loopR_step cSeg83_1 crstep_83_2

set_option maxRecDepth 16384 in
theorem c83 : runCountDp18 (bins18For 1) 83 1962 = c_83 :=
  runCountDp18_oneBin_of_loopR c82 cnonempty_83 crmax_83 ccoeffs_83 cSeg83_2

set_option maxRecDepth 16384 in
theorem cSeg84_0 : addCountBin18.loopR c_83 84 1 cpref_84_0 c_83 = cr_84_0 :=
  crstep_84_0

set_option maxRecDepth 16384 in
theorem cSeg84_1 : addCountBin18.loopR c_83 84 1 cpref_84_1 c_83 = cr_84_1 :=
  cnt_loopR_step cSeg84_0 crstep_84_1

set_option maxRecDepth 16384 in
theorem cSeg84_2 : addCountBin18.loopR c_83 84 1 cpref_84_2 c_83 = c_84 :=
  cnt_loopR_step cSeg84_1 crstep_84_2

set_option maxRecDepth 16384 in
theorem c84 : runCountDp18 (bins18For 1) 84 1962 = c_84 :=
  runCountDp18_oneBin_of_loopR c83 cnonempty_84 crmax_84 ccoeffs_84 cSeg84_2

set_option maxRecDepth 16384 in
theorem cSeg85_0 : addCountBin18.loopR c_84 85 1 cpref_85_0 c_84 = cr_85_0 :=
  crstep_85_0

set_option maxRecDepth 16384 in
theorem cSeg85_1 : addCountBin18.loopR c_84 85 1 cpref_85_1 c_84 = cr_85_1 :=
  cnt_loopR_step cSeg85_0 crstep_85_1

set_option maxRecDepth 16384 in
theorem cSeg85_2 : addCountBin18.loopR c_84 85 1 cpref_85_2 c_84 = c_85 :=
  cnt_loopR_step cSeg85_1 crstep_85_2

set_option maxRecDepth 16384 in
theorem c85 : runCountDp18 (bins18For 1) 85 1962 = c_85 :=
  runCountDp18_oneBin_of_loopR c84 cnonempty_85 crmax_85 ccoeffs_85 cSeg85_2

set_option maxRecDepth 16384 in
theorem cSeg86_0 : addCountBin18.loopR c_85 86 1 cpref_86_0 c_85 = cr_86_0 :=
  crstep_86_0

set_option maxRecDepth 16384 in
theorem cSeg86_1 : addCountBin18.loopR c_85 86 1 cpref_86_1 c_85 = cr_86_1 :=
  cnt_loopR_step cSeg86_0 crstep_86_1

set_option maxRecDepth 16384 in
theorem cSeg86_2 : addCountBin18.loopR c_85 86 1 cpref_86_2 c_85 = c_86 :=
  cnt_loopR_step cSeg86_1 crstep_86_2

set_option maxRecDepth 16384 in
theorem c86 : runCountDp18 (bins18For 1) 86 1962 = c_86 :=
  runCountDp18_oneBin_of_loopR c85 cnonempty_86 crmax_86 ccoeffs_86 cSeg86_2

set_option maxRecDepth 16384 in
theorem cSeg87_0 : addCountBin18.loopR c_86 87 1 cpref_87_0 c_86 = cr_87_0 :=
  crstep_87_0

set_option maxRecDepth 16384 in
theorem cSeg87_1 : addCountBin18.loopR c_86 87 1 cpref_87_1 c_86 = cr_87_1 :=
  cnt_loopR_step cSeg87_0 crstep_87_1

set_option maxRecDepth 16384 in
theorem cSeg87_2 : addCountBin18.loopR c_86 87 1 cpref_87_2 c_86 = c_87 :=
  cnt_loopR_step cSeg87_1 crstep_87_2

set_option maxRecDepth 16384 in
theorem c87 : runCountDp18 (bins18For 1) 87 1962 = c_87 :=
  runCountDp18_oneBin_of_loopR c86 cnonempty_87 crmax_87 ccoeffs_87 cSeg87_2

set_option maxRecDepth 16384 in
theorem cSeg88_0 : addCountBin18.loopR c_87 88 1 cpref_88_0 c_87 = cr_88_0 :=
  crstep_88_0

set_option maxRecDepth 16384 in
theorem cSeg88_1 : addCountBin18.loopR c_87 88 1 cpref_88_1 c_87 = cr_88_1 :=
  cnt_loopR_step cSeg88_0 crstep_88_1

set_option maxRecDepth 16384 in
theorem cSeg88_2 : addCountBin18.loopR c_87 88 1 cpref_88_2 c_87 = c_88 :=
  cnt_loopR_step cSeg88_1 crstep_88_2

set_option maxRecDepth 16384 in
theorem c88 : runCountDp18 (bins18For 1) 88 1962 = c_88 :=
  runCountDp18_oneBin_of_loopR c87 cnonempty_88 crmax_88 ccoeffs_88 cSeg88_2

set_option maxRecDepth 16384 in
theorem cSeg89_0 : addCountBin18.loopR c_88 89 1 cpref_89_0 c_88 = cr_89_0 :=
  crstep_89_0

set_option maxRecDepth 16384 in
theorem cSeg89_1 : addCountBin18.loopR c_88 89 1 cpref_89_1 c_88 = cr_89_1 :=
  cnt_loopR_step cSeg89_0 crstep_89_1

set_option maxRecDepth 16384 in
theorem cSeg89_2 : addCountBin18.loopR c_88 89 1 cpref_89_2 c_88 = c_89 :=
  cnt_loopR_step cSeg89_1 crstep_89_2

set_option maxRecDepth 16384 in
theorem c89 : runCountDp18 (bins18For 1) 89 1962 = c_89 :=
  runCountDp18_oneBin_of_loopR c88 cnonempty_89 crmax_89 ccoeffs_89 cSeg89_2

set_option maxRecDepth 16384 in
theorem cSeg90_0 : addCountBin18.loopR c_89 90 1 cpref_90_0 c_89 = cr_90_0 :=
  crstep_90_0

set_option maxRecDepth 16384 in
theorem cSeg90_1 : addCountBin18.loopR c_89 90 1 cpref_90_1 c_89 = cr_90_1 :=
  cnt_loopR_step cSeg90_0 crstep_90_1

set_option maxRecDepth 16384 in
theorem cSeg90_2 : addCountBin18.loopR c_89 90 1 cpref_90_2 c_89 = c_90 :=
  cnt_loopR_step cSeg90_1 crstep_90_2

set_option maxRecDepth 16384 in
theorem c90 : runCountDp18 (bins18For 1) 90 1962 = c_90 :=
  runCountDp18_oneBin_of_loopR c89 cnonempty_90 crmax_90 ccoeffs_90 cSeg90_2

set_option maxRecDepth 16384 in
theorem cSeg91_0 : addCountBin18.loopR c_90 91 1 cpref_91_0 c_90 = cr_91_0 :=
  crstep_91_0

set_option maxRecDepth 16384 in
theorem cSeg91_1 : addCountBin18.loopR c_90 91 1 cpref_91_1 c_90 = cr_91_1 :=
  cnt_loopR_step cSeg91_0 crstep_91_1

set_option maxRecDepth 16384 in
theorem cSeg91_2 : addCountBin18.loopR c_90 91 1 cpref_91_2 c_90 = c_91 :=
  cnt_loopR_step cSeg91_1 crstep_91_2

set_option maxRecDepth 16384 in
theorem c91 : runCountDp18 (bins18For 1) 91 1962 = c_91 :=
  runCountDp18_oneBin_of_loopR c90 cnonempty_91 crmax_91 ccoeffs_91 cSeg91_2

set_option maxRecDepth 16384 in
theorem cSeg92_0 : addCountBin18.loopR c_91 92 1 cpref_92_0 c_91 = cr_92_0 :=
  crstep_92_0

set_option maxRecDepth 16384 in
theorem cSeg92_1 : addCountBin18.loopR c_91 92 1 cpref_92_1 c_91 = cr_92_1 :=
  cnt_loopR_step cSeg92_0 crstep_92_1

set_option maxRecDepth 16384 in
theorem cSeg92_2 : addCountBin18.loopR c_91 92 1 cpref_92_2 c_91 = c_92 :=
  cnt_loopR_step cSeg92_1 crstep_92_2

set_option maxRecDepth 16384 in
theorem c92 : runCountDp18 (bins18For 1) 92 1962 = c_92 :=
  runCountDp18_oneBin_of_loopR c91 cnonempty_92 crmax_92 ccoeffs_92 cSeg92_2

set_option maxRecDepth 16384 in
theorem cSeg93_0 : addCountBin18.loopR c_92 93 1 cpref_93_0 c_92 = cr_93_0 :=
  crstep_93_0

set_option maxRecDepth 16384 in
theorem cSeg93_1 : addCountBin18.loopR c_92 93 1 cpref_93_1 c_92 = cr_93_1 :=
  cnt_loopR_step cSeg93_0 crstep_93_1

set_option maxRecDepth 16384 in
theorem cSeg93_2 : addCountBin18.loopR c_92 93 1 cpref_93_2 c_92 = c_93 :=
  cnt_loopR_step cSeg93_1 crstep_93_2

set_option maxRecDepth 16384 in
theorem c93 : runCountDp18 (bins18For 1) 93 1962 = c_93 :=
  runCountDp18_oneBin_of_loopR c92 cnonempty_93 crmax_93 ccoeffs_93 cSeg93_2

set_option maxRecDepth 16384 in
theorem cSeg94_0 : addCountBin18.loopR c_93 94 1 cpref_94_0 c_93 = cr_94_0 :=
  crstep_94_0

set_option maxRecDepth 16384 in
theorem cSeg94_1 : addCountBin18.loopR c_93 94 1 cpref_94_1 c_93 = cr_94_1 :=
  cnt_loopR_step cSeg94_0 crstep_94_1

set_option maxRecDepth 16384 in
theorem cSeg94_2 : addCountBin18.loopR c_93 94 1 cpref_94_2 c_93 = c_94 :=
  cnt_loopR_step cSeg94_1 crstep_94_2

set_option maxRecDepth 16384 in
theorem c94 : runCountDp18 (bins18For 1) 94 1962 = c_94 :=
  runCountDp18_oneBin_of_loopR c93 cnonempty_94 crmax_94 ccoeffs_94 cSeg94_2

set_option maxRecDepth 16384 in
theorem cSeg95_0 : addCountBin18.loopR c_94 95 1 cpref_95_0 c_94 = cr_95_0 :=
  crstep_95_0

set_option maxRecDepth 16384 in
theorem cSeg95_1 : addCountBin18.loopR c_94 95 1 cpref_95_1 c_94 = cr_95_1 :=
  cnt_loopR_step cSeg95_0 crstep_95_1

set_option maxRecDepth 16384 in
theorem cSeg95_2 : addCountBin18.loopR c_94 95 1 cpref_95_2 c_94 = c_95 :=
  cnt_loopR_step cSeg95_1 crstep_95_2

set_option maxRecDepth 16384 in
theorem c95 : runCountDp18 (bins18For 1) 95 1962 = c_95 :=
  runCountDp18_oneBin_of_loopR c94 cnonempty_95 crmax_95 ccoeffs_95 cSeg95_2

set_option maxRecDepth 16384 in
theorem cSeg96_0 : addCountBin18.loopR c_95 96 1 cpref_96_0 c_95 = cr_96_0 :=
  crstep_96_0

set_option maxRecDepth 16384 in
theorem cSeg96_1 : addCountBin18.loopR c_95 96 1 cpref_96_1 c_95 = cr_96_1 :=
  cnt_loopR_step cSeg96_0 crstep_96_1

set_option maxRecDepth 16384 in
theorem cSeg96_2 : addCountBin18.loopR c_95 96 1 cpref_96_2 c_95 = c_96 :=
  cnt_loopR_step cSeg96_1 crstep_96_2

set_option maxRecDepth 16384 in
theorem c96 : runCountDp18 (bins18For 1) 96 1962 = c_96 :=
  runCountDp18_oneBin_of_loopR c95 cnonempty_96 crmax_96 ccoeffs_96 cSeg96_2

set_option maxRecDepth 16384 in
theorem cSeg97_0 : addCountBin18.loopR c_96 97 1 cpref_97_0 c_96 = cr_97_0 :=
  crstep_97_0

set_option maxRecDepth 16384 in
theorem cSeg97_1 : addCountBin18.loopR c_96 97 1 cpref_97_1 c_96 = cr_97_1 :=
  cnt_loopR_step cSeg97_0 crstep_97_1

set_option maxRecDepth 16384 in
theorem cSeg97_2 : addCountBin18.loopR c_96 97 1 cpref_97_2 c_96 = c_97 :=
  cnt_loopR_step cSeg97_1 crstep_97_2

set_option maxRecDepth 16384 in
theorem c97 : runCountDp18 (bins18For 1) 97 1962 = c_97 :=
  runCountDp18_oneBin_of_loopR c96 cnonempty_97 crmax_97 ccoeffs_97 cSeg97_2

set_option maxRecDepth 16384 in
theorem cSeg98_0 : addCountBin18.loopR c_97 98 1 cpref_98_0 c_97 = cr_98_0 :=
  crstep_98_0

set_option maxRecDepth 16384 in
theorem cSeg98_1 : addCountBin18.loopR c_97 98 1 cpref_98_1 c_97 = cr_98_1 :=
  cnt_loopR_step cSeg98_0 crstep_98_1

set_option maxRecDepth 16384 in
theorem cSeg98_2 : addCountBin18.loopR c_97 98 1 cpref_98_2 c_97 = c_98 :=
  cnt_loopR_step cSeg98_1 crstep_98_2

set_option maxRecDepth 16384 in
theorem c98 : runCountDp18 (bins18For 1) 98 1962 = c_98 :=
  runCountDp18_oneBin_of_loopR c97 cnonempty_98 crmax_98 ccoeffs_98 cSeg98_2

set_option maxRecDepth 16384 in
theorem cSeg99_0 : addCountBin18.loopR c_98 99 1 cpref_99_0 c_98 = cr_99_0 :=
  crstep_99_0

set_option maxRecDepth 16384 in
theorem cSeg99_1 : addCountBin18.loopR c_98 99 1 cpref_99_1 c_98 = cr_99_1 :=
  cnt_loopR_step cSeg99_0 crstep_99_1

set_option maxRecDepth 16384 in
theorem cSeg99_2 : addCountBin18.loopR c_98 99 1 cpref_99_2 c_98 = c_99 :=
  cnt_loopR_step cSeg99_1 crstep_99_2

set_option maxRecDepth 16384 in
theorem c99 : runCountDp18 (bins18For 1) 99 1962 = c_99 :=
  runCountDp18_oneBin_of_loopR c98 cnonempty_99 crmax_99 ccoeffs_99 cSeg99_2

set_option maxRecDepth 16384 in
theorem cSeg100_0 : addCountBin18.loopR c_99 100 1 cpref_100_0 c_99 = cr_100_0 :=
  crstep_100_0

set_option maxRecDepth 16384 in
theorem cSeg100_1 : addCountBin18.loopR c_99 100 1 cpref_100_1 c_99 = cr_100_1 :=
  cnt_loopR_step cSeg100_0 crstep_100_1

set_option maxRecDepth 16384 in
theorem cSeg100_2 : addCountBin18.loopR c_99 100 1 cpref_100_2 c_99 = c_100 :=
  cnt_loopR_step cSeg100_1 crstep_100_2

set_option maxRecDepth 16384 in
theorem c100 : runCountDp18 (bins18For 1) 100 1962 = c_100 :=
  runCountDp18_oneBin_of_loopR c99 cnonempty_100 crmax_100 ccoeffs_100 cSeg100_2

set_option maxRecDepth 16384 in
theorem cSeg101_0 : addCountBin18.loopR c_100 101 1 cpref_101_0 c_100 = cr_101_0 :=
  crstep_101_0

set_option maxRecDepth 16384 in
theorem cSeg101_1 : addCountBin18.loopR c_100 101 1 cpref_101_1 c_100 = cr_101_1 :=
  cnt_loopR_step cSeg101_0 crstep_101_1

set_option maxRecDepth 16384 in
theorem cSeg101_2 : addCountBin18.loopR c_100 101 1 cpref_101_2 c_100 = c_101 :=
  cnt_loopR_step cSeg101_1 crstep_101_2

set_option maxRecDepth 16384 in
theorem c101 : runCountDp18 (bins18For 1) 101 1962 = c_101 :=
  runCountDp18_oneBin_of_loopR c100 cnonempty_101 crmax_101 ccoeffs_101 cSeg101_2

set_option maxRecDepth 16384 in
theorem cSeg102_0 : addCountBin18.loopR c_101 102 1 cpref_102_0 c_101 = cr_102_0 :=
  crstep_102_0

set_option maxRecDepth 16384 in
theorem cSeg102_1 : addCountBin18.loopR c_101 102 1 cpref_102_1 c_101 = cr_102_1 :=
  cnt_loopR_step cSeg102_0 crstep_102_1

set_option maxRecDepth 16384 in
theorem cSeg102_2 : addCountBin18.loopR c_101 102 1 cpref_102_2 c_101 = c_102 :=
  cnt_loopR_step cSeg102_1 crstep_102_2

set_option maxRecDepth 16384 in
theorem c102 : runCountDp18 (bins18For 1) 102 1962 = c_102 :=
  runCountDp18_oneBin_of_loopR c101 cnonempty_102 crmax_102 ccoeffs_102 cSeg102_2

set_option maxRecDepth 16384 in
theorem cSeg103_0 : addCountBin18.loopR c_102 103 1 cpref_103_0 c_102 = cr_103_0 :=
  crstep_103_0

set_option maxRecDepth 16384 in
theorem cSeg103_1 : addCountBin18.loopR c_102 103 1 cpref_103_1 c_102 = cr_103_1 :=
  cnt_loopR_step cSeg103_0 crstep_103_1

set_option maxRecDepth 16384 in
theorem cSeg103_2 : addCountBin18.loopR c_102 103 1 cpref_103_2 c_102 = c_103 :=
  cnt_loopR_step cSeg103_1 crstep_103_2

set_option maxRecDepth 16384 in
theorem c103 : runCountDp18 (bins18For 1) 103 1962 = c_103 :=
  runCountDp18_oneBin_of_loopR c102 cnonempty_103 crmax_103 ccoeffs_103 cSeg103_2

set_option maxRecDepth 16384 in
theorem cSeg104_0 : addCountBin18.loopR c_103 104 1 cpref_104_0 c_103 = cr_104_0 :=
  crstep_104_0

set_option maxRecDepth 16384 in
theorem cSeg104_1 : addCountBin18.loopR c_103 104 1 cpref_104_1 c_103 = cr_104_1 :=
  cnt_loopR_step cSeg104_0 crstep_104_1

set_option maxRecDepth 16384 in
theorem cSeg104_2 : addCountBin18.loopR c_103 104 1 cpref_104_2 c_103 = c_104 :=
  cnt_loopR_step cSeg104_1 crstep_104_2

set_option maxRecDepth 16384 in
theorem c104 : runCountDp18 (bins18For 1) 104 1962 = c_104 :=
  runCountDp18_oneBin_of_loopR c103 cnonempty_104 crmax_104 ccoeffs_104 cSeg104_2

set_option maxRecDepth 16384 in
theorem cSeg105_0 : addCountBin18.loopR c_104 105 1 cpref_105_0 c_104 = cr_105_0 :=
  crstep_105_0

set_option maxRecDepth 16384 in
theorem cSeg105_1 : addCountBin18.loopR c_104 105 1 cpref_105_1 c_104 = cr_105_1 :=
  cnt_loopR_step cSeg105_0 crstep_105_1

set_option maxRecDepth 16384 in
theorem cSeg105_2 : addCountBin18.loopR c_104 105 1 cpref_105_2 c_104 = c_105 :=
  cnt_loopR_step cSeg105_1 crstep_105_2

set_option maxRecDepth 16384 in
theorem c105 : runCountDp18 (bins18For 1) 105 1962 = c_105 :=
  runCountDp18_oneBin_of_loopR c104 cnonempty_105 crmax_105 ccoeffs_105 cSeg105_2

set_option maxRecDepth 16384 in
theorem cSeg106_0 : addCountBin18.loopR c_105 106 1 cpref_106_0 c_105 = cr_106_0 :=
  crstep_106_0

set_option maxRecDepth 16384 in
theorem cSeg106_1 : addCountBin18.loopR c_105 106 1 cpref_106_1 c_105 = cr_106_1 :=
  cnt_loopR_step cSeg106_0 crstep_106_1

set_option maxRecDepth 16384 in
theorem cSeg106_2 : addCountBin18.loopR c_105 106 1 cpref_106_2 c_105 = c_106 :=
  cnt_loopR_step cSeg106_1 crstep_106_2

set_option maxRecDepth 16384 in
theorem c106 : runCountDp18 (bins18For 1) 106 1962 = c_106 :=
  runCountDp18_oneBin_of_loopR c105 cnonempty_106 crmax_106 ccoeffs_106 cSeg106_2

set_option maxRecDepth 16384 in
theorem cSeg107_0 : addCountBin18.loopR c_106 107 1 cpref_107_0 c_106 = cr_107_0 :=
  crstep_107_0

set_option maxRecDepth 16384 in
theorem cSeg107_1 : addCountBin18.loopR c_106 107 1 cpref_107_1 c_106 = cr_107_1 :=
  cnt_loopR_step cSeg107_0 crstep_107_1

set_option maxRecDepth 16384 in
theorem cSeg107_2 : addCountBin18.loopR c_106 107 1 cpref_107_2 c_106 = c_107 :=
  cnt_loopR_step cSeg107_1 crstep_107_2

set_option maxRecDepth 16384 in
theorem c107 : runCountDp18 (bins18For 1) 107 1962 = c_107 :=
  runCountDp18_oneBin_of_loopR c106 cnonempty_107 crmax_107 ccoeffs_107 cSeg107_2

set_option maxRecDepth 16384 in
theorem cSeg108_0 : addCountBin18.loopR c_107 108 1 cpref_108_0 c_107 = cr_108_0 :=
  crstep_108_0

set_option maxRecDepth 16384 in
theorem cSeg108_1 : addCountBin18.loopR c_107 108 1 cpref_108_1 c_107 = cr_108_1 :=
  cnt_loopR_step cSeg108_0 crstep_108_1

set_option maxRecDepth 16384 in
theorem cSeg108_2 : addCountBin18.loopR c_107 108 1 cpref_108_2 c_107 = c_108 :=
  cnt_loopR_step cSeg108_1 crstep_108_2

set_option maxRecDepth 16384 in
theorem c108 : runCountDp18 (bins18For 1) 108 1962 = c_108 :=
  runCountDp18_oneBin_of_loopR c107 cnonempty_108 crmax_108 ccoeffs_108 cSeg108_2

set_option maxRecDepth 16384 in
theorem cSeg109_0 : addCountBin18.loopR c_108 109 1 cpref_109_0 c_108 = cr_109_0 :=
  crstep_109_0

set_option maxRecDepth 16384 in
theorem cSeg109_1 : addCountBin18.loopR c_108 109 1 cpref_109_1 c_108 = cr_109_1 :=
  cnt_loopR_step cSeg109_0 crstep_109_1

set_option maxRecDepth 16384 in
theorem cSeg109_2 : addCountBin18.loopR c_108 109 1 cpref_109_2 c_108 = c_109 :=
  cnt_loopR_step cSeg109_1 crstep_109_2

set_option maxRecDepth 16384 in
theorem c109 : runCountDp18 (bins18For 1) 109 1962 = c_109 :=
  runCountDp18_oneBin_of_loopR c108 cnonempty_109 crmax_109 ccoeffs_109 cSeg109_2

set_option maxRecDepth 16384 in
theorem cSeg110_0 : addCountBin18.loopR c_109 110 1 cpref_110_0 c_109 = cr_110_0 :=
  crstep_110_0

set_option maxRecDepth 16384 in
theorem cSeg110_1 : addCountBin18.loopR c_109 110 1 cpref_110_1 c_109 = cr_110_1 :=
  cnt_loopR_step cSeg110_0 crstep_110_1

set_option maxRecDepth 16384 in
theorem cSeg110_2 : addCountBin18.loopR c_109 110 1 cpref_110_2 c_109 = c_110 :=
  cnt_loopR_step cSeg110_1 crstep_110_2

set_option maxRecDepth 16384 in
theorem c110 : runCountDp18 (bins18For 1) 110 1962 = c_110 :=
  runCountDp18_oneBin_of_loopR c109 cnonempty_110 crmax_110 ccoeffs_110 cSeg110_2

set_option maxRecDepth 16384 in
theorem cSeg111_0 : addCountBin18.loopR c_110 111 1 cpref_111_0 c_110 = cr_111_0 :=
  crstep_111_0

set_option maxRecDepth 16384 in
theorem cSeg111_1 : addCountBin18.loopR c_110 111 1 cpref_111_1 c_110 = cr_111_1 :=
  cnt_loopR_step cSeg111_0 crstep_111_1

set_option maxRecDepth 16384 in
theorem cSeg111_2 : addCountBin18.loopR c_110 111 1 cpref_111_2 c_110 = c_111 :=
  cnt_loopR_step cSeg111_1 crstep_111_2

set_option maxRecDepth 16384 in
theorem c111 : runCountDp18 (bins18For 1) 111 1962 = c_111 :=
  runCountDp18_oneBin_of_loopR c110 cnonempty_111 crmax_111 ccoeffs_111 cSeg111_2

set_option maxRecDepth 16384 in
theorem cSeg112_0 : addCountBin18.loopR c_111 112 1 cpref_112_0 c_111 = cr_112_0 :=
  crstep_112_0

set_option maxRecDepth 16384 in
theorem cSeg112_1 : addCountBin18.loopR c_111 112 1 cpref_112_1 c_111 = cr_112_1 :=
  cnt_loopR_step cSeg112_0 crstep_112_1

set_option maxRecDepth 16384 in
theorem cSeg112_2 : addCountBin18.loopR c_111 112 1 cpref_112_2 c_111 = c_112 :=
  cnt_loopR_step cSeg112_1 crstep_112_2

set_option maxRecDepth 16384 in
theorem c112 : runCountDp18 (bins18For 1) 112 1962 = c_112 :=
  runCountDp18_oneBin_of_loopR c111 cnonempty_112 crmax_112 ccoeffs_112 cSeg112_2

set_option maxRecDepth 16384 in
theorem cSeg113_0 : addCountBin18.loopR c_112 113 1 cpref_113_0 c_112 = cr_113_0 :=
  crstep_113_0

set_option maxRecDepth 16384 in
theorem cSeg113_1 : addCountBin18.loopR c_112 113 1 cpref_113_1 c_112 = cr_113_1 :=
  cnt_loopR_step cSeg113_0 crstep_113_1

set_option maxRecDepth 16384 in
theorem cSeg113_2 : addCountBin18.loopR c_112 113 1 cpref_113_2 c_112 = c_113 :=
  cnt_loopR_step cSeg113_1 crstep_113_2

set_option maxRecDepth 16384 in
theorem c113 : runCountDp18 (bins18For 1) 113 1962 = c_113 :=
  runCountDp18_oneBin_of_loopR c112 cnonempty_113 crmax_113 ccoeffs_113 cSeg113_2

set_option maxRecDepth 16384 in
theorem cSeg114_0 : addCountBin18.loopR c_113 114 1 cpref_114_0 c_113 = cr_114_0 :=
  crstep_114_0

set_option maxRecDepth 16384 in
theorem cSeg114_1 : addCountBin18.loopR c_113 114 1 cpref_114_1 c_113 = cr_114_1 :=
  cnt_loopR_step cSeg114_0 crstep_114_1

set_option maxRecDepth 16384 in
theorem cSeg114_2 : addCountBin18.loopR c_113 114 1 cpref_114_2 c_113 = c_114 :=
  cnt_loopR_step cSeg114_1 crstep_114_2

set_option maxRecDepth 16384 in
theorem c114 : runCountDp18 (bins18For 1) 114 1962 = c_114 :=
  runCountDp18_oneBin_of_loopR c113 cnonempty_114 crmax_114 ccoeffs_114 cSeg114_2

set_option maxRecDepth 16384 in
theorem cSeg115_0 : addCountBin18.loopR c_114 115 1 cpref_115_0 c_114 = cr_115_0 :=
  crstep_115_0

set_option maxRecDepth 16384 in
theorem cSeg115_1 : addCountBin18.loopR c_114 115 1 cpref_115_1 c_114 = cr_115_1 :=
  cnt_loopR_step cSeg115_0 crstep_115_1

set_option maxRecDepth 16384 in
theorem cSeg115_2 : addCountBin18.loopR c_114 115 1 cpref_115_2 c_114 = c_115 :=
  cnt_loopR_step cSeg115_1 crstep_115_2

set_option maxRecDepth 16384 in
theorem c115 : runCountDp18 (bins18For 1) 115 1962 = c_115 :=
  runCountDp18_oneBin_of_loopR c114 cnonempty_115 crmax_115 ccoeffs_115 cSeg115_2

set_option maxRecDepth 16384 in
theorem cSeg116_0 : addCountBin18.loopR c_115 116 1 cpref_116_0 c_115 = cr_116_0 :=
  crstep_116_0

set_option maxRecDepth 16384 in
theorem cSeg116_1 : addCountBin18.loopR c_115 116 1 cpref_116_1 c_115 = c_116 :=
  cnt_loopR_step cSeg116_0 crstep_116_1

set_option maxRecDepth 16384 in
theorem c116 : runCountDp18 (bins18For 1) 116 1962 = c_116 :=
  runCountDp18_oneBin_of_loopR c115 cnonempty_116 crmax_116 ccoeffs_116 cSeg116_1

set_option maxRecDepth 16384 in
theorem cSeg117_0 : addCountBin18.loopR c_116 117 1 cpref_117_0 c_116 = cr_117_0 :=
  crstep_117_0

set_option maxRecDepth 16384 in
theorem cSeg117_1 : addCountBin18.loopR c_116 117 1 cpref_117_1 c_116 = c_117 :=
  cnt_loopR_step cSeg117_0 crstep_117_1

set_option maxRecDepth 16384 in
theorem c117 : runCountDp18 (bins18For 1) 117 1962 = c_117 :=
  runCountDp18_oneBin_of_loopR c116 cnonempty_117 crmax_117 ccoeffs_117 cSeg117_1

set_option maxRecDepth 16384 in
theorem cSeg118_0 : addCountBin18.loopR c_117 118 1 cpref_118_0 c_117 = cr_118_0 :=
  crstep_118_0

set_option maxRecDepth 16384 in
theorem cSeg118_1 : addCountBin18.loopR c_117 118 1 cpref_118_1 c_117 = c_118 :=
  cnt_loopR_step cSeg118_0 crstep_118_1

set_option maxRecDepth 16384 in
theorem c118 : runCountDp18 (bins18For 1) 118 1962 = c_118 :=
  runCountDp18_oneBin_of_loopR c117 cnonempty_118 crmax_118 ccoeffs_118 cSeg118_1

set_option maxRecDepth 16384 in
theorem cSeg119_0 : addCountBin18.loopR c_118 119 1 cpref_119_0 c_118 = cr_119_0 :=
  crstep_119_0

set_option maxRecDepth 16384 in
theorem cSeg119_1 : addCountBin18.loopR c_118 119 1 cpref_119_1 c_118 = c_119 :=
  cnt_loopR_step cSeg119_0 crstep_119_1

set_option maxRecDepth 16384 in
theorem c119 : runCountDp18 (bins18For 1) 119 1962 = c_119 :=
  runCountDp18_oneBin_of_loopR c118 cnonempty_119 crmax_119 ccoeffs_119 cSeg119_1

set_option maxRecDepth 16384 in
theorem cSeg120_0 : addCountBin18.loopR c_119 120 1 cpref_120_0 c_119 = cr_120_0 :=
  crstep_120_0

set_option maxRecDepth 16384 in
theorem cSeg120_1 : addCountBin18.loopR c_119 120 1 cpref_120_1 c_119 = c_120 :=
  cnt_loopR_step cSeg120_0 crstep_120_1

set_option maxRecDepth 16384 in
theorem c120 : runCountDp18 (bins18For 1) 120 1962 = c_120 :=
  runCountDp18_oneBin_of_loopR c119 cnonempty_120 crmax_120 ccoeffs_120 cSeg120_1

set_option maxRecDepth 16384 in
theorem cSeg121_0 : addCountBin18.loopR c_120 121 1 cpref_121_0 c_120 = cr_121_0 :=
  crstep_121_0

set_option maxRecDepth 16384 in
theorem cSeg121_1 : addCountBin18.loopR c_120 121 1 cpref_121_1 c_120 = c_121 :=
  cnt_loopR_step cSeg121_0 crstep_121_1

set_option maxRecDepth 16384 in
theorem c121 : runCountDp18 (bins18For 1) 121 1962 = c_121 :=
  runCountDp18_oneBin_of_loopR c120 cnonempty_121 crmax_121 ccoeffs_121 cSeg121_1

set_option maxRecDepth 16384 in
theorem cSeg122_0 : addCountBin18.loopR c_121 122 1 cpref_122_0 c_121 = cr_122_0 :=
  crstep_122_0

set_option maxRecDepth 16384 in
theorem cSeg122_1 : addCountBin18.loopR c_121 122 1 cpref_122_1 c_121 = c_122 :=
  cnt_loopR_step cSeg122_0 crstep_122_1

set_option maxRecDepth 16384 in
theorem c122 : runCountDp18 (bins18For 1) 122 1962 = c_122 :=
  runCountDp18_oneBin_of_loopR c121 cnonempty_122 crmax_122 ccoeffs_122 cSeg122_1

set_option maxRecDepth 16384 in
theorem cSeg123_0 : addCountBin18.loopR c_122 123 1 cpref_123_0 c_122 = cr_123_0 :=
  crstep_123_0

set_option maxRecDepth 16384 in
theorem cSeg123_1 : addCountBin18.loopR c_122 123 1 cpref_123_1 c_122 = c_123 :=
  cnt_loopR_step cSeg123_0 crstep_123_1

set_option maxRecDepth 16384 in
theorem c123 : runCountDp18 (bins18For 1) 123 1962 = c_123 :=
  runCountDp18_oneBin_of_loopR c122 cnonempty_123 crmax_123 ccoeffs_123 cSeg123_1

set_option maxRecDepth 16384 in
theorem cSeg124_0 : addCountBin18.loopR c_123 124 1 cpref_124_0 c_123 = cr_124_0 :=
  crstep_124_0

set_option maxRecDepth 16384 in
theorem cSeg124_1 : addCountBin18.loopR c_123 124 1 cpref_124_1 c_123 = c_124 :=
  cnt_loopR_step cSeg124_0 crstep_124_1

set_option maxRecDepth 16384 in
theorem c124 : runCountDp18 (bins18For 1) 124 1962 = c_124 :=
  runCountDp18_oneBin_of_loopR c123 cnonempty_124 crmax_124 ccoeffs_124 cSeg124_1

set_option maxRecDepth 16384 in
theorem cSeg125_0 : addCountBin18.loopR c_124 125 1 cpref_125_0 c_124 = cr_125_0 :=
  crstep_125_0

set_option maxRecDepth 16384 in
theorem cSeg125_1 : addCountBin18.loopR c_124 125 1 cpref_125_1 c_124 = c_125 :=
  cnt_loopR_step cSeg125_0 crstep_125_1

set_option maxRecDepth 16384 in
theorem c125 : runCountDp18 (bins18For 1) 125 1962 = c_125 :=
  runCountDp18_oneBin_of_loopR c124 cnonempty_125 crmax_125 ccoeffs_125 cSeg125_1

set_option maxRecDepth 16384 in
theorem cSeg126_0 : addCountBin18.loopR c_125 126 1 cpref_126_0 c_125 = cr_126_0 :=
  crstep_126_0

set_option maxRecDepth 16384 in
theorem cSeg126_1 : addCountBin18.loopR c_125 126 1 cpref_126_1 c_125 = c_126 :=
  cnt_loopR_step cSeg126_0 crstep_126_1

set_option maxRecDepth 16384 in
theorem c126 : runCountDp18 (bins18For 1) 126 1962 = c_126 :=
  runCountDp18_oneBin_of_loopR c125 cnonempty_126 crmax_126 ccoeffs_126 cSeg126_1

set_option maxRecDepth 16384 in
theorem cSeg127_0 : addCountBin18.loopR c_126 127 1 cpref_127_0 c_126 = cr_127_0 :=
  crstep_127_0

set_option maxRecDepth 16384 in
theorem cSeg127_1 : addCountBin18.loopR c_126 127 1 cpref_127_1 c_126 = c_127 :=
  cnt_loopR_step cSeg127_0 crstep_127_1

set_option maxRecDepth 16384 in
theorem c127 : runCountDp18 (bins18For 1) 127 1962 = c_127 :=
  runCountDp18_oneBin_of_loopR c126 cnonempty_127 crmax_127 ccoeffs_127 cSeg127_1

set_option maxRecDepth 16384 in
theorem cSeg128_0 : addCountBin18.loopR c_127 128 1 cpref_128_0 c_127 = cr_128_0 :=
  crstep_128_0

set_option maxRecDepth 16384 in
theorem cSeg128_1 : addCountBin18.loopR c_127 128 1 cpref_128_1 c_127 = c_128 :=
  cnt_loopR_step cSeg128_0 crstep_128_1

set_option maxRecDepth 16384 in
theorem c128 : runCountDp18 (bins18For 1) 128 1962 = c_128 :=
  runCountDp18_oneBin_of_loopR c127 cnonempty_128 crmax_128 ccoeffs_128 cSeg128_1

set_option maxRecDepth 16384 in
theorem cSeg129_0 : addCountBin18.loopR c_128 129 1 cpref_129_0 c_128 = cr_129_0 :=
  crstep_129_0

set_option maxRecDepth 16384 in
theorem cSeg129_1 : addCountBin18.loopR c_128 129 1 cpref_129_1 c_128 = c_129 :=
  cnt_loopR_step cSeg129_0 crstep_129_1

set_option maxRecDepth 16384 in
theorem c129 : runCountDp18 (bins18For 1) 129 1962 = c_129 :=
  runCountDp18_oneBin_of_loopR c128 cnonempty_129 crmax_129 ccoeffs_129 cSeg129_1

set_option maxRecDepth 16384 in
theorem cSeg130_0 : addCountBin18.loopR c_129 130 1 cpref_130_0 c_129 = cr_130_0 :=
  crstep_130_0

set_option maxRecDepth 16384 in
theorem cSeg130_1 : addCountBin18.loopR c_129 130 1 cpref_130_1 c_129 = c_130 :=
  cnt_loopR_step cSeg130_0 crstep_130_1

set_option maxRecDepth 16384 in
theorem c130 : runCountDp18 (bins18For 1) 130 1962 = c_130 :=
  runCountDp18_oneBin_of_loopR c129 cnonempty_130 crmax_130 ccoeffs_130 cSeg130_1

set_option maxRecDepth 16384 in
theorem cSeg131_0 : addCountBin18.loopR c_130 131 1 cpref_131_0 c_130 = cr_131_0 :=
  crstep_131_0

set_option maxRecDepth 16384 in
theorem cSeg131_1 : addCountBin18.loopR c_130 131 1 cpref_131_1 c_130 = c_131 :=
  cnt_loopR_step cSeg131_0 crstep_131_1

set_option maxRecDepth 16384 in
theorem c131 : runCountDp18 (bins18For 1) 131 1962 = c_131 :=
  runCountDp18_oneBin_of_loopR c130 cnonempty_131 crmax_131 ccoeffs_131 cSeg131_1

set_option maxRecDepth 16384 in
theorem cSeg132_0 : addCountBin18.loopR c_131 132 1 cpref_132_0 c_131 = cr_132_0 :=
  crstep_132_0

set_option maxRecDepth 16384 in
theorem cSeg132_1 : addCountBin18.loopR c_131 132 1 cpref_132_1 c_131 = c_132 :=
  cnt_loopR_step cSeg132_0 crstep_132_1

set_option maxRecDepth 16384 in
theorem c132 : runCountDp18 (bins18For 1) 132 1962 = c_132 :=
  runCountDp18_oneBin_of_loopR c131 cnonempty_132 crmax_132 ccoeffs_132 cSeg132_1

set_option maxRecDepth 16384 in
theorem cSeg133_0 : addCountBin18.loopR c_132 133 1 cpref_133_0 c_132 = cr_133_0 :=
  crstep_133_0

set_option maxRecDepth 16384 in
theorem cSeg133_1 : addCountBin18.loopR c_132 133 1 cpref_133_1 c_132 = c_133 :=
  cnt_loopR_step cSeg133_0 crstep_133_1

set_option maxRecDepth 16384 in
theorem c133 : runCountDp18 (bins18For 1) 133 1962 = c_133 :=
  runCountDp18_oneBin_of_loopR c132 cnonempty_133 crmax_133 ccoeffs_133 cSeg133_1

set_option maxRecDepth 16384 in
theorem cSeg134_0 : addCountBin18.loopR c_133 134 1 cpref_134_0 c_133 = cr_134_0 :=
  crstep_134_0

set_option maxRecDepth 16384 in
theorem cSeg134_1 : addCountBin18.loopR c_133 134 1 cpref_134_1 c_133 = c_134 :=
  cnt_loopR_step cSeg134_0 crstep_134_1

set_option maxRecDepth 16384 in
theorem c134 : runCountDp18 (bins18For 1) 134 1962 = c_134 :=
  runCountDp18_oneBin_of_loopR c133 cnonempty_134 crmax_134 ccoeffs_134 cSeg134_1

set_option maxRecDepth 16384 in
theorem cSeg135_0 : addCountBin18.loopR c_134 135 1 cpref_135_0 c_134 = cr_135_0 :=
  crstep_135_0

set_option maxRecDepth 16384 in
theorem cSeg135_1 : addCountBin18.loopR c_134 135 1 cpref_135_1 c_134 = c_135 :=
  cnt_loopR_step cSeg135_0 crstep_135_1

set_option maxRecDepth 16384 in
theorem c135 : runCountDp18 (bins18For 1) 135 1962 = c_135 :=
  runCountDp18_oneBin_of_loopR c134 cnonempty_135 crmax_135 ccoeffs_135 cSeg135_1

set_option maxRecDepth 16384 in
theorem cSeg136_0 : addCountBin18.loopR c_135 136 1 cpref_136_0 c_135 = cr_136_0 :=
  crstep_136_0

set_option maxRecDepth 16384 in
theorem cSeg136_1 : addCountBin18.loopR c_135 136 1 cpref_136_1 c_135 = c_136 :=
  cnt_loopR_step cSeg136_0 crstep_136_1

set_option maxRecDepth 16384 in
theorem c136 : runCountDp18 (bins18For 1) 136 1962 = c_136 :=
  runCountDp18_oneBin_of_loopR c135 cnonempty_136 crmax_136 ccoeffs_136 cSeg136_1

set_option maxRecDepth 16384 in
theorem cSeg137_0 : addCountBin18.loopR c_136 137 1 cpref_137_0 c_136 = cr_137_0 :=
  crstep_137_0

set_option maxRecDepth 16384 in
theorem cSeg137_1 : addCountBin18.loopR c_136 137 1 cpref_137_1 c_136 = c_137 :=
  cnt_loopR_step cSeg137_0 crstep_137_1

set_option maxRecDepth 16384 in
theorem c137 : runCountDp18 (bins18For 1) 137 1962 = c_137 :=
  runCountDp18_oneBin_of_loopR c136 cnonempty_137 crmax_137 ccoeffs_137 cSeg137_1

set_option maxRecDepth 16384 in
theorem cSeg138_0 : addCountBin18.loopR c_137 138 1 cpref_138_0 c_137 = cr_138_0 :=
  crstep_138_0

set_option maxRecDepth 16384 in
theorem cSeg138_1 : addCountBin18.loopR c_137 138 1 cpref_138_1 c_137 = c_138 :=
  cnt_loopR_step cSeg138_0 crstep_138_1

set_option maxRecDepth 16384 in
theorem c138 : runCountDp18 (bins18For 1) 138 1962 = c_138 :=
  runCountDp18_oneBin_of_loopR c137 cnonempty_138 crmax_138 ccoeffs_138 cSeg138_1

set_option maxRecDepth 16384 in
theorem cSeg139_0 : addCountBin18.loopR c_138 139 1 cpref_139_0 c_138 = cr_139_0 :=
  crstep_139_0

set_option maxRecDepth 16384 in
theorem cSeg139_1 : addCountBin18.loopR c_138 139 1 cpref_139_1 c_138 = c_139 :=
  cnt_loopR_step cSeg139_0 crstep_139_1

set_option maxRecDepth 16384 in
theorem c139 : runCountDp18 (bins18For 1) 139 1962 = c_139 :=
  runCountDp18_oneBin_of_loopR c138 cnonempty_139 crmax_139 ccoeffs_139 cSeg139_1

set_option maxRecDepth 16384 in
theorem cSeg140_0 : addCountBin18.loopR c_139 140 1 cpref_140_0 c_139 = cr_140_0 :=
  crstep_140_0

set_option maxRecDepth 16384 in
theorem cSeg140_1 : addCountBin18.loopR c_139 140 1 cpref_140_1 c_139 = c_140 :=
  cnt_loopR_step cSeg140_0 crstep_140_1

set_option maxRecDepth 16384 in
theorem c140 : runCountDp18 (bins18For 1) 140 1962 = c_140 :=
  runCountDp18_oneBin_of_loopR c139 cnonempty_140 crmax_140 ccoeffs_140 cSeg140_1

set_option maxRecDepth 16384 in
theorem cSeg141_0 : addCountBin18.loopR c_140 141 1 cpref_141_0 c_140 = cr_141_0 :=
  crstep_141_0

set_option maxRecDepth 16384 in
theorem cSeg141_1 : addCountBin18.loopR c_140 141 1 cpref_141_1 c_140 = c_141 :=
  cnt_loopR_step cSeg141_0 crstep_141_1

set_option maxRecDepth 16384 in
theorem c141 : runCountDp18 (bins18For 1) 141 1962 = c_141 :=
  runCountDp18_oneBin_of_loopR c140 cnonempty_141 crmax_141 ccoeffs_141 cSeg141_1

set_option maxRecDepth 16384 in
theorem cSeg142_0 : addCountBin18.loopR c_141 142 1 cpref_142_0 c_141 = cr_142_0 :=
  crstep_142_0

set_option maxRecDepth 16384 in
theorem cSeg142_1 : addCountBin18.loopR c_141 142 1 cpref_142_1 c_141 = c_142 :=
  cnt_loopR_step cSeg142_0 crstep_142_1

set_option maxRecDepth 16384 in
theorem c142 : runCountDp18 (bins18For 1) 142 1962 = c_142 :=
  runCountDp18_oneBin_of_loopR c141 cnonempty_142 crmax_142 ccoeffs_142 cSeg142_1

set_option maxRecDepth 16384 in
theorem cSeg143_0 : addCountBin18.loopR c_142 143 1 cpref_143_0 c_142 = cr_143_0 :=
  crstep_143_0

set_option maxRecDepth 16384 in
theorem cSeg143_1 : addCountBin18.loopR c_142 143 1 cpref_143_1 c_142 = c_143 :=
  cnt_loopR_step cSeg143_0 crstep_143_1

set_option maxRecDepth 16384 in
theorem c143 : runCountDp18 (bins18For 1) 143 1962 = c_143 :=
  runCountDp18_oneBin_of_loopR c142 cnonempty_143 crmax_143 ccoeffs_143 cSeg143_1

set_option maxRecDepth 16384 in
theorem cSeg144_0 : addCountBin18.loopR c_143 144 1 cpref_144_0 c_143 = cr_144_0 :=
  crstep_144_0

set_option maxRecDepth 16384 in
theorem cSeg144_1 : addCountBin18.loopR c_143 144 1 cpref_144_1 c_143 = c_144 :=
  cnt_loopR_step cSeg144_0 crstep_144_1

set_option maxRecDepth 16384 in
theorem c144 : runCountDp18 (bins18For 1) 144 1962 = c_144 :=
  runCountDp18_oneBin_of_loopR c143 cnonempty_144 crmax_144 ccoeffs_144 cSeg144_1

set_option maxRecDepth 16384 in
theorem cSeg145_0 : addCountBin18.loopR c_144 145 1 cpref_145_0 c_144 = cr_145_0 :=
  crstep_145_0

set_option maxRecDepth 16384 in
theorem cSeg145_1 : addCountBin18.loopR c_144 145 1 cpref_145_1 c_144 = c_145 :=
  cnt_loopR_step cSeg145_0 crstep_145_1

set_option maxRecDepth 16384 in
theorem c145 : runCountDp18 (bins18For 1) 145 1962 = c_145 :=
  runCountDp18_oneBin_of_loopR c144 cnonempty_145 crmax_145 ccoeffs_145 cSeg145_1

set_option maxRecDepth 16384 in
theorem cSeg146_0 : addCountBin18.loopR c_145 146 1 cpref_146_0 c_145 = cr_146_0 :=
  crstep_146_0

set_option maxRecDepth 16384 in
theorem cSeg146_1 : addCountBin18.loopR c_145 146 1 cpref_146_1 c_145 = c_146 :=
  cnt_loopR_step cSeg146_0 crstep_146_1

set_option maxRecDepth 16384 in
theorem c146 : runCountDp18 (bins18For 1) 146 1962 = c_146 :=
  runCountDp18_oneBin_of_loopR c145 cnonempty_146 crmax_146 ccoeffs_146 cSeg146_1

set_option maxRecDepth 16384 in
theorem cSeg147_0 : addCountBin18.loopR c_146 147 1 cpref_147_0 c_146 = cr_147_0 :=
  crstep_147_0

set_option maxRecDepth 16384 in
theorem cSeg147_1 : addCountBin18.loopR c_146 147 1 cpref_147_1 c_146 = c_147 :=
  cnt_loopR_step cSeg147_0 crstep_147_1

set_option maxRecDepth 16384 in
theorem c147 : runCountDp18 (bins18For 1) 147 1962 = c_147 :=
  runCountDp18_oneBin_of_loopR c146 cnonempty_147 crmax_147 ccoeffs_147 cSeg147_1

set_option maxRecDepth 16384 in
theorem cSeg148_0 : addCountBin18.loopR c_147 148 1 cpref_148_0 c_147 = cr_148_0 :=
  crstep_148_0

set_option maxRecDepth 16384 in
theorem cSeg148_1 : addCountBin18.loopR c_147 148 1 cpref_148_1 c_147 = c_148 :=
  cnt_loopR_step cSeg148_0 crstep_148_1

set_option maxRecDepth 16384 in
theorem c148 : runCountDp18 (bins18For 1) 148 1962 = c_148 :=
  runCountDp18_oneBin_of_loopR c147 cnonempty_148 crmax_148 ccoeffs_148 cSeg148_1

set_option maxRecDepth 16384 in
theorem cSeg149_0 : addCountBin18.loopR c_148 149 1 cpref_149_0 c_148 = cr_149_0 :=
  crstep_149_0

set_option maxRecDepth 16384 in
theorem cSeg149_1 : addCountBin18.loopR c_148 149 1 cpref_149_1 c_148 = c_149 :=
  cnt_loopR_step cSeg149_0 crstep_149_1

set_option maxRecDepth 16384 in
theorem c149 : runCountDp18 (bins18For 1) 149 1962 = c_149 :=
  runCountDp18_oneBin_of_loopR c148 cnonempty_149 crmax_149 ccoeffs_149 cSeg149_1

set_option maxRecDepth 16384 in
theorem cSeg150_0 : addCountBin18.loopR c_149 150 1 cpref_150_0 c_149 = cr_150_0 :=
  crstep_150_0

set_option maxRecDepth 16384 in
theorem cSeg150_1 : addCountBin18.loopR c_149 150 1 cpref_150_1 c_149 = c_150 :=
  cnt_loopR_step cSeg150_0 crstep_150_1

set_option maxRecDepth 16384 in
theorem c150 : runCountDp18 (bins18For 1) 150 1962 = c_150 :=
  runCountDp18_oneBin_of_loopR c149 cnonempty_150 crmax_150 ccoeffs_150 cSeg150_1

set_option maxRecDepth 16384 in
theorem cSeg151_0 : addCountBin18.loopR c_150 151 1 cpref_151_0 c_150 = cr_151_0 :=
  crstep_151_0

set_option maxRecDepth 16384 in
theorem cSeg151_1 : addCountBin18.loopR c_150 151 1 cpref_151_1 c_150 = c_151 :=
  cnt_loopR_step cSeg151_0 crstep_151_1

set_option maxRecDepth 16384 in
theorem c151 : runCountDp18 (bins18For 1) 151 1962 = c_151 :=
  runCountDp18_oneBin_of_loopR c150 cnonempty_151 crmax_151 ccoeffs_151 cSeg151_1

set_option maxRecDepth 16384 in
theorem cSeg152_0 : addCountBin18.loopR c_151 152 1 cpref_152_0 c_151 = cr_152_0 :=
  crstep_152_0

set_option maxRecDepth 16384 in
theorem cSeg152_1 : addCountBin18.loopR c_151 152 1 cpref_152_1 c_151 = c_152 :=
  cnt_loopR_step cSeg152_0 crstep_152_1

set_option maxRecDepth 16384 in
theorem c152 : runCountDp18 (bins18For 1) 152 1962 = c_152 :=
  runCountDp18_oneBin_of_loopR c151 cnonempty_152 crmax_152 ccoeffs_152 cSeg152_1

set_option maxRecDepth 16384 in
theorem cSeg153_0 : addCountBin18.loopR c_152 153 1 cpref_153_0 c_152 = cr_153_0 :=
  crstep_153_0

set_option maxRecDepth 16384 in
theorem cSeg153_1 : addCountBin18.loopR c_152 153 1 cpref_153_1 c_152 = c_153 :=
  cnt_loopR_step cSeg153_0 crstep_153_1

set_option maxRecDepth 16384 in
theorem c153 : runCountDp18 (bins18For 1) 153 1962 = c_153 :=
  runCountDp18_oneBin_of_loopR c152 cnonempty_153 crmax_153 ccoeffs_153 cSeg153_1

set_option maxRecDepth 16384 in
theorem cSeg154_0 : addCountBin18.loopR c_153 154 1 cpref_154_0 c_153 = cr_154_0 :=
  crstep_154_0

set_option maxRecDepth 16384 in
theorem cSeg154_1 : addCountBin18.loopR c_153 154 1 cpref_154_1 c_153 = c_154 :=
  cnt_loopR_step cSeg154_0 crstep_154_1

set_option maxRecDepth 16384 in
theorem c154 : runCountDp18 (bins18For 1) 154 1962 = c_154 :=
  runCountDp18_oneBin_of_loopR c153 cnonempty_154 crmax_154 ccoeffs_154 cSeg154_1

set_option maxRecDepth 16384 in
theorem cSeg155_0 : addCountBin18.loopR c_154 155 1 cpref_155_0 c_154 = cr_155_0 :=
  crstep_155_0

set_option maxRecDepth 16384 in
theorem cSeg155_1 : addCountBin18.loopR c_154 155 1 cpref_155_1 c_154 = c_155 :=
  cnt_loopR_step cSeg155_0 crstep_155_1

set_option maxRecDepth 16384 in
theorem c155 : runCountDp18 (bins18For 1) 155 1962 = c_155 :=
  runCountDp18_oneBin_of_loopR c154 cnonempty_155 crmax_155 ccoeffs_155 cSeg155_1

set_option maxRecDepth 16384 in
theorem cSeg156_0 : addCountBin18.loopR c_155 156 1 cpref_156_0 c_155 = cr_156_0 :=
  crstep_156_0

set_option maxRecDepth 16384 in
theorem cSeg156_1 : addCountBin18.loopR c_155 156 1 cpref_156_1 c_155 = c_156 :=
  cnt_loopR_step cSeg156_0 crstep_156_1

set_option maxRecDepth 16384 in
theorem c156 : runCountDp18 (bins18For 1) 156 1962 = c_156 :=
  runCountDp18_oneBin_of_loopR c155 cnonempty_156 crmax_156 ccoeffs_156 cSeg156_1

set_option maxRecDepth 16384 in
theorem cSeg157_0 : addCountBin18.loopR c_156 157 1 cpref_157_0 c_156 = cr_157_0 :=
  crstep_157_0

set_option maxRecDepth 16384 in
theorem cSeg157_1 : addCountBin18.loopR c_156 157 1 cpref_157_1 c_156 = c_157 :=
  cnt_loopR_step cSeg157_0 crstep_157_1

set_option maxRecDepth 16384 in
theorem c157 : runCountDp18 (bins18For 1) 157 1962 = c_157 :=
  runCountDp18_oneBin_of_loopR c156 cnonempty_157 crmax_157 ccoeffs_157 cSeg157_1

set_option maxRecDepth 16384 in
theorem cSeg158_0 : addCountBin18.loopR c_157 158 1 cpref_158_0 c_157 = cr_158_0 :=
  crstep_158_0

set_option maxRecDepth 16384 in
theorem cSeg158_1 : addCountBin18.loopR c_157 158 1 cpref_158_1 c_157 = c_158 :=
  cnt_loopR_step cSeg158_0 crstep_158_1

set_option maxRecDepth 16384 in
theorem c158 : runCountDp18 (bins18For 1) 158 1962 = c_158 :=
  runCountDp18_oneBin_of_loopR c157 cnonempty_158 crmax_158 ccoeffs_158 cSeg158_1

set_option maxRecDepth 16384 in
theorem cSeg159_0 : addCountBin18.loopR c_158 159 1 cpref_159_0 c_158 = cr_159_0 :=
  crstep_159_0

set_option maxRecDepth 16384 in
theorem cSeg159_1 : addCountBin18.loopR c_158 159 1 cpref_159_1 c_158 = c_159 :=
  cnt_loopR_step cSeg159_0 crstep_159_1

set_option maxRecDepth 16384 in
theorem c159 : runCountDp18 (bins18For 1) 159 1962 = c_159 :=
  runCountDp18_oneBin_of_loopR c158 cnonempty_159 crmax_159 ccoeffs_159 cSeg159_1

set_option maxRecDepth 16384 in
theorem cSeg160_0 : addCountBin18.loopR c_159 160 1 cpref_160_0 c_159 = cr_160_0 :=
  crstep_160_0

set_option maxRecDepth 16384 in
theorem cSeg160_1 : addCountBin18.loopR c_159 160 1 cpref_160_1 c_159 = c_160 :=
  cnt_loopR_step cSeg160_0 crstep_160_1

set_option maxRecDepth 16384 in
theorem c160 : runCountDp18 (bins18For 1) 160 1962 = c_160 :=
  runCountDp18_oneBin_of_loopR c159 cnonempty_160 crmax_160 ccoeffs_160 cSeg160_1

set_option maxRecDepth 16384 in
theorem cSeg161_0 : addCountBin18.loopR c_160 161 1 cpref_161_0 c_160 = cr_161_0 :=
  crstep_161_0

set_option maxRecDepth 16384 in
theorem cSeg161_1 : addCountBin18.loopR c_160 161 1 cpref_161_1 c_160 = c_161 :=
  cnt_loopR_step cSeg161_0 crstep_161_1

set_option maxRecDepth 16384 in
theorem c161 : runCountDp18 (bins18For 1) 161 1962 = c_161 :=
  runCountDp18_oneBin_of_loopR c160 cnonempty_161 crmax_161 ccoeffs_161 cSeg161_1

set_option maxRecDepth 16384 in
theorem cSeg162_0 : addCountBin18.loopR c_161 162 1 cpref_162_0 c_161 = cr_162_0 :=
  crstep_162_0

set_option maxRecDepth 16384 in
theorem cSeg162_1 : addCountBin18.loopR c_161 162 1 cpref_162_1 c_161 = c_162 :=
  cnt_loopR_step cSeg162_0 crstep_162_1

set_option maxRecDepth 16384 in
theorem c162 : runCountDp18 (bins18For 1) 162 1962 = c_162 :=
  runCountDp18_oneBin_of_loopR c161 cnonempty_162 crmax_162 ccoeffs_162 cSeg162_1

set_option maxRecDepth 16384 in
theorem cSeg163_0 : addCountBin18.loopR c_162 163 1 cpref_163_0 c_162 = cr_163_0 :=
  crstep_163_0

set_option maxRecDepth 16384 in
theorem cSeg163_1 : addCountBin18.loopR c_162 163 1 cpref_163_1 c_162 = c_163 :=
  cnt_loopR_step cSeg163_0 crstep_163_1

set_option maxRecDepth 16384 in
theorem c163 : runCountDp18 (bins18For 1) 163 1962 = c_163 :=
  runCountDp18_oneBin_of_loopR c162 cnonempty_163 crmax_163 ccoeffs_163 cSeg163_1

set_option maxRecDepth 16384 in
theorem cSeg164_0 : addCountBin18.loopR c_163 164 1 cpref_164_0 c_163 = cr_164_0 :=
  crstep_164_0

set_option maxRecDepth 16384 in
theorem cSeg164_1 : addCountBin18.loopR c_163 164 1 cpref_164_1 c_163 = c_164 :=
  cnt_loopR_step cSeg164_0 crstep_164_1

set_option maxRecDepth 16384 in
theorem c164 : runCountDp18 (bins18For 1) 164 1962 = c_164 :=
  runCountDp18_oneBin_of_loopR c163 cnonempty_164 crmax_164 ccoeffs_164 cSeg164_1

set_option maxRecDepth 16384 in
theorem cSeg165_0 : addCountBin18.loopR c_164 165 1 cpref_165_0 c_164 = cr_165_0 :=
  crstep_165_0

set_option maxRecDepth 16384 in
theorem cSeg165_1 : addCountBin18.loopR c_164 165 1 cpref_165_1 c_164 = c_165 :=
  cnt_loopR_step cSeg165_0 crstep_165_1

set_option maxRecDepth 16384 in
theorem c165 : runCountDp18 (bins18For 1) 165 1962 = c_165 :=
  runCountDp18_oneBin_of_loopR c164 cnonempty_165 crmax_165 ccoeffs_165 cSeg165_1

set_option maxRecDepth 16384 in
theorem cSeg166_0 : addCountBin18.loopR c_165 166 1 cpref_166_0 c_165 = cr_166_0 :=
  crstep_166_0

set_option maxRecDepth 16384 in
theorem cSeg166_1 : addCountBin18.loopR c_165 166 1 cpref_166_1 c_165 = c_166 :=
  cnt_loopR_step cSeg166_0 crstep_166_1

set_option maxRecDepth 16384 in
theorem c166 : runCountDp18 (bins18For 1) 166 1962 = c_166 :=
  runCountDp18_oneBin_of_loopR c165 cnonempty_166 crmax_166 ccoeffs_166 cSeg166_1

set_option maxRecDepth 16384 in
theorem cSeg167_0 : addCountBin18.loopR c_166 167 1 cpref_167_0 c_166 = cr_167_0 :=
  crstep_167_0

set_option maxRecDepth 16384 in
theorem cSeg167_1 : addCountBin18.loopR c_166 167 1 cpref_167_1 c_166 = c_167 :=
  cnt_loopR_step cSeg167_0 crstep_167_1

set_option maxRecDepth 16384 in
theorem c167 : runCountDp18 (bins18For 1) 167 1962 = c_167 :=
  runCountDp18_oneBin_of_loopR c166 cnonempty_167 crmax_167 ccoeffs_167 cSeg167_1

end K2Combined.High
end BuchstabSwitchingK2.FiniteSlabs
