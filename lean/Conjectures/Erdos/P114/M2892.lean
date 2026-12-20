import Conjectures.Erdos.P114.M2853
section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop009_ok : grid.topCorrect 6 64 64 radix rowTop009 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop010_ok : grid.topCorrect 6 80 16 radix rowTop010 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop011_ok : grid.topCorrect 6 96 16 radix rowTop011 := by decide +kernel
end EHP.Certificates.SexticLinearStrips.SmallFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop006_ok : grid.topCorrect 6 48 16 radix rowTop006 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop007_ok : grid.topCorrect 6 64 16 radix rowTop007 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop008_ok : grid.topCorrect 6 64 32 radix rowTop008 := by decide +kernel
end EHP.Certificates.SexticLinearStrips.SmallFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop003_ok : grid.topCorrect 6 16 16 radix rowTop003 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop004_ok : grid.topCorrect 6 32 16 radix rowTop004 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop005_ok : grid.topCorrect 6 32 32 radix rowTop005 := by decide +kernel
end EHP.Certificates.SexticLinearStrips.SmallFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop000_ok : grid.topCorrect 6 0 16 radix rowTop000 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop001_ok : grid.topCorrect 6 0 32 radix rowTop001 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop002_ok : grid.topCorrect 6 0 64 radix rowTop002 := by decide +kernel
end EHP.Certificates.SexticLinearStrips.SmallFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow009_ok : grid.lowCorrect 1 66 6 rowLow009 :=
  grid.lowCorrect_of_window 36 6 1458 lowSpan6 lowSpan6_ok 30 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow010_ok : grid.lowCorrect 1 72 6 rowLow010 :=
  grid.lowCorrect_of_window 36 6 1458 lowSpan6 lowSpan6_ok 36 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow011_ok : grid.lowCorrect 1 78 6 rowLow011 :=
  grid.lowCorrect_of_window 36 6 1458 lowSpan6 lowSpan6_ok 42 (by decide)
end EHP.Certificates.SexticLinearStrips.SmallFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow006_ok : grid.lowCorrect 1 48 6 rowLow006 :=
  grid.lowCorrect_of_window 36 6 1458 lowSpan6 lowSpan6_ok 12 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow007_ok : grid.lowCorrect 1 54 6 rowLow007 :=
  grid.lowCorrect_of_window 36 6 1458 lowSpan6 lowSpan6_ok 18 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow008_ok : grid.lowCorrect 1 60 6 rowLow008 :=
  grid.lowCorrect_of_window 36 6 1458 lowSpan6 lowSpan6_ok 24 (by decide)
end EHP.Certificates.SexticLinearStrips.SmallFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow003_ok : grid.lowCorrect 1 36 6 rowLow003 :=
  grid.lowCorrect_of_window 36 6 1458 lowSpan6 lowSpan6_ok 0 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow004_ok : grid.lowCorrect 1 36 12 rowLow004 :=
  grid.lowCorrect_of_window 0 12 1524 lowSpan12 lowSpan12_ok 36 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow005_ok : grid.lowCorrect 1 42 6 rowLow005 :=
  grid.lowCorrect_of_window 36 6 1458 lowSpan6 lowSpan6_ok 6 (by decide)
end EHP.Certificates.SexticLinearStrips.SmallFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow000_ok : grid.lowCorrect 1 0 12 rowLow000 :=
  grid.lowCorrect_of_window 0 12 1524 lowSpan12 lowSpan12_ok 0 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow001_ok : grid.lowCorrect 1 12 12 rowLow001 :=
  grid.lowCorrect_of_window 0 12 1524 lowSpan12 lowSpan12_ok 12 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow002_ok : grid.lowCorrect 1 24 12 rowLow002 :=
  grid.lowCorrect_of_window 0 12 1524 lowSpan12 lowSpan12_ok 24 (by decide)
end EHP.Certificates.SexticLinearStrips.SmallFourth
end
