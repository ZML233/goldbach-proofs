import Conjectures.Erdos.P114.M2841
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop009_ok : grid.topCorrect 7 91 18 radix rowTop009 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop010_ok : grid.topCorrect 7 109 18 radix rowTop010 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop011_ok : grid.topCorrect 7 109 37 radix rowTop011 := by decide +kernel
end EHP.Certificates.SepticFineStrips.LargeTop
end
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop006_ok : grid.topCorrect 7 73 18 radix rowTop006 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop007_ok : grid.topCorrect 7 73 36 radix rowTop007 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop008_ok : grid.topCorrect 7 73 73 radix rowTop008 := by decide +kernel
end EHP.Certificates.SepticFineStrips.LargeTop
end
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop003_ok : grid.topCorrect 7 36 18 radix rowTop003 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop004_ok : grid.topCorrect 7 36 37 radix rowTop004 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop005_ok : grid.topCorrect 7 54 19 radix rowTop005 := by decide +kernel
end EHP.Certificates.SepticFineStrips.LargeTop
end
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop000_ok : grid.topCorrect 7 0 36 radix rowTop000 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop001_ok : grid.topCorrect 7 0 73 radix rowTop001 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop002_ok : grid.topCorrect 7 0 146 radix rowTop002 := by decide +kernel
end EHP.Certificates.SepticFineStrips.LargeTop
end
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow009_ok : grid.lowCorrect 1 448 16 rowLow009 :=
  grid.lowCorrect_of_window 448 16 2864 lowSpan16 lowSpan16_ok 0 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow010_ok : grid.lowCorrect 1 448 32 rowLow010 :=
  grid.lowCorrect_of_window 384 32 3296 lowSpan32 lowSpan32_ok 64 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow011_ok : grid.lowCorrect 1 464 16 rowLow011 :=
  grid.lowCorrect_of_window 448 16 2864 lowSpan16 lowSpan16_ok 16 (by decide)
end EHP.Certificates.SepticFineStrips.LargeTop
end
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow006_ok : grid.lowCorrect 1 384 32 rowLow006 :=
  grid.lowCorrect_of_window 384 32 3296 lowSpan32 lowSpan32_ok 0 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow007_ok : grid.lowCorrect 1 384 64 rowLow007 :=
  grid.lowCorrect_of_window 0 64 4032 lowSpan64 lowSpan64_ok 384 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow008_ok : grid.lowCorrect 1 416 32 rowLow008 :=
  grid.lowCorrect_of_window 384 32 3296 lowSpan32 lowSpan32_ok 32 (by decide)
end EHP.Certificates.SepticFineStrips.LargeTop
end
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow003_ok : grid.lowCorrect 1 192 64 rowLow003 :=
  grid.lowCorrect_of_window 0 64 4032 lowSpan64 lowSpan64_ok 192 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow004_ok : grid.lowCorrect 1 256 64 rowLow004 :=
  grid.lowCorrect_of_window 0 64 4032 lowSpan64 lowSpan64_ok 256 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow005_ok : grid.lowCorrect 1 320 64 rowLow005 :=
  grid.lowCorrect_of_window 0 64 4032 lowSpan64 lowSpan64_ok 320 (by decide)
end EHP.Certificates.SepticFineStrips.LargeTop
end
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow000_ok : grid.lowCorrect 1 0 64 rowLow000 :=
  grid.lowCorrect_of_window 0 64 4032 lowSpan64 lowSpan64_ok 0 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow001_ok : grid.lowCorrect 1 64 64 rowLow001 :=
  grid.lowCorrect_of_window 0 64 4032 lowSpan64 lowSpan64_ok 64 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow002_ok : grid.lowCorrect 1 128 64 rowLow002 :=
  grid.lowCorrect_of_window 0 64 4032 lowSpan64 lowSpan64_ok 128 (by decide)
end EHP.Certificates.SepticFineStrips.LargeTop
end
