import Conjectures.Erdos.P114.M3116
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop033_ok : grid.topCorrect 7 402 37 radix rowTop033 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop034_ok : grid.topCorrect 7 420 19 radix rowTop034 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop035_ok : grid.topCorrect 7 439 36 radix rowTop035 := by decide +kernel
end EHP.Certificates.SepticFineStrips.LargeTop
end
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop030_ok : grid.topCorrect 7 366 36 radix rowTop030 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop031_ok : grid.topCorrect 7 366 73 radix rowTop031 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop032_ok : grid.topCorrect 7 402 18 radix rowTop032 := by decide +kernel
end EHP.Certificates.SepticFineStrips.LargeTop
end
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop027_ok : grid.topCorrect 7 329 18 radix rowTop027 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop028_ok : grid.topCorrect 7 329 37 radix rowTop028 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop029_ok : grid.topCorrect 7 347 19 radix rowTop029 := by decide +kernel
end EHP.Certificates.SepticFineStrips.LargeTop
end
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop024_ok : grid.topCorrect 7 293 36 radix rowTop024 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop025_ok : grid.topCorrect 7 293 73 radix rowTop025 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop026_ok : grid.topCorrect 7 293 146 radix rowTop026 := by decide +kernel
end EHP.Certificates.SepticFineStrips.LargeTop
end
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow033_ok : grid.lowCorrect 1 800 16 rowLow033 :=
  grid.lowCorrect_of_window 448 16 2864 lowSpan16 lowSpan16_ok 352 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow034_ok : grid.lowCorrect 1 800 32 rowLow034 :=
  grid.lowCorrect_of_window 384 32 3296 lowSpan32 lowSpan32_ok 416 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow035_ok : grid.lowCorrect 1 816 16 rowLow035 :=
  grid.lowCorrect_of_window 448 16 2864 lowSpan16 lowSpan16_ok 368 (by decide)
end EHP.Certificates.SepticFineStrips.LargeTop
end
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow030_ok : grid.lowCorrect 1 768 32 rowLow030 :=
  grid.lowCorrect_of_window 384 32 3296 lowSpan32 lowSpan32_ok 384 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow031_ok : grid.lowCorrect 1 768 64 rowLow031 :=
  grid.lowCorrect_of_window 0 64 4032 lowSpan64 lowSpan64_ok 768 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow032_ok : grid.lowCorrect 1 784 16 rowLow032 :=
  grid.lowCorrect_of_window 448 16 2864 lowSpan16 lowSpan16_ok 336 (by decide)
end EHP.Certificates.SepticFineStrips.LargeTop
end
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow027_ok : grid.lowCorrect 1 704 64 rowLow027 :=
  grid.lowCorrect_of_window 0 64 4032 lowSpan64 lowSpan64_ok 704 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow028_ok : grid.lowCorrect 1 736 32 rowLow028 :=
  grid.lowCorrect_of_window 384 32 3296 lowSpan32 lowSpan32_ok 352 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow029_ok : grid.lowCorrect 1 768 16 rowLow029 :=
  grid.lowCorrect_of_window 448 16 2864 lowSpan16 lowSpan16_ok 320 (by decide)
end EHP.Certificates.SepticFineStrips.LargeTop
end
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow024_ok : grid.lowCorrect 1 640 64 rowLow024 :=
  grid.lowCorrect_of_window 0 64 4032 lowSpan64 lowSpan64_ok 640 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow025_ok : grid.lowCorrect 1 672 32 rowLow025 :=
  grid.lowCorrect_of_window 384 32 3296 lowSpan32 lowSpan32_ok 288 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow026_ok : grid.lowCorrect 1 704 32 rowLow026 :=
  grid.lowCorrect_of_window 384 32 3296 lowSpan32 lowSpan32_ok 320 (by decide)
end EHP.Certificates.SepticFineStrips.LargeTop
end
