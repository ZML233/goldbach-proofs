import Conjectures.Erdos.P114.M2860
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop021_ok : grid.topCorrect 7 219 74 radix rowTop021 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop022_ok : grid.topCorrect 7 237 19 radix rowTop022 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop023_ok : grid.topCorrect 7 256 37 radix rowTop023 := by decide +kernel
end EHP.Certificates.SepticFineStrips.LargeTop
end
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop018_ok : grid.topCorrect 7 200 19 radix rowTop018 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop019_ok : grid.topCorrect 7 219 18 radix rowTop019 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop020_ok : grid.topCorrect 7 219 37 radix rowTop020 := by decide +kernel
end EHP.Certificates.SepticFineStrips.LargeTop
end
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop015_ok : grid.topCorrect 7 146 147 radix rowTop015 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop016_ok : grid.topCorrect 7 182 18 radix rowTop016 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop017_ok : grid.topCorrect 7 182 37 radix rowTop017 := by decide +kernel
end EHP.Certificates.SepticFineStrips.LargeTop
end
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop012_ok : grid.topCorrect 7 127 19 radix rowTop012 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop013_ok : grid.topCorrect 7 146 36 radix rowTop013 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop014_ok : grid.topCorrect 7 146 73 radix rowTop014 := by decide +kernel
end EHP.Certificates.SepticFineStrips.LargeTop
end
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow021_ok : grid.lowCorrect 1 576 64 rowLow021 :=
  grid.lowCorrect_of_window 0 64 4032 lowSpan64 lowSpan64_ok 576 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow022_ok : grid.lowCorrect 1 608 32 rowLow022 :=
  grid.lowCorrect_of_window 384 32 3296 lowSpan32 lowSpan32_ok 224 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow023_ok : grid.lowCorrect 1 640 32 rowLow023 :=
  grid.lowCorrect_of_window 384 32 3296 lowSpan32 lowSpan32_ok 256 (by decide)
end EHP.Certificates.SepticFineStrips.LargeTop
end
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow018_ok : grid.lowCorrect 1 528 16 rowLow018 :=
  grid.lowCorrect_of_window 448 16 2864 lowSpan16 lowSpan16_ok 80 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow019_ok : grid.lowCorrect 1 544 32 rowLow019 :=
  grid.lowCorrect_of_window 384 32 3296 lowSpan32 lowSpan32_ok 160 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow020_ok : grid.lowCorrect 1 576 32 rowLow020 :=
  grid.lowCorrect_of_window 384 32 3296 lowSpan32 lowSpan32_ok 192 (by decide)
end EHP.Certificates.SepticFineStrips.LargeTop
end
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow015_ok : grid.lowCorrect 1 512 16 rowLow015 :=
  grid.lowCorrect_of_window 448 16 2864 lowSpan16 lowSpan16_ok 64 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow016_ok : grid.lowCorrect 1 512 32 rowLow016 :=
  grid.lowCorrect_of_window 384 32 3296 lowSpan32 lowSpan32_ok 128 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow017_ok : grid.lowCorrect 1 512 64 rowLow017 :=
  grid.lowCorrect_of_window 0 64 4032 lowSpan64 lowSpan64_ok 512 (by decide)
end EHP.Certificates.SepticFineStrips.LargeTop
end
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow012_ok : grid.lowCorrect 1 480 16 rowLow012 :=
  grid.lowCorrect_of_window 448 16 2864 lowSpan16 lowSpan16_ok 32 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow013_ok : grid.lowCorrect 1 480 32 rowLow013 :=
  grid.lowCorrect_of_window 384 32 3296 lowSpan32 lowSpan32_ok 96 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow014_ok : grid.lowCorrect 1 496 16 rowLow014 :=
  grid.lowCorrect_of_window 448 16 2864 lowSpan16 lowSpan16_ok 48 (by decide)
end EHP.Certificates.SepticFineStrips.LargeTop
end
