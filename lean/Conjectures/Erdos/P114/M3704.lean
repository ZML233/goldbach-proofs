import Conjectures.Erdos.P114.M3560
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow072_ok : grid.lowCorrect 1 1344 32 rowLow072 :=
  grid.lowCorrect_of_window 384 32 3296 lowSpan32 lowSpan32_ok 960 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow073_ok : grid.lowCorrect 1 1344 64 rowLow073 :=
  grid.lowCorrect_of_window 0 64 4032 lowSpan64 lowSpan64_ok 1344 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow074_ok : grid.lowCorrect 1 1376 32 rowLow074 :=
  grid.lowCorrect_of_window 384 32 3296 lowSpan32 lowSpan32_ok 992 (by decide)
end EHP.Certificates.SepticFineStrips.LargeTop
