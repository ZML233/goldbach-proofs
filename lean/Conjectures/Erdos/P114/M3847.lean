import Conjectures.Erdos.P114.M3704
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow084_ok : grid.lowCorrect 1 1856 64 rowLow084 :=
  grid.lowCorrect_of_window 0 64 4032 lowSpan64 lowSpan64_ok 1856 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow085_ok : grid.lowCorrect 1 1920 64 rowLow085 :=
  grid.lowCorrect_of_window 0 64 4032 lowSpan64 lowSpan64_ok 1920 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow086_ok : grid.lowCorrect 1 1984 64 rowLow086 :=
  grid.lowCorrect_of_window 0 64 4032 lowSpan64 lowSpan64_ok 1984 (by decide)
end EHP.Certificates.SepticFineStrips.LargeTop
