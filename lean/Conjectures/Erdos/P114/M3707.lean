import Conjectures.Erdos.P114.M3560
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow078_ok : grid.lowCorrect 1 1600 32 rowLow078 :=
  grid.lowCorrect_of_window 384 32 3296 lowSpan32 lowSpan32_ok 1216 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow079_ok : grid.lowCorrect 1 1600 64 rowLow079 :=
  grid.lowCorrect_of_window 0 64 4032 lowSpan64 lowSpan64_ok 1600 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow080_ok : grid.lowCorrect 1 1632 32 rowLow080 :=
  grid.lowCorrect_of_window 384 32 3296 lowSpan32 lowSpan32_ok 1248 (by decide)
end EHP.Certificates.SepticFineStrips.LargeTop
end
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow075_ok : grid.lowCorrect 1 1408 64 rowLow075 :=
  grid.lowCorrect_of_window 0 64 4032 lowSpan64 lowSpan64_ok 1408 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow076_ok : grid.lowCorrect 1 1472 64 rowLow076 :=
  grid.lowCorrect_of_window 0 64 4032 lowSpan64 lowSpan64_ok 1472 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow077_ok : grid.lowCorrect 1 1536 64 rowLow077 :=
  grid.lowCorrect_of_window 0 64 4032 lowSpan64 lowSpan64_ok 1536 (by decide)
end EHP.Certificates.SepticFineStrips.LargeTop
end
section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow081_ok : grid.lowCorrect 1 1664 64 rowLow081 :=
  grid.lowCorrect_of_window 0 64 4032 lowSpan64 lowSpan64_ok 1664 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow082_ok : grid.lowCorrect 1 1728 64 rowLow082 :=
  grid.lowCorrect_of_window 0 64 4032 lowSpan64 lowSpan64_ok 1728 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow083_ok : grid.lowCorrect 1 1792 64 rowLow083 :=
  grid.lowCorrect_of_window 0 64 4032 lowSpan64 lowSpan64_ok 1792 (by decide)
end EHP.Certificates.SepticFineStrips.LargeTop
end
