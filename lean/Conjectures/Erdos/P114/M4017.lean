import Conjectures.Erdos.P114.M3944
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow108_ok : grid.lowCorrect 1 708 6 rowLow108 :=
  grid.lowCorrect_of_window 36 6 1458 lowSpan6 lowSpan6_ok 672 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow109_ok : grid.lowCorrect 1 714 6 rowLow109 :=
  grid.lowCorrect_of_window 36 6 1458 lowSpan6 lowSpan6_ok 678 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow110_ok : grid.lowCorrect 1 720 6 rowLow110 :=
  grid.lowCorrect_of_window 36 6 1458 lowSpan6 lowSpan6_ok 684 (by decide)
end EHP.Certificates.SexticLinearStrips.SmallFourth
