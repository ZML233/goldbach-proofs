import Conjectures.Erdos.P114.M3867
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow105_ok : grid.lowCorrect 1 690 6 rowLow105 :=
  grid.lowCorrect_of_window 36 6 1458 lowSpan6 lowSpan6_ok 654 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow106_ok : grid.lowCorrect 1 696 6 rowLow106 :=
  grid.lowCorrect_of_window 36 6 1458 lowSpan6 lowSpan6_ok 660 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow107_ok : grid.lowCorrect 1 702 6 rowLow107 :=
  grid.lowCorrect_of_window 36 6 1458 lowSpan6 lowSpan6_ok 666 (by decide)
end EHP.Certificates.SexticLinearStrips.SmallFourth
