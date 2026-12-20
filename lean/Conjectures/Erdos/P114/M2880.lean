import Conjectures.Erdos.P114.M2851
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop009_ok : grid.topCorrect 6 32 16 radix rowTop009 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop010_ok : grid.topCorrect 6 32 32 radix rowTop010 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop011_ok : grid.topCorrect 6 40 8 radix rowTop011 := by decide +kernel
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop006_ok : grid.topCorrect 6 16 16 radix rowTop006 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop007_ok : grid.topCorrect 6 24 8 radix rowTop007 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop008_ok : grid.topCorrect 6 32 8 radix rowTop008 := by decide +kernel
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop003_ok : grid.topCorrect 6 0 64 radix rowTop003 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop004_ok : grid.topCorrect 6 8 8 radix rowTop004 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop005_ok : grid.topCorrect 6 16 8 radix rowTop005 := by decide +kernel
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop000_ok : grid.topCorrect 6 0 8 radix rowTop000 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop001_ok : grid.topCorrect 6 0 16 radix rowTop001 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowTop002_ok : grid.topCorrect 6 0 32 radix rowTop002 := by decide +kernel
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow009_ok : grid.lowCorrect 1 96 24 rowLow009 :=
  grid.lowCorrect_of_window 0 24 1512 lowSpan24 lowSpan24_ok 96 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow010_ok : grid.lowCorrect 1 120 24 rowLow010 :=
  grid.lowCorrect_of_window 0 24 1512 lowSpan24 lowSpan24_ok 120 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow011_ok : grid.lowCorrect 1 144 24 rowLow011 :=
  grid.lowCorrect_of_window 0 24 1512 lowSpan24 lowSpan24_ok 144 (by decide)
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow006_ok : grid.lowCorrect 1 72 12 rowLow006 :=
  grid.lowCorrect_of_window 48 12 1284 lowSpan12 lowSpan12_ok 24 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow007_ok : grid.lowCorrect 1 72 24 rowLow007 :=
  grid.lowCorrect_of_window 0 24 1512 lowSpan24 lowSpan24_ok 72 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow008_ok : grid.lowCorrect 1 84 12 rowLow008 :=
  grid.lowCorrect_of_window 48 12 1284 lowSpan12 lowSpan12_ok 36 (by decide)
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow003_ok : grid.lowCorrect 1 48 12 rowLow003 :=
  grid.lowCorrect_of_window 48 12 1284 lowSpan12 lowSpan12_ok 0 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow004_ok : grid.lowCorrect 1 48 24 rowLow004 :=
  grid.lowCorrect_of_window 0 24 1512 lowSpan24 lowSpan24_ok 48 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow005_ok : grid.lowCorrect 1 60 12 rowLow005 :=
  grid.lowCorrect_of_window 48 12 1284 lowSpan12 lowSpan12_ok 12 (by decide)
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow000_ok : grid.lowCorrect 1 0 24 rowLow000 :=
  grid.lowCorrect_of_window 0 24 1512 lowSpan24 lowSpan24_ok 0 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow001_ok : grid.lowCorrect 1 0 48 rowLow001 :=
  grid.lowCorrect_of_window 0 48 1488 lowSpan48 lowSpan48_ok 0 (by decide)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem rowLow002_ok : grid.lowCorrect 1 24 24 rowLow002 :=
  grid.lowCorrect_of_window 0 24 1512 lowSpan24 lowSpan24_ok 24 (by decide)
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
