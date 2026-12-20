import Conjectures.Erdos.P114.M3296
import Conjectures.Erdos.P114.M2837
import Conjectures.Erdos.P114.M2833W
import Conjectures.Erdos.P114.M3148
import Conjectures.Erdos.P114.M2892
import Conjectures.Erdos.P114.M3154
import Conjectures.Erdos.P114.M3222
import Conjectures.Erdos.P114.M3217
section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y00 : ∀ j : Fin 49, integerCell 17 0 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y01 : ∀ j : Fin 49, integerCell 17 1 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y02 : ∀ j : Fin 49, integerCell 17 2 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y03 : ∀ j : Fin 49, integerCell 17 3 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y04 : ∀ j : Fin 49, integerCell 17 4 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y05 : ∀ j : Fin 49, integerCell 17 5 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y06 : ∀ j : Fin 49, integerCell 17 6 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y07 : ∀ j : Fin 49, integerCell 17 7 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y08 : ∀ j : Fin 49, integerCell 17 8 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y09 : ∀ j : Fin 49, integerCell 17 9 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y10 : ∀ j : Fin 49, integerCell 17 10 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y11 : ∀ j : Fin 49, integerCell 17 11 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y12 : ∀ j : Fin 49, integerCell 17 12 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y13 : ∀ j : Fin 49, integerCell 17 13 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y14 : ∀ j : Fin 49, integerCell 17 14 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y15 : ∀ j : Fin 49, integerCell 17 15 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y16 : ∀ j : Fin 49, integerCell 17 16 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y17 : ∀ j : Fin 49, integerCell 17 17 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y18 : ∀ j : Fin 49, integerCell 17 18 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y19 : ∀ j : Fin 49, integerCell 17 19 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y20 : ∀ j : Fin 49, integerCell 17 20 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y21 : ∀ j : Fin 49, integerCell 17 21 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y22 : ∀ j : Fin 49, integerCell 17 22 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y23 : ∀ j : Fin 49, integerCell 17 23 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y24 : ∀ j : Fin 49, integerCell 17 24 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem cells17 : ∀ y : Fin 25, ∀ j : Fin 49, valid 17 y.val j.val := by
  rintro ⟨y,hy⟩ j
  apply integerCell_sound
  interval_cases y
  · exact y00 j
  · exact y01 j
  · exact y02 j
  · exact y03 j
  · exact y04 j
  · exact y05 j
  · exact y06 j
  · exact y07 j
  · exact y08 j
  · exact y09 j
  · exact y10 j
  · exact y11 j
  · exact y12 j
  · exact y13 j
  · exact y14 j
  · exact y15 j
  · exact y16 j
  · exact y17 j
  · exact y18 j
  · exact y19 j
  · exact y20 j
  · exact y21 j
  · exact y22 j
  · exact y23 j
  · exact y24 j
end EHP.Certificates.SexticLinearStrips.SmallFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0000111001 : Box 128 32 42 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,42,6⟩ radix rowTop015 rowLow005 rowTop015_ok rowLow005_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0000111010 : Box 160 32 36 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,36,6⟩ radix rowTop019 rowLow003 rowTop019_ok rowLow003_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0000111011 : Box 160 32 42 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,42,6⟩ radix rowTop019 rowLow005 rowTop019_ok rowLow005_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box000011110 : Box 192 32 36 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,36,12⟩ radix rowTop022 rowLow004 rowTop022_ok rowLow004_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box000011111 : Box 224 32 36 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,36,12⟩ radix rowTop026 rowLow004 rowTop026_ok rowLow004_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0001000000 : Box 0 32 48 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,48,6⟩ radix rowTop001 rowLow006 rowTop001_ok rowLow006_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0001000001 : Box 32 32 48 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,48,6⟩ radix rowTop005 rowLow006 rowTop005_ok rowLow006_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0001000010 : Box 0 32 54 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,54,6⟩ radix rowTop001 rowLow007 rowTop001_ok rowLow007_ok (by decide +kernel)
end EHP.Certificates.SexticLinearStrips.SmallFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0001011011 : Box 160 32 66 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,66,6⟩ radix rowTop019 rowLow009 rowTop019_ok rowLow009_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0001011100 : Box 192 32 60 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,60,6⟩ radix rowTop022 rowLow008 rowTop022_ok rowLow008_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0001011101 : Box 192 32 66 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,66,6⟩ radix rowTop022 rowLow009 rowTop022_ok rowLow009_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0001011110 : Box 224 32 60 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,60,6⟩ radix rowTop026 rowLow008 rowTop026_ok rowLow008_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0001011111 : Box 224 32 66 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,66,6⟩ radix rowTop026 rowLow009 rowTop026_ok rowLow009_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0001100000 : Box 0 32 72 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,72,6⟩ radix rowTop001 rowLow010 rowTop001_ok rowLow010_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0001100001 : Box 0 32 78 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,78,6⟩ radix rowTop001 rowLow011 rowTop001_ok rowLow011_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0001100010 : Box 32 32 72 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,72,6⟩ radix rowTop005 rowLow010 rowTop005_ok rowLow010_ok (by decide +kernel)
end EHP.Certificates.SexticLinearStrips.SmallFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0001111101 : Box 192 32 90 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,90,6⟩ radix rowTop022 rowLow014 rowTop022_ok rowLow014_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0001111110 : Box 224 32 84 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,84,6⟩ radix rowTop026 rowLow012 rowTop026_ok rowLow012_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0001111111 : Box 224 32 90 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,90,6⟩ radix rowTop026 rowLow014 rowTop026_ok rowLow014_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box001000000 : Box 0 32 96 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,96,12⟩ radix rowTop001 rowLow015 rowTop001_ok rowLow015_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box001000001 : Box 32 32 96 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,96,12⟩ radix rowTop005 rowLow015 rowTop005_ok rowLow015_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box00100001 : Box 0 64 108 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,108,12⟩ radix rowTop002 rowLow016 rowTop002_ok rowLow016_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box001000100 : Box 64 32 96 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,96,12⟩ radix rowTop008 rowLow015 rowTop008_ok rowLow015_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box001000101 : Box 96 32 96 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,96,12⟩ radix rowTop012 rowLow015 rowTop012_ok rowLow015_ok (by decide +kernel)
end EHP.Certificates.SexticLinearStrips.SmallFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0011011000 : Box 0 32 180 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,180,6⟩ radix rowTop001 rowLow022 rowTop001_ok rowLow022_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0011011001 : Box 0 32 186 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,186,6⟩ radix rowTop001 rowLow024 rowTop001_ok rowLow024_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0011011010 : Box 32 32 180 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,180,6⟩ radix rowTop005 rowLow022 rowTop005_ok rowLow022_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0011011011 : Box 32 32 186 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,186,6⟩ radix rowTop005 rowLow024 rowTop005_ok rowLow024_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box001101110 : Box 64 32 180 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,180,12⟩ radix rowTop008 rowLow023 rowTop008_ok rowLow023_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box001101111 : Box 96 32 180 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,180,12⟩ radix rowTop012 rowLow023 rowTop012_ok rowLow023_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box00111000 : Box 128 64 144 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,144,12⟩ radix rowTop016 rowLow019 rowTop016_ok rowLow019_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box00111001 : Box 128 64 156 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,156,12⟩ radix rowTop016 rowLow020 rowTop016_ok rowLow020_ok (by decide +kernel)
end EHP.Certificates.SexticLinearStrips.SmallFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box01000011110 : Box 96 16 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,16,210,6⟩ radix rowTop011 rowLow030 rowTop011_ok rowLow030_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box01000011111 : Box 112 16 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,16,210,6⟩ radix rowTop013 rowLow030 rowTop013_ok rowLow030_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0100010000 : Box 128 32 192 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,192,6⟩ radix rowTop015 rowLow025 rowTop015_ok rowLow025_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0100010001 : Box 128 32 198 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,198,6⟩ radix rowTop015 rowLow027 rowTop015_ok rowLow027_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box010001001 : Box 160 32 192 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,192,12⟩ radix rowTop019 rowLow026 rowTop019_ok rowLow026_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box01000101000 : Box 128 16 204 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,16,204,6⟩ radix rowTop014 rowLow028 rowTop014_ok rowLow028_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box01000101001 : Box 144 16 204 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,204,6⟩ radix rowTop017 rowLow028 rowTop017_ok rowLow028_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box01000101010 : Box 128 16 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,16,210,6⟩ radix rowTop014 rowLow030 rowTop014_ok rowLow030_ok (by decide +kernel)
end EHP.Certificates.SexticLinearStrips.SmallFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0100101111 : Box 96 32 234 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,234,6⟩ radix rowTop012 rowLow035 rowTop012_ok rowLow035_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box01001100000 : Box 128 16 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,16,216,6⟩ radix rowTop014 rowLow031 rowTop014_ok rowLow031_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box01001100001 : Box 144 16 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,216,6⟩ radix rowTop017 rowLow031 rowTop017_ok rowLow031_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0100110001 : Box 128 32 222 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,222,6⟩ radix rowTop015 rowLow032 rowTop015_ok rowLow032_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box01001100100 : Box 160 16 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,16,216,6⟩ radix rowTop018 rowLow031 rowTop018_ok rowLow031_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box01001100101 : Box 176 16 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,16,216,6⟩ radix rowTop020 rowLow031 rowTop020_ok rowLow031_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box0100110011 : Box 160 32 222 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,222,6⟩ radix rowTop019 rowLow032 rowTop019_ok rowLow032_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box01001101000 : Box 192 16 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,16,216,6⟩ radix rowTop021 rowLow031 rowTop021_ok rowLow031_ok (by decide +kernel)
end EHP.Certificates.SexticLinearStrips.SmallFourth
end
