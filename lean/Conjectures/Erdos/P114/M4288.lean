import Conjectures.Erdos.P114.M3949
import Conjectures.Erdos.P114.M3590
import Conjectures.Erdos.P114.M3591
import Conjectures.Erdos.P114.M3732
import Conjectures.Erdos.P114.M4304
import Conjectures.Erdos.P114.M4225
import Conjectures.Erdos.P114.M2833W
import Conjectures.Erdos.P114.M3283
import Conjectures.Erdos.P114.M3205
import Conjectures.Erdos.P114.M3136
import Conjectures.Erdos.P114.M3432
import Conjectures.Erdos.P114.M3724
import Conjectures.Erdos.P114.M3858
import Conjectures.Erdos.P114.M3939
import Conjectures.Erdos.P114.M3442
section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y00 : ∀ j : Fin 49, integerCell 21 0 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y01 : ∀ j : Fin 49, integerCell 21 1 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y02 : ∀ j : Fin 49, integerCell 21 2 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y03 : ∀ j : Fin 49, integerCell 21 3 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y04 : ∀ j : Fin 49, integerCell 21 4 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y05 : ∀ j : Fin 49, integerCell 21 5 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y06 : ∀ j : Fin 49, integerCell 21 6 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y07 : ∀ j : Fin 49, integerCell 21 7 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y08 : ∀ j : Fin 49, integerCell 21 8 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y09 : ∀ j : Fin 49, integerCell 21 9 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y10 : ∀ j : Fin 49, integerCell 21 10 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y11 : ∀ j : Fin 49, integerCell 21 11 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y12 : ∀ j : Fin 49, integerCell 21 12 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y13 : ∀ j : Fin 49, integerCell 21 13 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y14 : ∀ j : Fin 49, integerCell 21 14 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y15 : ∀ j : Fin 49, integerCell 21 15 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y16 : ∀ j : Fin 49, integerCell 21 16 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y17 : ∀ j : Fin 49, integerCell 21 17 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y18 : ∀ j : Fin 49, integerCell 21 18 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y19 : ∀ j : Fin 49, integerCell 21 19 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y20 : ∀ j : Fin 49, integerCell 21 20 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y21 : ∀ j : Fin 49, integerCell 21 21 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y22 : ∀ j : Fin 49, integerCell 21 22 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y23 : ∀ j : Fin 49, integerCell 21 23 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y24 : ∀ j : Fin 49, integerCell 21 24 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem cells21 : ∀ y : Fin 25, ∀ j : Fin 49, valid 21 y.val j.val := by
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
theorem heights : ∀ s, grid.valid 5 1 caps linear top s (table.height s) := by
  apply HeightTable.valid_of_cells
  change ∀ x : Fin 25, ∀ y : Fin 25, ∀ j : Fin 49, valid x.val y.val j.val
  rintro ⟨x,hx⟩ y j
  interval_cases x
  · exact cells00 y j
  · exact cells01 y j
  · exact cells02 y j
  · exact cells03 y j
  · exact cells04 y j
  · exact cells05 y j
  · exact cells06 y j
  · exact cells07 y j
  · exact cells08 y j
  · exact cells09 y j
  · exact cells10 y j
  · exact cells11 y j
  · exact cells12 y j
  · exact cells13 y j
  · exact cells14 y j
  · exact cells15 y j
  · exact cells16 y j
  · exact cells17 y j
  · exact cells18 y j
  · exact cells19 y j
  · exact cells20 y j
  · exact cells21 y j
  · exact cells22 y j
  · exact cells23 y j
  · exact cells24 y j
end EHP.Certificates.SexticLinearStrips.SmallFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
end EHP.Certificates.SexticLinearStrips.SmallFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1001001101001 : Box 176 8 219 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,8,219,3⟩ radix rowTop042 rowLow024 rowTop042_ok rowLow024_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box100100110101 : Box 184 8 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨184,8,216,6⟩ radix rowTop044 rowLow022 rowTop044_ok rowLow022_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1001001101100 : Box 176 8 222 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,8,222,3⟩ radix rowTop042 rowLow025 rowTop042_ok rowLow025_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1001001101101 : Box 176 8 225 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,8,225,3⟩ radix rowTop042 rowLow027 rowTop042_ok rowLow027_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1001001101110 : Box 184 8 222 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨184,8,222,3⟩ radix rowTop044 rowLow025 rowTop044_ok rowLow025_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1001001101111 : Box 184 8 225 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨184,8,225,3⟩ radix rowTop044 rowLow027 rowTop044_ok rowLow027_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box100100111000 : Box 160 8 228 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,8,228,6⟩ radix rowTop038 rowLow029 rowTop038_ok rowLow029_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box100100111001 : Box 168 8 228 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨168,8,228,6⟩ radix rowTop041 rowLow029 rowTop041_ok rowLow029_ok (by decide +kernel)
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1001011011 : Box 144 16 276 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,276,12⟩ radix rowTop036 rowLow045 rowTop036_ok rowLow045_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1001011100 : Box 160 16 264 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,16,264,12⟩ radix rowTop039 rowLow042 rowTop039_ok rowLow042_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1001011101 : Box 160 16 276 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,16,276,12⟩ radix rowTop039 rowLow045 rowTop039_ok rowLow045_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1001011110 : Box 176 16 264 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,16,264,12⟩ radix rowTop043 rowLow042 rowTop043_ok rowLow042_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1001011111 : Box 176 16 276 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,16,276,12⟩ radix rowTop043 rowLow045 rowTop043_ok rowLow045_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box10011000 : Box 128 32 288 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,288,24⟩ radix rowTop032 rowLow047 rowTop032_ok rowLow047_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box10011001 : Box 160 32 288 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,288,24⟩ radix rowTop040 rowLow047 rowTop040_ok rowLow047_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box10011010 : Box 128 32 312 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,312,24⟩ radix rowTop032 rowLow050 rowTop032_ok rowLow050_ok (by decide +kernel)
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box101000101001 : Box 136 8 420 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨136,8,420,6⟩ radix rowTop034 rowLow078 rowTop034_ok rowLow078_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box101000101010 : Box 128 8 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,8,426,6⟩ radix rowTop030 rowLow081 rowTop030_ok rowLow081_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box101000101011 : Box 136 8 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨136,8,426,6⟩ radix rowTop034 rowLow081 rowTop034_ok rowLow081_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box10100010110 : Box 144 16 420 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,420,6⟩ radix rowTop036 rowLow078 rowTop036_ok rowLow078_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box101000101110 : Box 144 8 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,8,426,6⟩ radix rowTop035 rowLow081 rowTop035_ok rowLow081_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box101000101111 : Box 152 8 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨152,8,426,6⟩ radix rowTop037 rowLow081 rowTop037_ok rowLow081_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1010001100 : Box 160 16 408 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,16,408,12⟩ radix rowTop039 rowLow072 rowTop039_ok rowLow072_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1010001101 : Box 176 16 408 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,16,408,12⟩ radix rowTop043 rowLow072 rowTop043_ok rowLow072_ok (by decide +kernel)
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box10101100 : Box 128 32 528 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,528,24⟩ radix rowTop032 rowLow091 rowTop032_ok rowLow091_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box10101101 : Box 160 32 528 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,528,24⟩ radix rowTop040 rowLow091 rowTop040_ok rowLow091_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box10101110 : Box 128 32 552 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,552,24⟩ radix rowTop032 rowLow093 rowTop032_ok rowLow093_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box10101111 : Box 160 32 552 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,552,24⟩ radix rowTop040 rowLow093 rowTop040_ok rowLow093_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box10110000 : Box 128 32 576 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,576,24⟩ radix rowTop032 rowLow095 rowTop032_ok rowLow095_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box10110001 : Box 160 32 576 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,576,24⟩ radix rowTop040 rowLow095 rowTop040_ok rowLow095_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box10110010 : Box 128 32 600 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,600,24⟩ radix rowTop032 rowLow096 rowTop032_ok rowLow096_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box10110011 : Box 160 32 600 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,600,24⟩ radix rowTop040 rowLow096 rowTop040_ok rowLow096_ok (by decide +kernel)
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box110011101 : Box 208 16 168 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨208,16,168,24⟩ radix rowTop051 rowLow013 rowTop051_ok rowLow013_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box110011110 : Box 224 32 168 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,168,12⟩ radix rowTop055 rowLow012 rowTop055_ok rowLow012_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box110011111 : Box 224 32 180 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,180,12⟩ radix rowTop055 rowLow014 rowTop055_ok rowLow014_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1101000000 : Box 192 16 192 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,16,192,12⟩ radix rowTop046 rowLow016 rowTop046_ok rowLow016_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1101000001 : Box 208 16 192 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨208,16,192,12⟩ radix rowTop051 rowLow016 rowTop051_ok rowLow016_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box11010000100 : Box 192 16 204 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,16,204,6⟩ radix rowTop046 rowLow018 rowTop046_ok rowLow018_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box11010000101 : Box 192 16 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,16,210,6⟩ radix rowTop046 rowLow020 rowTop046_ok rowLow020_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1101000011 : Box 208 16 204 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨208,16,204,12⟩ radix rowTop051 rowLow019 rowTop051_ok rowLow019_ok (by decide +kernel)
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box11010011000 : Box 224 16 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,16,216,6⟩ radix rowTop054 rowLow022 rowTop054_ok rowLow022_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box11010011001 : Box 224 16 222 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,16,222,6⟩ radix rowTop054 rowLow026 rowTop054_ok rowLow026_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1101001101 : Box 240 16 216 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨240,16,216,12⟩ radix rowTop058 rowLow023 rowTop058_ok rowLow023_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box110100111000 : Box 224 8 228 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,8,228,6⟩ radix rowTop053 rowLow029 rowTop053_ok rowLow029_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box110100111001 : Box 232 8 228 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨232,8,228,6⟩ radix rowTop056 rowLow029 rowTop056_ok rowLow029_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1101001110100 : Box 224 8 234 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,8,234,3⟩ radix rowTop053 rowLow032 rowTop053_ok rowLow032_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1101001110101 : Box 224 8 237 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,8,237,3⟩ radix rowTop053 rowLow034 rowTop053_ok rowLow034_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box110100111011 : Box 232 8 234 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨232,8,234,6⟩ radix rowTop056 rowLow033 rowTop056_ok rowLow033_ok (by decide +kernel)
end EHP.Certificates.SexticLinearStrips.MiddleFourth
end
