import Conjectures.Erdos.P114.M2835L32
import Conjectures.Erdos.P114.M3422
import Conjectures.Erdos.P114.M2875
section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box10101111 : Box 256 37 672 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨256,37,672,32⟩ 64 topData13 lowData51 topData13_ok lowData51_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1011000 : Box 0 73 704 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,704,32⟩ 64 topData1 lowData52 topData1_ok lowData52_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1011001 : Box 73 73 704 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,704,32⟩ 64 topData4 lowData52 topData4_ok lowData52_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1011010 : Box 0 73 736 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,736,32⟩ 64 topData1 lowData53 topData1_ok lowData53_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1011011 : Box 73 73 736 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,736,32⟩ 64 topData4 lowData53 topData4_ok lowData53_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1011100 : Box 146 73 704 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,704,32⟩ 64 topData7 lowData52 topData7_ok lowData52_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1011101 : Box 219 74 704 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,704,32⟩ 64 topData12 lowData52 topData12_ok lowData52_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1011110 : Box 146 73 736 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,736,32⟩ 64 topData7 lowData53 topData7_ok lowData53_ok (by decide +kernel)
end EHP.Certificates.SepticFineStrips.SmallTop
end
section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1110011 : Box 73 73 928 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,928,32⟩ 64 topData4 lowData59 topData4_ok lowData59_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1110100 : Box 0 73 960 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,960,32⟩ 64 topData1 lowData60 topData1_ok lowData60_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1110101 : Box 0 73 992 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,992,32⟩ 64 topData1 lowData61 topData1_ok lowData61_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1110110 : Box 73 73 960 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,960,32⟩ 64 topData4 lowData60 topData4_ok lowData60_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1110111 : Box 73 73 992 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,992,32⟩ 64 topData4 lowData61 topData4_ok lowData61_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1111000 : Box 146 73 896 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,896,32⟩ 64 topData7 lowData58 topData7_ok lowData58_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1111001 : Box 146 73 928 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,928,32⟩ 64 topData7 lowData59 topData7_ok lowData59_ok (by decide +kernel)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem box1111010 : Box 219 74 896 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,896,32⟩ 64 topData12 lowData58 topData12_ok lowData58_ok (by decide +kernel)
end EHP.Certificates.SepticFineStrips.SmallTop
end
section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y00 : ∀ j : Fin 49, valid 11 0 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y01 : ∀ j : Fin 49, valid 11 1 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y02 : ∀ j : Fin 49, valid 11 2 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y03 : ∀ j : Fin 49, valid 11 3 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y04 : ∀ j : Fin 49, valid 11 4 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y05 : ∀ j : Fin 49, valid 11 5 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y06 : ∀ j : Fin 49, valid 11 6 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y07 : ∀ j : Fin 49, valid 11 7 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y08 : ∀ j : Fin 49, valid 11 8 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y09 : ∀ j : Fin 49, valid 11 9 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y10 : ∀ j : Fin 49, valid 11 10 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y11 : ∀ j : Fin 49, valid 11 11 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y12 : ∀ j : Fin 49, valid 11 12 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y13 : ∀ j : Fin 49, valid 11 13 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y14 : ∀ j : Fin 49, valid 11 14 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y15 : ∀ j : Fin 49, valid 11 15 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y16 : ∀ j : Fin 49, valid 11 16 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y17 : ∀ j : Fin 49, valid 11 17 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y18 : ∀ j : Fin 49, valid 11 18 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y19 : ∀ j : Fin 49, valid 11 19 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y20 : ∀ j : Fin 49, valid 11 20 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y21 : ∀ j : Fin 49, valid 11 21 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y22 : ∀ j : Fin 49, valid 11 22 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y23 : ∀ j : Fin 49, valid 11 23 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y24 : ∀ j : Fin 49, valid 11 24 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y25 : ∀ j : Fin 49, valid 11 25 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y26 : ∀ j : Fin 49, valid 11 26 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y27 : ∀ j : Fin 49, valid 11 27 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y28 : ∀ j : Fin 49, valid 11 28 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y29 : ∀ j : Fin 49, valid 11 29 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y30 : ∀ j : Fin 49, valid 11 30 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y31 : ∀ j : Fin 49, valid 11 31 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y32 : ∀ j : Fin 49, valid 11 32 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem cells11 : ∀ y : Fin 33, ∀ j : Fin 49, valid 11 y.val j.val := by
  rintro ⟨y,hy⟩ j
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
  · exact y25 j
  · exact y26 j
  · exact y27 j
  · exact y28 j
  · exact y29 j
  · exact y30 j
  · exact y31 j
  · exact y32 j
end EHP.Certificates.SepticFineStrips.SmallTop
end
