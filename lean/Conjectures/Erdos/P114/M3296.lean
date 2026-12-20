import Conjectures.Erdos.P114.M3214
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y00 : ∀ j : Fin 49, integerCell 13 0 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y01 : ∀ j : Fin 49, integerCell 13 1 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y02 : ∀ j : Fin 49, integerCell 13 2 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y03 : ∀ j : Fin 49, integerCell 13 3 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y04 : ∀ j : Fin 49, integerCell 13 4 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y05 : ∀ j : Fin 49, integerCell 13 5 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y06 : ∀ j : Fin 49, integerCell 13 6 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y07 : ∀ j : Fin 49, integerCell 13 7 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y08 : ∀ j : Fin 49, integerCell 13 8 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y09 : ∀ j : Fin 49, integerCell 13 9 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y10 : ∀ j : Fin 49, integerCell 13 10 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y11 : ∀ j : Fin 49, integerCell 13 11 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y12 : ∀ j : Fin 49, integerCell 13 12 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y13 : ∀ j : Fin 49, integerCell 13 13 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y14 : ∀ j : Fin 49, integerCell 13 14 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y15 : ∀ j : Fin 49, integerCell 13 15 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y16 : ∀ j : Fin 49, integerCell 13 16 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y17 : ∀ j : Fin 49, integerCell 13 17 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y18 : ∀ j : Fin 49, integerCell 13 18 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y19 : ∀ j : Fin 49, integerCell 13 19 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y20 : ∀ j : Fin 49, integerCell 13 20 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y21 : ∀ j : Fin 49, integerCell 13 21 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y22 : ∀ j : Fin 49, integerCell 13 22 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y23 : ∀ j : Fin 49, integerCell 13 23 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
private theorem y24 : ∀ j : Fin 49, integerCell 13 24 j.val := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem cells13 : ∀ y : Fin 25, ∀ j : Fin 49, valid 13 y.val j.val := by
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
