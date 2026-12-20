import Conjectures.Erdos.P114.M0296
namespace EHP.Certificates.SexticSmallThird.SmallFourth
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def seeds6 : Array ℕ := #[100000000000000, 0, 60000000000000, 60000000000000]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds6_2 : Array ℕ := #[100000000000000, 0, 60000000000000, 60000000000000, 70890679862354]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def contour6_2 : RadialSamplingRow := ⟨71/50, 495983/1000000, 1326259/1000000, 419319/1000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band6_2_0 : DescentRadiusBand := ⟨213/256, 0, 1, 80752409/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell6_2_0 : band6_2_0.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band6_2_1 : DescentRadiusBand := ⟨27/32, 213/512, 226360/344149, 10273983/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell6_2_1 : band6_2_1.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (213/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band6_2_2 : DescentRadiusBand := ⟨217/256, 441/1024, 879232/1368301, 16536631/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell6_2_2 : band6_2_2.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (27/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band6_2_3 : DescentRadiusBand := ⟨109/128, 223/512, 217544/341309, 41590177/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell6_2_3 : band6_2_3.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (217/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band6_2_4 : DescentRadiusBand := ⟨219/256, 451/1024, 860960/1362021, 4164733/5000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell6_2_4 : band6_2_4.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (109/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band6_2_5 : DescentRadiusBand := ⟨7/8, 57/128, 13306/21229, 20721143/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell6_2_5 : band6_2_5.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (219/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band6_2_6 : DescentRadiusBand := ⟨1, 121/256, 50048/83565, 40527467/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell6_2_6 : band6_2_6.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (7/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step6_2 : ConditionalDescentStep :=
  ⟨2, 1351/1000, 138832971/125000000, bounds6_2, [band6_2_0, band6_2_1, band6_2_2, band6_2_3, band6_2_4, band6_2_5, band6_2_6]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked6_2 : step6_2.radialCheck 6 seeds6 (73/100) contour6_2 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step6_2, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell6_2_0, cell6_2_1, cell6_2_2, cell6_2_3, cell6_2_4, cell6_2_5, cell6_2_6, by decide +kernel⟩
end EHP.Certificates.SexticSmallThird.SmallFourth
