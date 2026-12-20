import Conjectures.Erdos.P114.M0296
section
namespace EHP.Certificates.SmallRadialDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def seeds7 : Array ℕ := #[100000000000000, 0, 30000000000000]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds7_4 : Array ℕ := #[100000000000000, 0, 30000000000000, 137819886011714]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def contour7_4 : RadialSamplingRow := ⟨3/2, 444489/1000000, 155777/125000, 374497/1000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_0 : DescentRadiusBand := ⟨109/128, 0, 1, 22096477/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_0 : band7_4_0.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_1 : DescentRadiusBand := ⟨219/256, 227/512, 578/805, 22109477/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_1 : band7_4_1.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (109/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_2 : DescentRadiusBand := ⟨55/64, 459/1024, 391178/548615, 5530623/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_2 : band7_4_2.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (219/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_3 : DescentRadiusBand := ⟨221/256, 465/1024, 386648/546143, 8854209/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_3 : band7_4_3.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (55/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_4 : DescentRadiusBand := ⟨111/128, 471/1024, 54578/77657, 22067169/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_4 : band7_4_4.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (221/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_5 : DescentRadiusBand := ⟨1, 477/1024, 377372/540983, 21777083/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_5 : band7_4_5.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (111/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step7_4 : ConditionalDescentStep :=
  ⟨4, 1/4, 1026171387/1000000000, bounds7_4, [band7_4_0, band7_4_1, band7_4_2, band7_4_3, band7_4_4, band7_4_5]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked7_4 : step7_4.radialCheck 7 seeds7 (367/500) contour7_4 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step7_4, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell7_4_0, cell7_4_1, cell7_4_2, cell7_4_3, cell7_4_4, cell7_4_5, by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds7_3 : Array ℕ := #[100000000000000, 0, 30000000000000, 65977762061405, 26259926251102]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def contour7_3 : RadialSamplingRow := ⟨29/20, 59459/125000, 1292431/1000000, 381009/1000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_0 : DescentRadiusBand := ⟨13/16, 0, 1, 25469759/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_0 : band7_3_0.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_1 : DescentRadiusBand := ⟨53/64, 101/256, 4544/6665, 51261923/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_1 : band7_3_1.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (13/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_2 : DescentRadiusBand := ⟨213/256, 211/512, 228384/344645, 51343163/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_2 : band7_3_2.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (53/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_3 : DescentRadiusBand := ⟨107/128, 213/512, 226360/344149, 51424661/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_3 : band7_3_3.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (213/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_4 : DescentRadiusBand := ⟨215/256, 431/1024, 896864/1373981, 25753209/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_4 : band7_3_4.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (107/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_5 : DescentRadiusBand := ⟨27/32, 109/256, 55508/85701, 10317687/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_5 : band7_3_5.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (215/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_6 : DescentRadiusBand := ⟨217/256, 441/1024, 879232/1368301, 25835357/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_6 : band7_3_6.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (27/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_7 : DescentRadiusBand := ⟨109/128, 223/512, 217544/341309, 6469157/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_7 : band7_3_7.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (217/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_8 : DescentRadiusBand := ⟨219/256, 451/1024, 860960/1362021, 25918031/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_8 : band7_3_8.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (109/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_9 : DescentRadiusBand := ⟨55/64, 57/128, 13306/21229, 51919133/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_9 : band7_3_9.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (219/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_10 : DescentRadiusBand := ⟨221/256, 461/1024, 842048/1355141, 6500309/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_10 : band7_3_10.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (55/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_11 : DescentRadiusBand := ⟨111/128, 467/1024, 831888/1350725, 26043039/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_11 : band7_3_11.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (221/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_12 : DescentRadiusBand := ⟨223/256, 59/128, 12844/21045, 52169953/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_12 : band7_3_12.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (111/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_13 : DescentRadiusBand := ⟨225/256, 239/512, 67624/111839, 13084629/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_13 : band7_3_13.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (223/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_14 : DescentRadiusBand := ⟨227/256, 245/512, 197464/332949, 52508173/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_14 : band7_3_14.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (225/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_15 : DescentRadiusBand := ⟨229/256, 251/512, 6616/11385, 52678933/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_15 : band7_3_15.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (227/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_16 : DescentRadiusBand := ⟨29/32, 515/1024, 743696/1307621, 10587433/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_16 : band7_3_16.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (229/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_17 : DescentRadiusBand := ⟨117/128, 67/128, 11024/20069, 53110731/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_17 : band7_3_17.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (29/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_18 : DescentRadiusBand := ⟨59/64, 275/512, 169744/316869, 53285439/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_18 : band7_3_18.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (117/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_19 : DescentRadiusBand := ⟨237/256, 283/512, 162528/311669, 2134929/4000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_19 : band7_3_19.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (59/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_20 : DescentRadiusBand := ⟨119/128, 575/1024, 634576/1234301, 534613/1000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_20 : band7_3_20.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (237/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_21 : DescentRadiusBand := ⟨239/256, 583/1024, 68832/135877, 53549667/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_21 : band7_3_21.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (119/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_22 : DescentRadiusBand := ⟨15/16, 593/1024, 602640/1208093, 26819163/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_22 : band7_3_22.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (239/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_23 : DescentRadiusBand := ⟨241/256, 301/512, 29312/59713, 671591/1250000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_23 : band7_3_23.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (15/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_24 : DescentRadiusBand := ⟨243/256, 153/256, 35548/73645, 53643047/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_24 : band7_3_24.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (241/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_25 : DescentRadiusBand := ⟨251/256, 633/1024, 532048/1142893, 53323647/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_25 : band7_3_25.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (243/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_26 : DescentRadiusBand := ⟨1, 189/256, 20932/55141, 44077677/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_26 : band7_3_26.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (251/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step7_3 : ConditionalDescentStep :=
  ⟨3, 29/50, 523596541/500000000, bounds7_3, [band7_3_0, band7_3_1, band7_3_2, band7_3_3, band7_3_4, band7_3_5, band7_3_6, band7_3_7, band7_3_8, band7_3_9, band7_3_10, band7_3_11, band7_3_12, band7_3_13, band7_3_14, band7_3_15, band7_3_16, band7_3_17, band7_3_18, band7_3_19, band7_3_20, band7_3_21, band7_3_22, band7_3_23, band7_3_24, band7_3_25, band7_3_26]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked7_3 : step7_3.radialCheck 7 bounds7_4 (367/500) contour7_3 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step7_3, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell7_3_0, cell7_3_1, cell7_3_2, cell7_3_3, cell7_3_4, cell7_3_5, cell7_3_6, cell7_3_7, cell7_3_8, cell7_3_9, cell7_3_10, cell7_3_11, cell7_3_12, cell7_3_13, cell7_3_14, cell7_3_15, cell7_3_16, cell7_3_17, cell7_3_18, cell7_3_19, cell7_3_20, cell7_3_21, cell7_3_22, cell7_3_23, cell7_3_24, cell7_3_25, cell7_3_26, by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds7_2 : Array ℕ := #[100000000000000, 0, 30000000000000, 65977762061405, 26259926251102, 26541628743787]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def contour7_2 : RadialSamplingRow := ⟨139/100, 64703/125000, 1365999/1000000, 210397/500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_2_0 : DescentRadiusBand := ⟨95/128, 0, 1, 11273531/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_2_0 : band7_2_0.valid 7 5 bounds7_3 bounds7_2 (367/500) (409/250) (138832971/125000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_2_1 : DescentRadiusBand := ⟨97/128, 331/1024, 8686/12327, 1862257/2000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_2_1 : band7_2_1.valid 7 5 bounds7_3 bounds7_2 (367/500) (409/250) (138832971/125000000) (95/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_2_2 : DescentRadiusBand := ⟨195/256, 345/1024, 280774/408079, 2346847/2500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_2_2 : band7_2_2.valid 7 5 bounds7_3 bounds7_2 (367/500) (409/250) (138832971/125000000) (97/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_2_3 : DescentRadiusBand := ⟨49/64, 87/256, 69799/102076, 47032251/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_2_3 : band7_2_3.valid 7 5 bounds7_3 bounds7_2 (367/500) (409/250) (138832971/125000000) (195/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_2_4 : DescentRadiusBand := ⟨203/256, 11/32, 723/1064, 93583189/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_2_4 : band7_2_4.valid 7 5 bounds7_3 bounds7_2 (367/500) (409/250) (138832971/125000000) (49/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_2_5 : DescentRadiusBand := ⟨1, 377/1024, 265537/409551, 36129/40000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_2_5 : band7_2_5.valid 7 5 bounds7_3 bounds7_2 (367/500) (409/250) (138832971/125000000) (203/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step7_2 : ConditionalDescentStep :=
  ⟨2, 409/250, 138832971/125000000, bounds7_2, [band7_2_0, band7_2_1, band7_2_2, band7_2_3, band7_2_4, band7_2_5]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked7_2 : step7_2.radialCheck 7 bounds7_3 (367/500) contour7_2 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step7_2, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell7_2_0, cell7_2_1, cell7_2_2, cell7_2_3, cell7_2_4, cell7_2_5, by decide +kernel⟩
end EHP.Certificates.SmallRadialDescent
end
section
namespace EHP.Certificates.SmallRadialDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def seeds6 : Array ℕ := #[100000000000000, 0, 25000000000000, 25000000000000]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds6_2 : Array ℕ := #[100000000000000, 0, 25000000000000, 25000000000000, 42629500794080]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def contour6_2 : RadialSamplingRow := ⟨71/50, 495983/1000000, 1326259/1000000, 419319/1000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band6_2_0 : DescentRadiusBand := ⟨189/256, 0, 1, 70828811/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell6_2_0 : band6_2_0.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band6_2_1 : DescentRadiusBand := ⟨191/256, 331/1024, 1064464/1397781, 71561657/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell6_2_1 : band6_2_1.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (189/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band6_2_2 : DescentRadiusBand := ⟨3/4, 169/512, 263496/349517, 71933797/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell6_2_2 : band6_2_2.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (191/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band6_2_3 : DescentRadiusBand := ⟨97/128, 341/1024, 1048576/1398101, 35931887/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell6_2_3 : band6_2_3.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (3/4) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band6_2_4 : DescentRadiusBand := ⟨205/256, 349/1024, 1037408/1397925, 71103079/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell6_2_4 : band6_2_4.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (97/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band6_2_5 : DescentRadiusBand := ⟨1, 391/1024, 322416/463567, 12956271/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell6_2_5 : band6_2_5.valid 6 4 seeds6 bounds6_2 (73/100) (1351/1000) (138832971/125000000) (205/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step6_2 : ConditionalDescentStep :=
  ⟨2, 1351/1000, 138832971/125000000, bounds6_2, [band6_2_0, band6_2_1, band6_2_2, band6_2_3, band6_2_4, band6_2_5]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked6_2 : step6_2.radialCheck 6 seeds6 (73/100) contour6_2 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step6_2, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell6_2_0, cell6_2_1, cell6_2_2, cell6_2_3, cell6_2_4, cell6_2_5, by decide +kernel⟩
end EHP.Certificates.SmallRadialDescent
end
