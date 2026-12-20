import Conjectures.Erdos.P114.M0295
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds12_7 : Array ℕ := #[100000000000000, 0, 138017908734930, 137680347729026, 144020617705037, 56205822117371]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_7_0 : DescentRadiusBand := ⟨25/32, 0, 1, 49934171/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_7_1 : DescentRadiusBand := ⟨51/64, 1/4, 131/192, 50003357/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_7_2 : DescentRadiusBand := ⟨13/16, 1/4, 257/384, 25036367/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_7_3 : DescentRadiusBand := ⟨53/64, 1/2, 31/48, 1566947/3125000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_7_4 : DescentRadiusBand := ⟨55/64, 1/2, 119/192, 25141013/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_7_5 : DescentRadiusBand := ⟨57/64, 1/2, 109/192, 196963/390625⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_7_6 : DescentRadiusBand := ⟨15/16, 1/2, 33/64, 50634761/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_7_7 : DescentRadiusBand := ⟨31/32, 1/2, 7/16, 12694311/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_7_8 : DescentRadiusBand := ⟨63/64, 3/4, 47/128, 50848787/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_7_9 : DescentRadiusBand := ⟨1, 3/4, 79/256, 12730133/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step12_7 : ConditionalDescentStep :=
  ⟨7, 15250895800219/100000000000000, 1008442061/1000000000, bounds12_7, [band12_7_0, band12_7_1, band12_7_2, band12_7_3, band12_7_4, band12_7_5, band12_7_6, band12_7_7, band12_7_8, band12_7_9]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds12_6 : Array ℕ := #[100000000000000, 0, 85534123752704, 62043124282879, 65513072094173, 27128749280522, 6887026773505]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_0 : DescentRadiusBand := ⟨35/64, 0, 1, 50201371/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_1 : DescentRadiusBand := ⟨9/16, 1/5, 215/256, 25156877/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_2 : DescentRadiusBand := ⟨37/64, 1/5, 53/64, 50426641/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_3 : DescentRadiusBand := ⟨19/32, 1/5, 209/256, 12635009/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_4 : DescentRadiusBand := ⟨39/64, 1/5, 103/128, 25326971/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_5 : DescentRadiusBand := ⟨5/8, 1/4, 19/24, 50768363/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_6 : DescentRadiusBand := ⟨41/64, 1/4, 7/9, 25441651/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_7 : DescentRadiusBand := ⟨43/64, 1/4, 55/72, 12778687/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_8 : DescentRadiusBand := ⟨11/16, 1/4, 53/72, 25615631/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_9 : DescentRadiusBand := ⟨45/64, 1/4, 13/18, 12837077/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_10 : DescentRadiusBand := ⟨23/32, 1/4, 17/24, 51465891/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_11 : DescentRadiusBand := ⟨47/64, 1/4, 25/36, 25792007/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_12 : DescentRadiusBand := ⟨3/4, 1/4, 49/72, 1292567/2500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_13 : DescentRadiusBand := ⟨49/64, 2/5, 2/3, 51821893/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_14 : DescentRadiusBand := ⟨25/32, 2/5, 31/48, 51941657/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_15 : DescentRadiusBand := ⟨51/64, 2/5, 5/8, 6507747/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_16 : DescentRadiusBand := ⟨13/16, 2/5, 29/48, 26091427/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_17 : DescentRadiusBand := ⟨53/64, 2/5, 7/12, 26152147/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_18 : DescentRadiusBand := ⟨27/32, 2/5, 9/16, 52426301/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_19 : DescentRadiusBand := ⟨55/64, 2/5, 13/24, 52548879/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_20 : DescentRadiusBand := ⟨7/8, 2/5, 25/48, 52672031/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_21 : DescentRadiusBand := ⟨57/64, 2/5, 1/2, 52795761/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_22 : DescentRadiusBand := ⟨29/32, 1/2, 53/112, 26460037/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_23 : DescentRadiusBand := ⟨59/64, 1/2, 25/56, 26522487/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_24 : DescentRadiusBand := ⟨15/16, 1/2, 47/112, 10634093/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_25 : DescentRadiusBand := ⟨61/64, 3/5, 25/64, 6662069/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_26 : DescentRadiusBand := ⟨31/32, 3/5, 91/256, 53423237/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_27 : DescentRadiusBand := ⟨63/64, 3/5, 41/128, 26775263/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_6_28 : DescentRadiusBand := ⟨1, 3/4, 41/152, 6709803/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step12_6 : ConditionalDescentStep :=
  ⟨6, 24489300576637/100000000000000, 505757547/500000000, bounds12_6, [band12_6_0, band12_6_1, band12_6_2, band12_6_3, band12_6_4, band12_6_5, band12_6_6, band12_6_7, band12_6_8, band12_6_9, band12_6_10, band12_6_11, band12_6_12, band12_6_13, band12_6_14, band12_6_15, band12_6_16, band12_6_17, band12_6_18, band12_6_19, band12_6_20, band12_6_21, band12_6_22, band12_6_23, band12_6_24, band12_6_25, band12_6_26, band12_6_27, band12_6_28]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds12_5 : Array ℕ := #[100000000000000, 0, 69381081175770, 44565251946389, 31788720665132, 15912455411846, 4346101979232, 751501221508]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_5_0 : DescentRadiusBand := ⟨35/64, 0, 1, 5264781/10000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_5_1 : DescentRadiusBand := ⟨9/16, 1/6, 523/640, 52853863/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_5_2 : DescentRadiusBand := ⟨37/64, 1/6, 129/160, 1658173/3125000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_5_3 : DescentRadiusBand := ⟨19/32, 1/4, 127/160, 53270847/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_5_4 : DescentRadiusBand := ⟨39/64, 1/4, 187/240, 6685227/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_5_5 : DescentRadiusBand := ⟨5/8, 1/4, 367/480, 26847231/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_5_6 : DescentRadiusBand := ⟨21/32, 1/4, 3/4, 54124869/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_5_7 : DescentRadiusBand := ⟨11/16, 1/4, 173/240, 6820279/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_5_8 : DescentRadiusBand := ⟨47/64, 1/4, 83/120, 55231691/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_5_9 : DescentRadiusBand := ⟨3/4, 1/3, 247/384, 5545851/10000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_5_10 : DescentRadiusBand := ⟨49/64, 1/3, 5/8, 69609/125000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_5_11 : DescentRadiusBand := ⟨51/64, 1/3, 233/384, 14037571/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_5_12 : DescentRadiusBand := ⟨27/32, 1/3, 73/128, 28429767/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_5_13 : DescentRadiusBand := ⟨57/64, 1/3, 33/64, 5758693/10000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_5_14 : DescentRadiusBand := ⟨59/64, 1/2, 113/256, 58082289/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_5_15 : DescentRadiusBand := ⟨15/16, 1/2, 99/256, 58333179/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_5_16 : DescentRadiusBand := ⟨61/64, 1/2, 23/64, 11717249/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_5_17 : DescentRadiusBand := ⟨31/32, 2/3, 53/160, 14710379/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_5_18 : DescentRadiusBand := ⟨63/64, 2/3, 23/80, 29549511/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_5_19 : DescentRadiusBand := ⟨1, 3/4, 85/352, 59358791/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step12_5 : ConditionalDescentStep :=
  ⟨5, 2547306245041/6250000000000, 50832027/50000000, bounds12_5, [band12_5_0, band12_5_1, band12_5_2, band12_5_3, band12_5_4, band12_5_5, band12_5_6, band12_5_7, band12_5_8, band12_5_9, band12_5_10, band12_5_11, band12_5_12, band12_5_13, band12_5_14, band12_5_15, band12_5_16, band12_5_17, band12_5_18, band12_5_19]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds12_4 : Array ℕ := #[100000000000000, 0, 69381081175770, 44565251946389, 23608461012048, 10886187405563, 4346101979232, 751501221508, 150557233746]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_0 : DescentRadiusBand := ⟨35/64, 0, 1, 58258807/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_1 : DescentRadiusBand := ⟨9/16, 1/7, 77/96, 58710639/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_2 : DescentRadiusBand := ⟨37/64, 1/4, 26/33, 29584767/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_3 : DescentRadiusBand := ⟨19/32, 1/4, 17/22, 2981783/5000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_4 : DescentRadiusBand := ⟨39/64, 1/4, 25/33, 15027297/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_5 : DescentRadiusBand := ⟨5/8, 1/4, 49/66, 7573787/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_6 : DescentRadiusBand := ⟨41/64, 1/4, 8/11, 61079167/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_7 : DescentRadiusBand := ⟨21/32, 1/4, 47/66, 7696999/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_8 : DescentRadiusBand := ⟨43/64, 1/4, 23/33, 12416193/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_9 : DescentRadiusBand := ⟨11/16, 1/4, 15/22, 6259429/10000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_10 : DescentRadiusBand := ⟨45/64, 2/7, 2/3, 31558087/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_11 : DescentRadiusBand := ⟨23/32, 2/7, 13/20, 31823417/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_12 : DescentRadiusBand := ⟨47/64, 2/7, 19/30, 16046623/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_13 : DescentRadiusBand := ⟨3/4, 2/7, 37/60, 64735381/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_14 : DescentRadiusBand := ⟨49/64, 2/7, 3/5, 65293737/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_15 : DescentRadiusBand := ⟨25/32, 2/7, 7/12, 6586181/10000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_16 : DescentRadiusBand := ⟨51/64, 2/7, 17/30, 33219927/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_17 : DescentRadiusBand := ⟨13/16, 2/7, 11/20, 13405627/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_18 : DescentRadiusBand := ⟨53/64, 3/7, 17/32, 33813463/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_19 : DescentRadiusBand := ⟨27/32, 3/7, 65/128, 2132391/3125000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_20 : DescentRadiusBand := ⟨55/64, 3/7, 31/64, 17214297/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_21 : DescentRadiusBand := ⟨7/8, 3/7, 59/128, 69489259/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_22 : DescentRadiusBand := ⟨57/64, 3/7, 7/16, 70133041/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_23 : DescentRadiusBand := ⟨29/32, 3/7, 53/128, 70788863/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_24 : DescentRadiusBand := ⟨59/64, 1/2, 7/18, 71457067/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_25 : DescentRadiusBand := ⟨15/16, 1/2, 13/36, 14427601/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_26 : DescentRadiusBand := ⟨61/64, 4/7, 1/3, 72832047/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_27 : DescentRadiusBand := ⟨31/32, 4/7, 3/10, 73539573/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_28 : DescentRadiusBand := ⟨63/64, 4/7, 4/15, 3713049/5000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_4_29 : DescentRadiusBand := ⟨1, 5/7, 7/32, 73519191/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step12_4 : ConditionalDescentStep :=
  ⟨4, 36353574926109/50000000000000, 1026171387/1000000000, bounds12_4, [band12_4_0, band12_4_1, band12_4_2, band12_4_3, band12_4_4, band12_4_5, band12_4_6, band12_4_7, band12_4_8, band12_4_9, band12_4_10, band12_4_11, band12_4_12, band12_4_13, band12_4_14, band12_4_15, band12_4_16, band12_4_17, band12_4_18, band12_4_19, band12_4_20, band12_4_21, band12_4_22, band12_4_23, band12_4_24, band12_4_25, band12_4_26, band12_4_27, band12_4_28, band12_4_29]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds12_3 : Array ℕ := #[100000000000000, 0, 69381081175770, 44565251946389, 23608461012048, 10886187405563, 4346101979232, 751501221508, 150557233746, 243696076230]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_3_0 : DescentRadiusBand := ⟨49/64, 0, 1, 54837931/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_3_1 : DescentRadiusBand := ⟨1, 3/8, 145/256, 10963767/10000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step12_3 : ConditionalDescentStep :=
  ⟨3, 147336590181147/100000000000000, 523596541/500000000, bounds12_3, [band12_3_0, band12_3_1]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds12_2 : Array ℕ := #[100000000000000, 0, 69381081175770, 44565251946389, 23608461012048, 10886187405563, 4346101979232, 751501221508, 150557233746, 243696076230, 9318119478820]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_2_0 : DescentRadiusBand := ⟨27/64, 0, 1, 44704439/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band12_2_1 : DescentRadiusBand := ⟨1, 1/9, 441/512, 112314631/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step12_2 : ConditionalDescentStep :=
  ⟨2, 77905672144937/20000000000000, 138832971/125000000, bounds12_2, [band12_2_0, band12_2_1]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def row12 : CollinearMomentRow :=
  ⟨91/200, 209046322933863/281474976710656, 716983/500000, 149035651215919/100000000000000, 100000000000000,
    #[0, 0, 9318119478820, 243696076230, 150557233746, 751501221508, 4346101979232, 10886187405563, 23608461012048, 44565251946389, 69381081175770, 0],
    #[0, 0, 182515967580725, 3545062268870, 1626595996165, 6029905473694, 25899028099943, 48179479249939, 77599105191285, 108789791202269, 125786948419863, 0],
    #[0, 0, 115635135292950, 100271816879376, 129813318603223, 128375922523864, 139807783990796, 142929344205957, 153454868058368, 160905452718752, 185376142800106, 220721330804264, 199551692957595, 234274344011651, 238292517061024, 259710695457900, 273237528423949, 292421469676680, 310187848142844, 330662605349384, 351705308236552, 375319188178017, 399739101171825, 424985100407985, 453453847915355],
    #[0, 0, 209644914033105, 244777030205106, 426685897076500, 568158976600890, 833134091991125, 1146838368738186, 1657901568494657, 2340701820534250, 3631001528414488, 5821221911321340, 7086348798794692]⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds11_6 : Array ℕ := #[100000000000000, 0, 117996673257194, 107301691315121, 101398976892462, 35454755775020]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_6_0 : DescentRadiusBand := ⟨25/32, 0, 1, 50549011/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_6_1 : DescentRadiusBand := ⟨51/64, 1/4, 131/192, 12658297/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_6_2 : DescentRadiusBand := ⟨13/16, 1/4, 257/384, 25358823/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_6_3 : DescentRadiusBand := ⟨53/64, 1/2, 31/48, 50802387/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_6_4 : DescentRadiusBand := ⟨55/64, 1/2, 119/192, 637159/1250000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_6_5 : DescentRadiusBand := ⟨57/64, 1/2, 109/192, 255721/500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_6_6 : DescentRadiusBand := ⟨15/16, 1/2, 33/64, 25701797/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_6_7 : DescentRadiusBand := ⟨31/32, 1/2, 7/16, 51577989/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_6_8 : DescentRadiusBand := ⟨63/64, 3/4, 47/128, 1614551/3125000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_6_9 : DescentRadiusBand := ⟨1, 3/4, 79/256, 12938393/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step11_6 : ConditionalDescentStep :=
  ⟨6, 9072048919701/50000000000000, 505757547/500000000, bounds11_6, [band11_6_0, band11_6_1, band11_6_2, band11_6_3, band11_6_4, band11_6_5, band11_6_6, band11_6_7, band11_6_8, band11_6_9]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds11_5 : Array ℕ := #[100000000000000, 0, 75546752874948, 50599147222494, 47006282967735, 18558858153583, 4260301566085]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_0 : DescentRadiusBand := ⟨35/64, 0, 1, 51099663/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_1 : DescentRadiusBand := ⟨9/16, 1/5, 215/256, 51246773/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_2 : DescentRadiusBand := ⟨37/64, 1/5, 53/64, 12848683/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_3 : DescentRadiusBand := ⟨19/32, 1/5, 209/256, 51543549/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_4 : DescentRadiusBand := ⟨39/64, 1/5, 103/128, 5169323/10000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_5 : DescentRadiusBand := ⟨5/8, 1/4, 19/24, 51843783/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_6 : DescentRadiusBand := ⟨41/64, 1/4, 7/9, 10399043/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_7 : DescentRadiusBand := ⟨21/32, 1/4, 55/72, 26073767/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_8 : DescentRadiusBand := ⟨11/16, 1/4, 3/4, 52454867/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_9 : DescentRadiusBand := ⟨45/64, 1/4, 13/18, 10521979/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_10 : DescentRadiusBand := ⟨23/32, 1/4, 17/24, 52765843/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_11 : DescentRadiusBand := ⟨47/64, 1/4, 25/36, 52922717/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_12 : DescentRadiusBand := ⟨3/4, 1/4, 49/72, 3317533/6250000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_13 : DescentRadiusBand := ⟨49/64, 2/5, 2/3, 26619641/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_14 : DescentRadiusBand := ⟨25/32, 2/5, 31/48, 53398989/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_15 : DescentRadiusBand := ⟨51/64, 2/5, 5/8, 53559657/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_16 : DescentRadiusBand := ⟨13/16, 2/5, 29/48, 10744259/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_17 : DescentRadiusBand := ⟨53/64, 2/5, 7/12, 53883911/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_18 : DescentRadiusBand := ⟨27/32, 2/5, 9/16, 10809503/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_19 : DescentRadiusBand := ⟨55/64, 2/5, 13/24, 10842423/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_20 : DescentRadiusBand := ⟨7/8, 2/5, 25/48, 54377721/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_21 : DescentRadiusBand := ⟨57/64, 2/5, 1/2, 27272171/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_22 : DescentRadiusBand := ⟨29/32, 1/2, 53/112, 54711987/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_23 : DescentRadiusBand := ⟨59/64, 1/2, 25/56, 10976133/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_24 : DescentRadiusBand := ⟨15/16, 1/2, 47/112, 55050387/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_25 : DescentRadiusBand := ⟨61/64, 3/5, 25/64, 27610581/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_26 : DescentRadiusBand := ⟨31/32, 3/5, 91/256, 55393/100000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_27 : DescentRadiusBand := ⟨63/64, 3/5, 41/128, 55565911/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_5_28 : DescentRadiusBand := ⟨1, 3/4, 41/152, 217734/390625⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step11_5 : ConditionalDescentStep :=
  ⟨5, 1936982267241/6250000000000, 50832027/50000000, bounds11_5, [band11_5_0, band11_5_1, band11_5_2, band11_5_3, band11_5_4, band11_5_5, band11_5_6, band11_5_7, band11_5_8, band11_5_9, band11_5_10, band11_5_11, band11_5_12, band11_5_13, band11_5_14, band11_5_15, band11_5_16, band11_5_17, band11_5_18, band11_5_19, band11_5_20, band11_5_21, band11_5_22, band11_5_23, band11_5_24, band11_5_25, band11_5_26, band11_5_27, band11_5_28]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds11_4 : Array ℕ := #[100000000000000, 0, 71097288527127, 45577181090977, 25687625515651, 12981553905718, 3676429279886, 596264328976]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_4_0 : DescentRadiusBand := ⟨35/64, 0, 1, 550719/1000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_4_1 : DescentRadiusBand := ⟨9/16, 1/6, 523/640, 55383847/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_4_2 : DescentRadiusBand := ⟨37/64, 1/6, 129/160, 13924837/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_4_3 : DescentRadiusBand := ⟨19/32, 1/4, 127/160, 1750577/3125000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_4_4 : DescentRadiusBand := ⟨39/64, 1/4, 187/240, 28170629/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_4_5 : DescentRadiusBand := ⟨5/8, 1/4, 367/480, 28333897/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_4_6 : DescentRadiusBand := ⟨41/64, 1/4, 3/4, 7124767/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_4_7 : DescentRadiusBand := ⟨21/32, 1/4, 353/480, 57332353/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_4_8 : DescentRadiusBand := ⟨43/64, 1/4, 173/240, 3604407/6250000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_4_9 : DescentRadiusBand := ⟨11/16, 1/4, 113/160, 14503171/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_4_10 : DescentRadiusBand := ⟨45/64, 1/4, 83/120, 2917947/5000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_4_11 : DescentRadiusBand := ⟨23/32, 1/4, 65/96, 11741871/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_4_12 : DescentRadiusBand := ⟨47/64, 1/3, 127/192, 59064003/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_4_13 : DescentRadiusBand := ⟨3/4, 1/3, 247/384, 29711481/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_4_14 : DescentRadiusBand := ⟨49/64, 1/3, 5/8, 59786311/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_4_15 : DescentRadiusBand := ⟨25/32, 1/3, 233/384, 6015413/10000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_4_16 : DescentRadiusBand := ⟨51/64, 1/3, 113/192, 7565813/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_4_17 : DescentRadiusBand := ⟨53/64, 1/3, 73/128, 12257051/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_4_18 : DescentRadiusBand := ⟨55/64, 1/3, 205/384, 6206327/10000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_4_19 : DescentRadiusBand := ⟨57/64, 1/2, 127/256, 62861293/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_4_20 : DescentRadiusBand := ⟨59/64, 1/2, 113/256, 31840053/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_4_21 : DescentRadiusBand := ⟨15/16, 1/2, 99/256, 16024391/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_4_22 : DescentRadiusBand := ⟨31/32, 1/2, 23/64, 32474559/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_4_23 : DescentRadiusBand := ⟨63/64, 2/3, 23/80, 65383437/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_4_24 : DescentRadiusBand := ⟨1, 3/4, 85/352, 16455901/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step11_4 : ConditionalDescentStep :=
  ⟨4, 56422827149507/100000000000000, 1026171387/1000000000, bounds11_4, [band11_4_0, band11_4_1, band11_4_2, band11_4_3, band11_4_4, band11_4_5, band11_4_6, band11_4_7, band11_4_8, band11_4_9, band11_4_10, band11_4_11, band11_4_12, band11_4_13, band11_4_14, band11_4_15, band11_4_16, band11_4_17, band11_4_18, band11_4_19, band11_4_20, band11_4_21, band11_4_22, band11_4_23, band11_4_24]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds11_3 : Array ℕ := #[100000000000000, 0, 71097288527127, 45577181090977, 25687625515651, 12981553905718, 3676429279886, 596264328976, 530598411303]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_3_0 : DescentRadiusBand := ⟨55/64, 0, 1, 47190737/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_3_1 : DescentRadiusBand := ⟨1, 3/7, 59/128, 47528941/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step11_3 : ConditionalDescentStep :=
  ⟨3, 58115474048289/50000000000000, 523596541/500000000, bounds11_3, [band11_3_0, band11_3_1]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds11_2 : Array ℕ := #[100000000000000, 0, 71097288527127, 45577181090977, 25687625515651, 12981553905718, 3676429279886, 596264328976, 530598411303, 7618793269533]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_2_0 : DescentRadiusBand := ⟨1/2, 0, 1, 183186849/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band11_2_1 : DescentRadiusBand := ⟨1, 1/8, 23/28, 187552089/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step11_2 : ConditionalDescentStep :=
  ⟨2, 38937855923059/12500000000000, 138832971/125000000, bounds11_2, [band11_2_0, band11_2_1]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def row11 : CollinearMomentRow :=
  ⟨14/25, 417974052276171/562949953421312, 90089/62500, 74305199978647/50000000000000, 100000000000000,
    #[0, 0, 7618793269533, 530598411303, 596264328976, 3676429279886, 12981553905718, 25687625515651, 45577181090977, 71097288527127, 0],
    #[0, 0, 111114409291133, 5745524379878, 4793824046080, 21945678427930, 57534588352786, 84529018171009, 111354778499776, 128971564992082, 0],
    #[0, 0, 116341017589845, 99441122380314, 133062844999951, 131813249324702, 139409631793746, 146793840083247, 156681952080469, 176951081929311, 225439508464203, 192982809277306, 235908231837410, 236857415264464, 262316971760769, 275637881324637, 296838692084622, 316326243269323, 338804641882980, 362913896818150, 389366632931951, 414750255179070, 445802259886159],
    #[0, 0, 211044379077953, 242955880363148, 437863423228198, 584199787977566, 832176744386190, 1180187722475228, 1696612647886601, 2580699363589283, 4428276059118289, 5105564277100776]⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds10_5 : Array ℕ := #[100000000000000, 0, 96160980652123, 78690047639844, 65496406332429, 20460436288638]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_5_0 : DescentRadiusBand := ⟨97/128, 0, 1, 5049787/10000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_5_1 : DescentRadiusBand := ⟨49/64, 1/4, 539/768, 12639409/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_5_2 : DescentRadiusBand := ⟨99/128, 1/4, 89/128, 50617543/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_5_3 : DescentRadiusBand := ⟨25/32, 1/4, 529/768, 50677593/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_5_4 : DescentRadiusBand := ⟨101/128, 1/4, 131/192, 10147557/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_5_5 : DescentRadiusBand := ⟨51/64, 1/4, 173/256, 50798121/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_5_6 : DescentRadiusBand := ⟨103/128, 1/4, 257/384, 254293/500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_5_7 : DescentRadiusBand := ⟨13/16, 1/2, 253/384, 6364903/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_5_8 : DescentRadiusBand := ⟨105/128, 1/2, 31/48, 6372499/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_5_9 : DescentRadiusBand := ⟨107/128, 1/2, 81/128, 12775491/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_5_10 : DescentRadiusBand := ⟨27/32, 1/2, 233/384, 5116317/10000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_5_11 : DescentRadiusBand := ⟨109/128, 1/2, 19/32, 25612261/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_5_12 : DescentRadiusBand := ⟨111/128, 1/2, 223/384, 51347669/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_5_13 : DescentRadiusBand := ⟨115/128, 1/2, 71/128, 51595747/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_5_14 : DescentRadiusBand := ⟨15/16, 1/2, 193/384, 51909237/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_5_15 : DescentRadiusBand := ⟨31/32, 1/2, 7/16, 10432557/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_5_16 : DescentRadiusBand := ⟨127/128, 3/4, 47/128, 52354577/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_5_17 : DescentRadiusBand := ⟨1, 3/4, 143/512, 26209411/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step10_5 : ConditionalDescentStep :=
  ⟨5, 63/250, 50832027/50000000, bounds10_5, [band10_5_0, band10_5_1, band10_5_2, band10_5_3, band10_5_4, band10_5_5, band10_5_6, band10_5_7, band10_5_8, band10_5_9, band10_5_10, band10_5_11, band10_5_12, band10_5_13, band10_5_14, band10_5_15, band10_5_16, band10_5_17]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds10_4 : Array ℕ := #[100000000000000, 0, 69268240213437, 43922815527112, 31703012051199, 12960320865872, 2713192484494]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_0 : DescentRadiusBand := ⟨69/128, 0, 1, 12944811/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_1 : DescentRadiusBand := ⟨35/64, 1/5, 433/512, 1621713/3125000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_2 : DescentRadiusBand := ⟨71/128, 1/5, 215/256, 26005453/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_3 : DescentRadiusBand := ⟨9/16, 1/5, 427/512, 13031879/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_4 : DescentRadiusBand := ⟨73/128, 1/5, 53/64, 1044893/2000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_5 : DescentRadiusBand := ⟨37/64, 1/5, 421/512, 6545289/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_6 : DescentRadiusBand := ⟨75/128, 1/5, 209/256, 10496101/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_7 : DescentRadiusBand := ⟨19/32, 1/5, 415/512, 52599233/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_8 : DescentRadiusBand := ⟨77/128, 1/5, 103/128, 52718499/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_9 : DescentRadiusBand := ⟨39/64, 1/4, 115/144, 13209577/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_10 : DescentRadiusBand := ⟨79/128, 1/4, 19/24, 26479331/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_11 : DescentRadiusBand := ⟨5/8, 1/4, 113/144, 10615913/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_12 : DescentRadiusBand := ⟨81/128, 1/4, 7/9, 26600511/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_13 : DescentRadiusBand := ⟨41/64, 1/4, 37/48, 13330759/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_14 : DescentRadiusBand := ⟨83/128, 1/4, 55/72, 53445611/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_15 : DescentRadiusBand := ⟨21/32, 1/4, 109/144, 53568751/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_16 : DescentRadiusBand := ⟨85/128, 1/4, 3/4, 2684623/5000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_17 : DescentRadiusBand := ⟨43/64, 1/4, 107/144, 53816741/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_18 : DescentRadiusBand := ⟨87/128, 1/4, 53/72, 53941599/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_19 : DescentRadiusBand := ⟨11/16, 1/4, 35/48, 27033519/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_20 : DescentRadiusBand := ⟨89/128, 1/4, 13/18, 54193061/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_21 : DescentRadiusBand := ⟨45/64, 1/4, 103/144, 54319673/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_22 : DescentRadiusBand := ⟨91/128, 1/4, 17/24, 54446879/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_23 : DescentRadiusBand := ⟨23/32, 1/4, 101/144, 54574681/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_24 : DescentRadiusBand := ⟨93/128, 1/4, 25/36, 10940617/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_25 : DescentRadiusBand := ⟨47/64, 1/4, 11/16, 27416047/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_26 : DescentRadiusBand := ⟨95/128, 1/4, 49/72, 27480857/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_27 : DescentRadiusBand := ⟨3/4, 1/4, 97/144, 55091947/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_28 : DescentRadiusBand := ⟨97/128, 2/5, 2/3, 138057/250000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_29 : DescentRadiusBand := ⟨99/128, 2/5, 21/32, 27743189/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_30 : DescentRadiusBand := ⟨51/64, 2/5, 61/96, 27943249/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_31 : DescentRadiusBand := ⟨53/64, 2/5, 29/48, 28214527/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_32 : DescentRadiusBand := ⟨55/64, 2/5, 9/16, 56982247/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_33 : DescentRadiusBand := ⟨111/128, 2/5, 25/48, 11424449/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_34 : DescentRadiusBand := ⟨7/8, 2/5, 49/96, 14315733/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_35 : DescentRadiusBand := ⟨113/128, 2/5, 1/2, 57404313/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_36 : DescentRadiusBand := ⟨115/128, 1/2, 109/224, 28844591/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_37 : DescentRadiusBand := ⟨117/128, 1/2, 103/224, 57976891/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_38 : DescentRadiusBand := ⟨119/128, 1/2, 97/224, 11653497/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_39 : DescentRadiusBand := ⟨15/16, 1/2, 13/32, 58413877/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_40 : DescentRadiusBand := ⟨121/128, 3/5, 25/64, 29280503/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_41 : DescentRadiusBand := ⟨61/64, 3/5, 191/512, 58708879/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_42 : DescentRadiusBand := ⟨123/128, 3/5, 91/256, 23543/40000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_43 : DescentRadiusBand := ⟨31/32, 3/5, 173/512, 94411/160000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_44 : DescentRadiusBand := ⟨125/128, 3/5, 41/128, 59157011/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_45 : DescentRadiusBand := ⟨63/64, 3/4, 91/304, 59307913/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_46 : DescentRadiusBand := ⟨127/128, 3/4, 41/152, 29729793/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_4_47 : DescentRadiusBand := ⟨1, 4/5, 19/80, 59612037/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step10_4 : ConditionalDescentStep :=
  ⟨4, 463/1000, 1026171387/1000000000, bounds10_4, [band10_4_0, band10_4_1, band10_4_2, band10_4_3, band10_4_4, band10_4_5, band10_4_6, band10_4_7, band10_4_8, band10_4_9, band10_4_10, band10_4_11, band10_4_12, band10_4_13, band10_4_14, band10_4_15, band10_4_16, band10_4_17, band10_4_18, band10_4_19, band10_4_20, band10_4_21, band10_4_22, band10_4_23, band10_4_24, band10_4_25, band10_4_26, band10_4_27, band10_4_28, band10_4_29, band10_4_30, band10_4_31, band10_4_32, band10_4_33, band10_4_34, band10_4_35, band10_4_36, band10_4_37, band10_4_38, band10_4_39, band10_4_40, band10_4_41, band10_4_42, band10_4_43, band10_4_44, band10_4_45, band10_4_46, band10_4_47]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds10_3 : Array ℕ := #[100000000000000, 0, 69268240213437, 43922815527112, 31703012051199, 12960320865872, 2713192484494, 1156762778291]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_3_0 : DescentRadiusBand := ⟨117/128, 0, 1, 40214479/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_3_1 : DescentRadiusBand := ⟨59/64, 1/2, 205/512, 81002697/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_3_2 : DescentRadiusBand := ⟨119/128, 1/2, 99/256, 2039617/2500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_3_3 : DescentRadiusBand := ⟨121/128, 1/2, 191/512, 82774101/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_3_4 : DescentRadiusBand := ⟨1, 1/2, 177/512, 41040039/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step10_3 : ConditionalDescentStep :=
  ⟨3, 237/250, 523596541/500000000, bounds10_3, [band10_3_0, band10_3_1, band10_3_2, band10_3_3, band10_3_4]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds10_2 : Array ℕ := #[100000000000000, 0, 69268240213437, 43922815527112, 31703012051199, 12960320865872, 2713192484494, 1156762778291, 6680230191118]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_2_0 : DescentRadiusBand := ⟨19/32, 0, 1, 149458759/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band10_2_1 : DescentRadiusBand := ⟨1, 1/4, 25/33, 7673531/5000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step10_2 : ConditionalDescentStep :=
  ⟨2, 617/250, 138832971/125000000, bounds10_2, [band10_2_0, band10_2_1]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def row10 : CollinearMomentRow :=
  ⟨6377/10000, 103654795246787/140737488355328, 288457/200000, 29478390327779/20000000000000, 100000000000000,
    #[0, 0, 6680230191118, 1156762778291, 2713192484494, 12960320865872, 31703012051199, 43922815527112, 69268240213437, 0],
    #[0, 0, 77153318895380, 9839818606919, 16998202319348, 59802280308815, 107741276884161, 109938894530379, 127695311122011, 0],
    #[0, 0, 110829184341500, 92237912606936, 137502769431889, 117589573994590, 132149416408055, 134594773013977, 153407964724898, 205272473839445, 162443175005933, 205136789734744, 200594531430692, 224866988328174, 229827800555716, 248816724983009, 261053598052078, 279631562216251, 297601478646413, 313679074747652, 335707149401441],
    #[0, 0, 204312497795218, 230871678513796, 467297048298591, 542588778333106, 827918597491877, 1144909031265301, 1771785295549875, 3218950507126335, 3458640721258644]⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds8_3 : Array ℕ := #[100000000000000, 0, 79866938979427, 52769171073435, 33814176557651, 7185636727177]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_0 : DescentRadiusBand := ⟨793/1024, 0, 1, 57070789/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_1 : DescentRadiusBand := ⟨813/1024, 45/128, 136967/204512, 57651071/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_2 : DescentRadiusBand := ⟨831/1024, 189/512, 530147/819128, 58183507/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_3 : DescentRadiusBand := ⟨847/1024, 99/256, 256303/409456, 14666277/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_4 : DescentRadiusBand := ⟨1723/2048, 413/1024, 991169/1635036, 29554249/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_5 : DescentRadiusBand := ⟨1749/2048, 429/1024, 383137/652120, 14877939/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_6 : DescentRadiusBand := ⟨1773/2048, 445/1024, 1851067/3247032, 5988891/10000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_7 : DescentRadiusBand := ⟨897/1024, 115/256, 446893/807648, 30111431/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_8 : DescentRadiusBand := ⟨1813/2048, 237/512, 86419/160600, 15132059/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_9 : DescentRadiusBand := ⟨1827/2048, 61/128, 208891/398784, 15188809/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_10 : DescentRadiusBand := ⟨459/512, 499/1024, 325319/634200, 60902067/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_11 : DescentRadiusBand := ⟨1843/2048, 253/512, 66551/131572, 1525419/2500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_12 : DescentRadiusBand := ⟨1847/2048, 1/2, 3073/6144, 61082493/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_13 : DescentRadiusBand := ⟨925/1024, 515/1024, 1560007/3139512, 30565943/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_14 : DescentRadiusBand := ⟨463/512, 259/512, 35207/71208, 61164859/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_15 : DescentRadiusBand := ⟨1853/2048, 519/1024, 77143/156550, 30590679/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_16 : DescentRadiusBand := ⟨927/1024, 65/128, 64133/130368, 61197867/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_17 : DescentRadiusBand := ⟨1855/2048, 521/1024, 255919/521108, 12242877/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_18 : DescentRadiusBand := ⟨29/32, 261/512, 765913/1562224, 61230911/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_19 : DescentRadiusBand := ⟨1857/2048, 523/1024, 63672/130093, 61247447/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_20 : DescentRadiusBand := ⟨929/1024, 131/256, 25407/52000, 61263991/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_21 : DescentRadiusBand := ⟨465/512, 525/1024, 760351/1558876, 61297107/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_22 : DescentRadiusBand := ⟨1863/2048, 263/512, 189293/389436, 61346847/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_23 : DescentRadiusBand := ⟨1867/2048, 529/1024, 300617/621720, 30706647/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_24 : DescentRadiusBand := ⟨1873/2048, 533/1024, 1487933/3099192, 30756617/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_25 : DescentRadiusBand := ⟨941/1024, 269/512, 733039/1543536, 15415939/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_26 : DescentRadiusBand := ⟨473/512, 547/1024, 715453/1532124, 15457967/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_27 : DescentRadiusBand := ⟨1901/2048, 557/1024, 347719/759342, 12396791/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_28 : DescentRadiusBand := ⟨1909/2048, 567/1024, 1352681/3008888, 62119773/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_29 : DescentRadiusBand := ⟨1917/2048, 575/1024, 1319177/2984952, 62256187/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_30 : DescentRadiusBand := ⟨481/512, 585/1024, 1282247/2953592, 31188021/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_31 : DescentRadiusBand := ⟨965/1024, 593/1024, 312587/731838, 62479143/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_32 : DescentRadiusBand := ⟨121/128, 75/128, 76397/181472, 12516517/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_33 : DescentRadiusBand := ⟨1941/2048, 19/32, 2329/5616, 62669049/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_34 : DescentRadiusBand := ⟨1945/2048, 615/1024, 1166657/2849912, 7842299/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_35 : DescentRadiusBand := ⟨1949/2048, 621/1024, 1145159/2827448, 62807889/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_36 : DescentRadiusBand := ⟨1953/2048, 313/512, 562487/1404144, 3143877/5000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_37 : DescentRadiusBand := ⟨489/512, 79/128, 45959/116032, 1573247/2500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_38 : DescentRadiusBand := ⟨1959/2048, 637/1024, 271399/691182, 62982307/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_39 : DescentRadiusBand := ⟨981/1024, 641/1024, 356543/916136, 63034821/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_40 : DescentRadiusBand := ⟨1965/2048, 323/512, 262981/681912, 63087423/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_41 : DescentRadiusBand := ⟨1967/2048, 651/1024, 1034069/2706488, 3156127/5000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_42 : DescentRadiusBand := ⟨1969/2048, 327/512, 14609/38480, 986839/1562500⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_43 : DescentRadiusBand := ⟨1971/2048, 329/512, 504739/1338096, 63192891/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_44 : DescentRadiusBand := ⟨1973/2048, 661/1024, 90719/242088, 31614063/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_45 : DescentRadiusBand := ⟨1975/2048, 665/1024, 984607/2645112, 63263399/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_46 : DescentRadiusBand := ⟨1977/2048, 669/1024, 38849/105080, 7912339/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_47 : DescentRadiusBand := ⟨1979/2048, 21/32, 29983/81664, 12666813/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_48 : DescentRadiusBand := ⟨495/512, 169/256, 78827/216224, 15837939/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_49 : DescentRadiusBand := ⟨1981/2048, 339/512, 117391/323164, 63369457/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_50 : DescentRadiusBand := ⟨991/1024, 85/128, 116539/321984, 1980849/3125000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_51 : DescentRadiusBand := ⟨1983/2048, 341/512, 77123/213864, 7925611/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_52 : DescentRadiusBand := ⟨31/32, 171/256, 45931/127840, 63422619/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_53 : DescentRadiusBand := ⟨1985/2048, 343/512, 28492/79599, 1586009/2500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_54 : DescentRadiusBand := ⟨993/1024, 43/64, 2693/7552, 6345811/10000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_55 : DescentRadiusBand := ⟨1987/2048, 345/512, 224483/631928, 6347587/10000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_56 : DescentRadiusBand := ⟨497/512, 173/256, 222749/629472, 63493641/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_57 : DescentRadiusBand := ⟨1989/2048, 347/512, 7367/20900, 63511421/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_58 : DescentRadiusBand := ⟨995/1024, 87/128, 6449/18368, 63529211/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_59 : DescentRadiusBand := ⟨1991/2048, 349/512, 217517/622008, 15886753/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_60 : DescentRadiusBand := ⟨249/256, 175/256, 71921/206496, 31782411/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_61 : DescentRadiusBand := ⟨1993/2048, 703/1024, 106781/307839, 31791321/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_62 : DescentRadiusBand := ⟨997/1024, 705/1024, 77017/222952, 7950059/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_63 : DescentRadiusBand := ⟨1995/2048, 707/1024, 420053/1221084, 63618313/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_64 : DescentRadiusBand := ⟨499/512, 709/1024, 166601/486360, 63636163/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_65 : DescentRadiusBand := ⟨1997/2048, 89/128, 1981/5808, 63654023/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_66 : DescentRadiusBand := ⟨999/1024, 357/512, 16339/48112, 63671893/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_67 : DescentRadiusBand := ⟨1999/2048, 179/256, 3749/11088, 31844887/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_68 : DescentRadiusBand := ⟨125/128, 719/1024, 160159/475800, 3981729/6250000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_69 : DescentRadiusBand := ⟨2001/2048, 721/1024, 33066/98677, 12745113/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_70 : DescentRadiusBand := ⟨1001/1024, 181/256, 39227/117600, 2549739/4000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_71 : DescentRadiusBand := ⟨2003/2048, 363/512, 194321/585272, 15940349/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_72 : DescentRadiusBand := ⟨501/512, 729/1024, 153637/464920, 31889663/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_73 : DescentRadiusBand := ⟨2005/2048, 731/1024, 63407/192794, 63797267/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_74 : DescentRadiusBand := ⟨1003/1024, 367/512, 75173/229680, 31907609/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_75 : DescentRadiusBand := ⟨2007/2048, 737/1024, 53039/162852, 63833179/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_76 : DescentRadiusBand := ⟨251/256, 739/1024, 29407/90744, 1277023/2000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_77 : DescentRadiusBand := ⟨2009/2048, 371/512, 45371/140718, 63869131/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_78 : DescentRadiusBand := ⟨1005/1024, 745/1024, 34127/106392, 31943561/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_79 : DescentRadiusBand := ⟨2011/2048, 187/256, 88421/277104, 15976281/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_80 : DescentRadiusBand := ⟨503/512, 751/1024, 698039/2199288, 12784627/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_81 : DescentRadiusBand := ⟨2013/2048, 377/512, 1913/6060, 63941157/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_82 : DescentRadiusBand := ⟨1007/1024, 757/1024, 679291/2163768, 63959189/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_83 : DescentRadiusBand := ⟨2015/2048, 95/128, 41867/134112, 63977231/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_84 : DescentRadiusBand := ⟨63/64, 763/1024, 220141/709224, 63995283/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_85 : DescentRadiusBand := ⟨2017/2048, 383/512, 2906/9417, 12802669/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_86 : DescentRadiusBand := ⟨1009/1024, 385/512, 319771/1042416, 32015709/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_87 : DescentRadiusBand := ⟨2019/2048, 773/1024, 314999/1033116, 64049501/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_88 : DescentRadiusBand := ⟨505/512, 777/1024, 618521/2041208, 32033797/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_89 : DescentRadiusBand := ⟨2021/2048, 195/256, 38057/126392, 64085697/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_90 : DescentRadiusBand := ⟨1011/1024, 49/64, 2489/8320, 64103811/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_91 : DescentRadiusBand := ⟨2023/2048, 787/1024, 293843/988764, 32060967/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_92 : DescentRadiusBand := ⟨253/256, 791/1024, 576059/1951608, 64140069/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_93 : DescentRadiusBand := ⟨2025/2048, 795/1024, 70549/240679, 64158213/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_94 : DescentRadiusBand := ⟨2027/2048, 799/1024, 110537/379800, 16048633/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_95 : DescentRadiusBand := ⟨507/512, 101/128, 21967/76608, 64212707/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_96 : DescentRadiusBand := ⟨2029/2048, 203/256, 10737/37736, 64230893/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_97 : DescentRadiusBand := ⟨1015/1024, 51/64, 31469/111488, 250973/390625⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_98 : DescentRadiusBand := ⟨2031/2048, 821/1024, 244817/874524, 32133647/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_99 : DescentRadiusBand := ⟨127/128, 413/512, 237857/856944, 64285511/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_100 : DescentRadiusBand := ⟨1017/1024, 831/1024, 57718/209791, 32160987/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_101 : DescentRadiusBand := ⟨2037/2048, 421/512, 1713/6344, 64376747/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_102 : DescentRadiusBand := ⟨2041/2048, 215/256, 31931/122016, 16112481/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_103 : DescentRadiusBand := ⟨2047/2048, 445/512, 152791/614256, 807/1250⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_3_104 : DescentRadiusBand := ⟨1, 485/512, 57721/264816, 64578383/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step8_3 : ConditionalDescentStep :=
  ⟨3, 35217/50000, 523596541/500000000, bounds8_3, [band8_3_0, band8_3_1, band8_3_2, band8_3_3, band8_3_4, band8_3_5, band8_3_6, band8_3_7, band8_3_8, band8_3_9, band8_3_10, band8_3_11, band8_3_12, band8_3_13, band8_3_14, band8_3_15, band8_3_16, band8_3_17, band8_3_18, band8_3_19, band8_3_20, band8_3_21, band8_3_22, band8_3_23, band8_3_24, band8_3_25, band8_3_26, band8_3_27, band8_3_28, band8_3_29, band8_3_30, band8_3_31, band8_3_32, band8_3_33, band8_3_34, band8_3_35, band8_3_36, band8_3_37, band8_3_38, band8_3_39, band8_3_40, band8_3_41, band8_3_42, band8_3_43, band8_3_44, band8_3_45, band8_3_46, band8_3_47, band8_3_48, band8_3_49, band8_3_50, band8_3_51, band8_3_52, band8_3_53, band8_3_54, band8_3_55, band8_3_56, band8_3_57, band8_3_58, band8_3_59, band8_3_60, band8_3_61, band8_3_62, band8_3_63, band8_3_64, band8_3_65, band8_3_66, band8_3_67, band8_3_68, band8_3_69, band8_3_70, band8_3_71, band8_3_72, band8_3_73, band8_3_74, band8_3_75, band8_3_76, band8_3_77, band8_3_78, band8_3_79, band8_3_80, band8_3_81, band8_3_82, band8_3_83, band8_3_84, band8_3_85, band8_3_86, band8_3_87, band8_3_88, band8_3_89, band8_3_90, band8_3_91, band8_3_92, band8_3_93, band8_3_94, band8_3_95, band8_3_96, band8_3_97, band8_3_98, band8_3_99, band8_3_100, band8_3_101, band8_3_102, band8_3_103, band8_3_104]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds8_2 : Array ℕ := #[100000000000000, 0, 79866938979427, 52769171073435, 33814176557651, 7185636727177, 20504599823820]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_2_0 : DescentRadiusBand := ⟨1439/2048, 0, 1, 28592849/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_2_1 : DescentRadiusBand := ⟨23/32, 37/128, 22969/32552, 119793673/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_2_2 : DescentRadiusBand := ⟨739/1024, 307/1024, 421568/611601, 6041763/5000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_2_3 : DescentRadiusBand := ⟨1479/2048, 155/512, 105103/153153, 121010621/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_2_4 : DescentRadiusBand := ⟨743/1024, 155/512, 23339/34034, 60468651/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_2_5 : DescentRadiusBand := ⟨1545/2048, 313/1024, 418594/613593, 30091869/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band8_2_6 : DescentRadiusBand := ⟨1, 335/1024, 1211051/1859611, 28934739/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step8_2 : ConditionalDescentStep :=
  ⟨2, 23947/12500, 138832971/125000000, bounds8_2, [band8_2_0, band8_2_1, band8_2_2, band8_2_3, band8_2_4, band8_2_5, band8_2_6]⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds9_4 : Array ℕ := #[100000000000000, 0, 81955415150131, 60691977153408, 37398221474470, 8331237626345]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_0 : DescentRadiusBand := ⟨153/256, 0, 1, 50035627/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_1 : DescentRadiusBand := ⟨157/256, 1/4, 1283/1536, 12555969/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_2 : DescentRadiusBand := ⟨5/8, 1/4, 421/512, 25182997/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_3 : DescentRadiusBand := ⟨163/256, 1/4, 13/16, 1262723/2500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_4 : DescentRadiusBand := ⟨165/256, 1/4, 411/512, 10120931/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_5 : DescentRadiusBand := ⟨167/256, 1/4, 1223/1536, 50700753/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_6 : DescentRadiusBand := ⟨169/256, 1/4, 1213/1536, 25398609/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_7 : DescentRadiusBand := ⟨171/256, 1/4, 401/512, 1017881/2000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_8 : DescentRadiusBand := ⟨173/256, 1/4, 1193/1536, 12747813/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_9 : DescentRadiusBand := ⟨87/128, 1/4, 1183/1536, 6379999/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_10 : DescentRadiusBand := ⟨175/256, 1/4, 589/768, 25544413/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_11 : DescentRadiusBand := ⟨11/16, 1/4, 391/512, 51137753/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_12 : DescentRadiusBand := ⟨177/256, 1/4, 73/96, 25593387/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_13 : DescentRadiusBand := ⟨89/128, 1/4, 1163/1536, 51235889/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_14 : DescentRadiusBand := ⟨179/256, 1/4, 193/256, 25642549/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_15 : DescentRadiusBand := ⟨45/64, 1/4, 1153/1536, 25667201/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_16 : DescentRadiusBand := ⟨181/256, 1/4, 287/384, 51383801/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_17 : DescentRadiusBand := ⟨91/128, 1/4, 381/512, 10286659/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_18 : DescentRadiusBand := ⟨183/256, 1/4, 569/768, 12870721/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_19 : DescentRadiusBand := ⟨23/32, 1/4, 1133/1536, 5153257/10000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_20 : DescentRadiusBand := ⟨185/256, 1/4, 47/64, 51582351/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_21 : DescentRadiusBand := ⟨93/128, 1/4, 1123/1536, 12908057/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_22 : DescentRadiusBand := ⟨187/256, 1/4, 559/768, 25841101/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_23 : DescentRadiusBand := ⟨47/64, 1/4, 371/512, 51732273/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_24 : DescentRadiusBand := ⟨189/256, 1/4, 277/384, 51782441/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_25 : DescentRadiusBand := ⟨95/128, 1/4, 1103/1536, 25916353/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_26 : DescentRadiusBand := ⟨191/256, 1/4, 183/256, 51883069/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_27 : DescentRadiusBand := ⟨3/4, 1/4, 1093/1536, 5193353/10000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_28 : DescentRadiusBand := ⟨193/256, 1/4, 17/24, 5198409/10000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_29 : DescentRadiusBand := ⟨97/128, 1/4, 361/512, 52034747/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_30 : DescentRadiusBand := ⟨195/256, 1/4, 539/768, 203459/390625⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_31 : DescentRadiusBand := ⟨49/64, 1/4, 1073/1536, 1303409/2500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_32 : DescentRadiusBand := ⟨197/256, 1/4, 89/128, 10437463/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_33 : DescentRadiusBand := ⟨99/128, 1/4, 1063/1536, 5223837/10000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_34 : DescentRadiusBand := ⟨199/256, 1/4, 529/768, 2091581/4000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_35 : DescentRadiusBand := ⟨25/32, 1/4, 351/512, 2617039/5000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_36 : DescentRadiusBand := ⟨201/256, 1/4, 131/192, 10478427/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_37 : DescentRadiusBand := ⟨101/128, 1/4, 1043/1536, 6555449/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_38 : DescentRadiusBand := ⟨203/256, 1/4, 173/256, 1049903/2000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_39 : DescentRadiusBand := ⟨51/64, 1/4, 1033/1536, 52546809/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_40 : DescentRadiusBand := ⟨205/256, 1/4, 257/384, 5259857/10000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_41 : DescentRadiusBand := ⟨103/128, 1/2, 511/768, 52650433/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_42 : DescentRadiusBand := ⟨207/256, 1/2, 253/384, 26351199/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_43 : DescentRadiusBand := ⟨13/16, 1/2, 167/256, 52754467/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_44 : DescentRadiusBand := ⟨209/256, 1/2, 31/48, 26403319/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_45 : DescentRadiusBand := ⟨105/128, 1/2, 491/768, 1651841/3125000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_46 : DescentRadiusBand := ⟨211/256, 1/2, 81/128, 5291129/10000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_47 : DescentRadiusBand := ⟨53/64, 1/2, 481/768, 13240943/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_48 : DescentRadiusBand := ⟨213/256, 1/2, 119/192, 26508179/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_49 : DescentRadiusBand := ⟨107/128, 1/2, 157/256, 53069049/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_50 : DescentRadiusBand := ⟨215/256, 1/2, 233/384, 13280461/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_51 : DescentRadiusBand := ⟨27/32, 1/2, 461/768, 10634949/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_52 : DescentRadiusBand := ⟨217/256, 1/2, 19/32, 53227751/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_53 : DescentRadiusBand := ⟨109/128, 1/2, 451/768, 53280863/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_54 : DescentRadiusBand := ⟨219/256, 1/2, 223/384, 53334081/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_55 : DescentRadiusBand := ⟨55/64, 1/2, 147/256, 10677481/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_56 : DescentRadiusBand := ⟨221/256, 1/2, 109/192, 13360209/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_57 : DescentRadiusBand := ⟨111/128, 1/2, 431/768, 85591/160000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_58 : DescentRadiusBand := ⟨223/256, 1/2, 71/128, 2677401/5000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_59 : DescentRadiusBand := ⟨7/8, 1/2, 421/768, 53601773/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_60 : DescentRadiusBand := ⟨225/256, 1/2, 13/24, 10731127/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_61 : DescentRadiusBand := ⟨113/128, 1/2, 137/256, 13427401/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_62 : DescentRadiusBand := ⟨227/256, 1/2, 203/384, 53763683/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_63 : DescentRadiusBand := ⟨57/64, 1/2, 401/768, 5381787/10000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_64 : DescentRadiusBand := ⟨229/256, 1/2, 33/64, 53872167/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_65 : DescentRadiusBand := ⟨115/128, 1/2, 391/768, 53926573/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_66 : DescentRadiusBand := ⟨231/256, 1/2, 193/384, 53981089/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_67 : DescentRadiusBand := ⟨29/32, 1/2, 127/256, 13508929/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_68 : DescentRadiusBand := ⟨233/256, 1/2, 47/96, 54090453/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_69 : DescentRadiusBand := ⟨235/256, 1/2, 371/768, 27100131/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_70 : DescentRadiusBand := ⟨119/128, 1/2, 361/768, 13591453/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_71 : DescentRadiusBand := ⟨61/64, 1/2, 173/384, 27349983/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_72 : DescentRadiusBand := ⟨249/256, 1/2, 79/192, 27490791/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_4_73 : DescentRadiusBand := ⟨1, 3/4, 361/1024, 221523/400000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step9_4 : ConditionalDescentStep :=
  ⟨4, 39313/100000, 1026171387/1000000000, bounds9_4, [band9_4_0, band9_4_1, band9_4_2, band9_4_3, band9_4_4, band9_4_5, band9_4_6, band9_4_7, band9_4_8, band9_4_9, band9_4_10, band9_4_11, band9_4_12, band9_4_13, band9_4_14, band9_4_15, band9_4_16, band9_4_17, band9_4_18, band9_4_19, band9_4_20, band9_4_21, band9_4_22, band9_4_23, band9_4_24, band9_4_25, band9_4_26, band9_4_27, band9_4_28, band9_4_29, band9_4_30, band9_4_31, band9_4_32, band9_4_33, band9_4_34, band9_4_35, band9_4_36, band9_4_37, band9_4_38, band9_4_39, band9_4_40, band9_4_41, band9_4_42, band9_4_43, band9_4_44, band9_4_45, band9_4_46, band9_4_47, band9_4_48, band9_4_49, band9_4_50, band9_4_51, band9_4_52, band9_4_53, band9_4_54, band9_4_55, band9_4_56, band9_4_57, band9_4_58, band9_4_59, band9_4_60, band9_4_61, band9_4_62, band9_4_63, band9_4_64, band9_4_65, band9_4_66, band9_4_67, band9_4_68, band9_4_69, band9_4_70, band9_4_71, band9_4_72, band9_4_73]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds9_3 : Array ℕ := #[100000000000000, 0, 81955415150131, 60691977153408, 32579292625819, 8331237626345, 1916130442077]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_0 : DescentRadiusBand := ⟨41/64, 0, 1, 29660007/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_1 : DescentRadiusBand := ⟨43/64, 1/4, 55/72, 1889071/3125000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_2 : DescentRadiusBand := ⟨89/128, 1/4, 53/72, 30663321/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_3 : DescentRadiusBand := ⟨91/128, 1/4, 103/144, 30962571/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_4 : DescentRadiusBand := ⟨185/256, 1/4, 101/144, 3119087/5000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_5 : DescentRadiusBand := ⟨187/256, 1/4, 199/288, 31344949/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_6 : DescentRadiusBand := ⟨189/256, 1/4, 197/288, 15750279/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_7 : DescentRadiusBand := ⟨95/128, 1/4, 65/96, 63157887/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_8 : DescentRadiusBand := ⟨191/256, 1/4, 97/144, 63315439/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_9 : DescentRadiusBand := ⟨3/4, 1/4, 193/288, 3173689/5000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_10 : DescentRadiusBand := ⟨193/256, 2/5, 2/3, 31816457/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_11 : DescentRadiusBand := ⟨97/128, 2/5, 127/192, 63792849/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_12 : DescentRadiusBand := ⟨195/256, 2/5, 21/32, 63953589/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_13 : DescentRadiusBand := ⟨49/64, 2/5, 125/192, 32057571/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_14 : DescentRadiusBand := ⟨197/256, 2/5, 31/48, 64277513/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_15 : DescentRadiusBand := ⟨99/128, 2/5, 41/64, 16110177/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_16 : DescentRadiusBand := ⟨199/256, 2/5, 61/96, 32302367/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_17 : DescentRadiusBand := ⟨25/32, 2/5, 121/192, 32384799/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_18 : DescentRadiusBand := ⟨201/256, 2/5, 5/8, 12987061/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_19 : DescentRadiusBand := ⟨101/128, 2/5, 119/192, 32550931/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_20 : DescentRadiusBand := ⟨203/256, 2/5, 59/96, 2610771/4000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_21 : DescentRadiusBand := ⟨51/64, 2/5, 39/64, 4089847/6250000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_22 : DescentRadiusBand := ⟨205/256, 2/5, 29/48, 65606699/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_23 : DescentRadiusBand := ⟨103/128, 2/5, 115/192, 32888361/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_24 : DescentRadiusBand := ⟨207/256, 2/5, 19/32, 65947629/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_25 : DescentRadiusBand := ⟨13/16, 2/5, 113/192, 66119427/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_26 : DescentRadiusBand := ⟨209/256, 2/5, 7/12, 66292121/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_27 : DescentRadiusBand := ⟨105/128, 2/5, 37/64, 66465721/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_28 : DescentRadiusBand := ⟨211/256, 2/5, 55/96, 8330029/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_29 : DescentRadiusBand := ⟨53/64, 2/5, 109/192, 66815661/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_30 : DescentRadiusBand := ⟨213/256, 2/5, 9/16, 66992017/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_31 : DescentRadiusBand := ⟨107/128, 2/5, 107/192, 33584653/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_32 : DescentRadiusBand := ⟨215/256, 2/5, 53/96, 4209221/6250000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_33 : DescentRadiusBand := ⟨27/32, 2/5, 35/64, 13505343/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_34 : DescentRadiusBand := ⟨217/256, 2/5, 13/24, 67706849/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_35 : DescentRadiusBand := ⟨109/128, 2/5, 103/192, 67887947/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_36 : DescentRadiusBand := ⟨219/256, 2/5, 17/32, 68070017/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_37 : DescentRadiusBand := ⟨55/64, 2/5, 101/192, 13650613/20000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_38 : DescentRadiusBand := ⟨221/256, 2/5, 25/48, 68437101/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_39 : DescentRadiusBand := ⟨111/128, 2/5, 33/64, 17155533/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_40 : DescentRadiusBand := ⟨223/256, 2/5, 49/96, 34404083/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_41 : DescentRadiusBand := ⟨7/8, 2/5, 97/192, 17248803/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_42 : DescentRadiusBand := ⟨225/256, 2/5, 1/2, 69183277/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_43 : DescentRadiusBand := ⟨113/128, 1/2, 221/448, 6937237/10000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_44 : DescentRadiusBand := ⟨227/256, 1/2, 109/224, 1113/1600⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_45 : DescentRadiusBand := ⟨229/256, 1/2, 215/448, 69945903/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_46 : DescentRadiusBand := ⟨231/256, 1/2, 209/448, 17583389/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_47 : DescentRadiusBand := ⟨233/256, 1/2, 29/64, 7072553/10000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_48 : DescentRadiusBand := ⟨235/256, 1/2, 197/448, 35560949/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_49 : DescentRadiusBand := ⟨119/128, 1/2, 191/448, 1434497/2000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_50 : DescentRadiusBand := ⟨241/256, 1/2, 13/32, 1130283/1562500⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_51 : DescentRadiusBand := ⟨245/256, 3/5, 391/1024, 73172297/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_52 : DescentRadiusBand := ⟨31/32, 3/5, 355/1024, 73810671/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_53 : DescentRadiusBand := ⟨125/128, 3/5, 41/128, 74242479/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_54 : DescentRadiusBand := ⟨251/256, 3/4, 91/304, 74460283/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_55 : DescentRadiusBand := ⟨63/64, 3/4, 173/608, 9334921/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_56 : DescentRadiusBand := ⟨253/256, 3/4, 41/152, 74899747/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_57 : DescentRadiusBand := ⟨127/128, 3/4, 155/608, 7512143/10000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_3_58 : DescentRadiusBand := ⟨1, 4/5, 19/80, 18892189/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step9_3 : ConditionalDescentStep :=
  ⟨3, 82707/100000, 523596541/500000000, bounds9_3, [band9_3_0, band9_3_1, band9_3_2, band9_3_3, band9_3_4, band9_3_5, band9_3_6, band9_3_7, band9_3_8, band9_3_9, band9_3_10, band9_3_11, band9_3_12, band9_3_13, band9_3_14, band9_3_15, band9_3_16, band9_3_17, band9_3_18, band9_3_19, band9_3_20, band9_3_21, band9_3_22, band9_3_23, band9_3_24, band9_3_25, band9_3_26, band9_3_27, band9_3_28, band9_3_29, band9_3_30, band9_3_31, band9_3_32, band9_3_33, band9_3_34, band9_3_35, band9_3_36, band9_3_37, band9_3_38, band9_3_39, band9_3_40, band9_3_41, band9_3_42, band9_3_43, band9_3_44, band9_3_45, band9_3_46, band9_3_47, band9_3_48, band9_3_49, band9_3_50, band9_3_51, band9_3_52, band9_3_53, band9_3_54, band9_3_55, band9_3_56, band9_3_57, band9_3_58]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds9_2 : Array ℕ := #[100000000000000, 0, 81955415150131, 60691977153408, 32579292625819, 8331237626345, 1916130442077, 11845819577825]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_2_0 : DescentRadiusBand := ⟨165/256, 0, 1, 33337433/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_2_1 : DescentRadiusBand := ⟨21/32, 1/4, 281/384, 17395561/12500000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_2_2 : DescentRadiusBand := ⟨169/256, 1/4, 173/240, 70608547/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_2_3 : DescentRadiusBand := ⟨85/128, 1/4, 459/640, 141725843/100000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_2_4 : DescentRadiusBand := ⟨179/256, 1/4, 137/192, 70445523/50000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band9_2_5 : DescentRadiusBand := ⟨1, 1/4, 1307/1920, 33443433/25000000⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step9_2 : ConditionalDescentStep :=
  ⟨2, 54813/25000, 138832971/125000000, bounds9_2, [band9_2_0, band9_2_1, band9_2_2, band9_2_3, band9_2_4, band9_2_5]⟩
end EHP.Certificates.ConditionalDescent
end
