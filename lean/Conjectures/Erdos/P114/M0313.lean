import Conjectures.Erdos.P114.M0303
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_6_0 : (band11_6_0).valid 11 5 #[] bounds11_6 (431/500) (9072048919701/50000000000000) (505757547/500000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_6_1 : (band11_6_1).valid 11 5 #[] bounds11_6 (431/500) (9072048919701/50000000000000) (505757547/500000000) (25/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_6_2 : (band11_6_2).valid 11 5 #[] bounds11_6 (431/500) (9072048919701/50000000000000) (505757547/500000000) (51/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_6_3 : (band11_6_3).valid 11 5 #[] bounds11_6 (431/500) (9072048919701/50000000000000) (505757547/500000000) (13/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_6_4 : (band11_6_4).valid 11 5 #[] bounds11_6 (431/500) (9072048919701/50000000000000) (505757547/500000000) (53/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_6_5 : (band11_6_5).valid 11 5 #[] bounds11_6 (431/500) (9072048919701/50000000000000) (505757547/500000000) (55/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_6_6 : (band11_6_6).valid 11 5 #[] bounds11_6 (431/500) (9072048919701/50000000000000) (505757547/500000000) (57/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_6_7 : (band11_6_7).valid 11 5 #[] bounds11_6 (431/500) (9072048919701/50000000000000) (505757547/500000000) (15/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_6_8 : (band11_6_8).valid 11 5 #[] bounds11_6 (431/500) (9072048919701/50000000000000) (505757547/500000000) (31/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_6_9 : (band11_6_9).valid 11 5 #[] bounds11_6 (431/500) (9072048919701/50000000000000) (505757547/500000000) (63/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked11_6 : (step11_6).valid 11 #[] (431/500) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step11_6, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell11_6_0, cell11_6_1, cell11_6_2, cell11_6_3, cell11_6_4, cell11_6_5, cell11_6_6, cell11_6_7, cell11_6_8, cell11_6_9, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_0 : (band11_5_0).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_1 : (band11_5_1).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (35/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_2 : (band11_5_2).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (9/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_3 : (band11_5_3).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (37/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_4 : (band11_5_4).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (19/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_5 : (band11_5_5).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (39/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_6 : (band11_5_6).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (5/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_7 : (band11_5_7).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (41/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_8 : (band11_5_8).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (21/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_9 : (band11_5_9).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (11/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_10 : (band11_5_10).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (45/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_11 : (band11_5_11).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (23/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_12 : (band11_5_12).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (47/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_13 : (band11_5_13).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (3/4) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_14 : (band11_5_14).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (49/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_15 : (band11_5_15).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (25/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_16 : (band11_5_16).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (51/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_17 : (band11_5_17).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (13/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_18 : (band11_5_18).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (53/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_19 : (band11_5_19).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (27/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_20 : (band11_5_20).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (55/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_21 : (band11_5_21).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (7/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_22 : (band11_5_22).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (57/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_23 : (band11_5_23).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (29/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_24 : (band11_5_24).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (59/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_25 : (band11_5_25).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (15/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_26 : (band11_5_26).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (61/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_27 : (band11_5_27).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (31/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_5_28 : (band11_5_28).valid 11 6 bounds11_6 bounds11_5 (431/500) (1936982267241/6250000000000) (50832027/50000000) (63/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked11_5 : (step11_5).valid 11 bounds11_6 (431/500) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step11_5, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell11_5_0, cell11_5_1, cell11_5_2, cell11_5_3, cell11_5_4, cell11_5_5, cell11_5_6, cell11_5_7, cell11_5_8, cell11_5_9, cell11_5_10, cell11_5_11, cell11_5_12, cell11_5_13, cell11_5_14, cell11_5_15, cell11_5_16, cell11_5_17, cell11_5_18, cell11_5_19, cell11_5_20, cell11_5_21, cell11_5_22, cell11_5_23, cell11_5_24, cell11_5_25, cell11_5_26, cell11_5_27, cell11_5_28, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_4_0 : (band11_4_0).valid 11 7 bounds11_5 bounds11_4 (431/500) (56422827149507/100000000000000) (1026171387/1000000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_4_1 : (band11_4_1).valid 11 7 bounds11_5 bounds11_4 (431/500) (56422827149507/100000000000000) (1026171387/1000000000) (35/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_4_2 : (band11_4_2).valid 11 7 bounds11_5 bounds11_4 (431/500) (56422827149507/100000000000000) (1026171387/1000000000) (9/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_4_3 : (band11_4_3).valid 11 7 bounds11_5 bounds11_4 (431/500) (56422827149507/100000000000000) (1026171387/1000000000) (37/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_4_4 : (band11_4_4).valid 11 7 bounds11_5 bounds11_4 (431/500) (56422827149507/100000000000000) (1026171387/1000000000) (19/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_4_5 : (band11_4_5).valid 11 7 bounds11_5 bounds11_4 (431/500) (56422827149507/100000000000000) (1026171387/1000000000) (39/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_4_6 : (band11_4_6).valid 11 7 bounds11_5 bounds11_4 (431/500) (56422827149507/100000000000000) (1026171387/1000000000) (5/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_4_7 : (band11_4_7).valid 11 7 bounds11_5 bounds11_4 (431/500) (56422827149507/100000000000000) (1026171387/1000000000) (41/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_4_8 : (band11_4_8).valid 11 7 bounds11_5 bounds11_4 (431/500) (56422827149507/100000000000000) (1026171387/1000000000) (21/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_4_9 : (band11_4_9).valid 11 7 bounds11_5 bounds11_4 (431/500) (56422827149507/100000000000000) (1026171387/1000000000) (43/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_4_10 : (band11_4_10).valid 11 7 bounds11_5 bounds11_4 (431/500) (56422827149507/100000000000000) (1026171387/1000000000) (11/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_4_11 : (band11_4_11).valid 11 7 bounds11_5 bounds11_4 (431/500) (56422827149507/100000000000000) (1026171387/1000000000) (45/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_4_12 : (band11_4_12).valid 11 7 bounds11_5 bounds11_4 (431/500) (56422827149507/100000000000000) (1026171387/1000000000) (23/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_4_13 : (band11_4_13).valid 11 7 bounds11_5 bounds11_4 (431/500) (56422827149507/100000000000000) (1026171387/1000000000) (47/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_4_14 : (band11_4_14).valid 11 7 bounds11_5 bounds11_4 (431/500) (56422827149507/100000000000000) (1026171387/1000000000) (3/4) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_4_15 : (band11_4_15).valid 11 7 bounds11_5 bounds11_4 (431/500) (56422827149507/100000000000000) (1026171387/1000000000) (49/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_4_16 : (band11_4_16).valid 11 7 bounds11_5 bounds11_4 (431/500) (56422827149507/100000000000000) (1026171387/1000000000) (25/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_4_17 : (band11_4_17).valid 11 7 bounds11_5 bounds11_4 (431/500) (56422827149507/100000000000000) (1026171387/1000000000) (51/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_4_18 : (band11_4_18).valid 11 7 bounds11_5 bounds11_4 (431/500) (56422827149507/100000000000000) (1026171387/1000000000) (53/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_4_19 : (band11_4_19).valid 11 7 bounds11_5 bounds11_4 (431/500) (56422827149507/100000000000000) (1026171387/1000000000) (55/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_4_20 : (band11_4_20).valid 11 7 bounds11_5 bounds11_4 (431/500) (56422827149507/100000000000000) (1026171387/1000000000) (57/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_4_21 : (band11_4_21).valid 11 7 bounds11_5 bounds11_4 (431/500) (56422827149507/100000000000000) (1026171387/1000000000) (59/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_4_22 : (band11_4_22).valid 11 7 bounds11_5 bounds11_4 (431/500) (56422827149507/100000000000000) (1026171387/1000000000) (15/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_4_23 : (band11_4_23).valid 11 7 bounds11_5 bounds11_4 (431/500) (56422827149507/100000000000000) (1026171387/1000000000) (31/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_4_24 : (band11_4_24).valid 11 7 bounds11_5 bounds11_4 (431/500) (56422827149507/100000000000000) (1026171387/1000000000) (63/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked11_4 : (step11_4).valid 11 bounds11_5 (431/500) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step11_4, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell11_4_0, cell11_4_1, cell11_4_2, cell11_4_3, cell11_4_4, cell11_4_5, cell11_4_6, cell11_4_7, cell11_4_8, cell11_4_9, cell11_4_10, cell11_4_11, cell11_4_12, cell11_4_13, cell11_4_14, cell11_4_15, cell11_4_16, cell11_4_17, cell11_4_18, cell11_4_19, cell11_4_20, cell11_4_21, cell11_4_22, cell11_4_23, cell11_4_24, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_3_0 : (band11_3_0).valid 11 8 bounds11_4 bounds11_3 (431/500) (58115474048289/50000000000000) (523596541/500000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_3_1 : (band11_3_1).valid 11 8 bounds11_4 bounds11_3 (431/500) (58115474048289/50000000000000) (523596541/500000000) (55/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked11_3 : (step11_3).valid 11 bounds11_4 (431/500) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step11_3, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell11_3_0, cell11_3_1, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_2_0 : (band11_2_0).valid 11 9 bounds11_3 bounds11_2 (431/500) (38937855923059/12500000000000) (138832971/125000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell11_2_1 : (band11_2_1).valid 11 9 bounds11_3 bounds11_2 (431/500) (38937855923059/12500000000000) (138832971/125000000) (1/2) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked11_2 : (step11_2).valid 11 bounds11_3 (431/500) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step11_2, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell11_2_0, cell11_2_1, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def steps11 : List ConditionalDescentStep := [step11_6, step11_5, step11_4, step11_3, step11_2]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked11 : row11.valid 11 ∧ conditionalDescentCovers (431/500) row11 11 #[] steps11=true := by
  refine ⟨by decide +kernel, ?_⟩
  simp only [steps11, conditionalDescentCovers, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨checked11_6, checked11_5, checked11_4, checked11_3, checked11_2, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_0 : (band8_3_0).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_1 : (band8_3_1).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (793/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_2 : (band8_3_2).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (813/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_3 : (band8_3_3).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (831/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_4 : (band8_3_4).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (847/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_5 : (band8_3_5).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1723/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_6 : (band8_3_6).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1749/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_7 : (band8_3_7).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1773/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_8 : (band8_3_8).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (897/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_9 : (band8_3_9).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1813/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_10 : (band8_3_10).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1827/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_11 : (band8_3_11).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (459/512) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_12 : (band8_3_12).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1843/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_13 : (band8_3_13).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1847/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_14 : (band8_3_14).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (925/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_15 : (band8_3_15).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (463/512) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_16 : (band8_3_16).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1853/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_17 : (band8_3_17).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (927/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_18 : (band8_3_18).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1855/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_19 : (band8_3_19).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (29/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_20 : (band8_3_20).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1857/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_21 : (band8_3_21).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (929/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_22 : (band8_3_22).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (465/512) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_23 : (band8_3_23).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1863/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_24 : (band8_3_24).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1867/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_25 : (band8_3_25).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1873/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_26 : (band8_3_26).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (941/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_27 : (band8_3_27).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (473/512) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_28 : (band8_3_28).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1901/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_29 : (band8_3_29).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1909/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_30 : (band8_3_30).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1917/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_31 : (band8_3_31).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (481/512) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_32 : (band8_3_32).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (965/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_33 : (band8_3_33).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (121/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_34 : (band8_3_34).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1941/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_35 : (band8_3_35).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1945/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_36 : (band8_3_36).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1949/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_37 : (band8_3_37).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1953/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_38 : (band8_3_38).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (489/512) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_39 : (band8_3_39).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1959/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_40 : (band8_3_40).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (981/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_41 : (band8_3_41).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1965/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_42 : (band8_3_42).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1967/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_43 : (band8_3_43).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1969/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_44 : (band8_3_44).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1971/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_45 : (band8_3_45).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1973/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_46 : (band8_3_46).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1975/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_47 : (band8_3_47).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1977/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_48 : (band8_3_48).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1979/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_49 : (band8_3_49).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (495/512) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_50 : (band8_3_50).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1981/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_51 : (band8_3_51).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (991/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_52 : (band8_3_52).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1983/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_53 : (band8_3_53).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (31/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_54 : (band8_3_54).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1985/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_55 : (band8_3_55).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (993/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_56 : (band8_3_56).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1987/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_57 : (band8_3_57).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (497/512) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_58 : (band8_3_58).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1989/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_59 : (band8_3_59).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (995/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_60 : (band8_3_60).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1991/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_61 : (band8_3_61).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (249/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_62 : (band8_3_62).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1993/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_63 : (band8_3_63).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (997/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_64 : (band8_3_64).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1995/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_65 : (band8_3_65).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (499/512) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_66 : (band8_3_66).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1997/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_67 : (band8_3_67).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (999/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_68 : (band8_3_68).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1999/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_69 : (band8_3_69).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (125/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_70 : (band8_3_70).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (2001/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_71 : (band8_3_71).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1001/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_72 : (band8_3_72).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (2003/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_73 : (band8_3_73).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (501/512) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_74 : (band8_3_74).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (2005/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_75 : (band8_3_75).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1003/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_76 : (band8_3_76).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (2007/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_77 : (band8_3_77).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (251/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_78 : (band8_3_78).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (2009/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_79 : (band8_3_79).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1005/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_80 : (band8_3_80).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (2011/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_81 : (band8_3_81).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (503/512) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_82 : (band8_3_82).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (2013/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_83 : (band8_3_83).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1007/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_84 : (band8_3_84).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (2015/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_85 : (band8_3_85).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (63/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_86 : (band8_3_86).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (2017/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_87 : (band8_3_87).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1009/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_88 : (band8_3_88).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (2019/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_89 : (band8_3_89).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (505/512) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_90 : (band8_3_90).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (2021/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_91 : (band8_3_91).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1011/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_92 : (band8_3_92).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (2023/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_93 : (band8_3_93).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (253/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_94 : (band8_3_94).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (2025/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_95 : (band8_3_95).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (2027/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_96 : (band8_3_96).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (507/512) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_97 : (band8_3_97).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (2029/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_98 : (band8_3_98).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1015/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_99 : (band8_3_99).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (2031/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_100 : (band8_3_100).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (127/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_101 : (band8_3_101).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (1017/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_102 : (band8_3_102).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (2037/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_103 : (band8_3_103).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (2041/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_3_104 : (band8_3_104).valid 8 5 #[] bounds8_3 (39/50) (35217/50000) (523596541/500000000) (2047/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked8_3 : (step8_3).valid 8 #[] (39/50) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step8_3, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell8_3_0, cell8_3_1, cell8_3_2, cell8_3_3, cell8_3_4, cell8_3_5, cell8_3_6, cell8_3_7, cell8_3_8, cell8_3_9, cell8_3_10, cell8_3_11, cell8_3_12, cell8_3_13, cell8_3_14, cell8_3_15, cell8_3_16, cell8_3_17, cell8_3_18, cell8_3_19, cell8_3_20, cell8_3_21, cell8_3_22, cell8_3_23, cell8_3_24, cell8_3_25, cell8_3_26, cell8_3_27, cell8_3_28, cell8_3_29, cell8_3_30, cell8_3_31, cell8_3_32, cell8_3_33, cell8_3_34, cell8_3_35, cell8_3_36, cell8_3_37, cell8_3_38, cell8_3_39, cell8_3_40, cell8_3_41, cell8_3_42, cell8_3_43, cell8_3_44, cell8_3_45, cell8_3_46, cell8_3_47, cell8_3_48, cell8_3_49, cell8_3_50, cell8_3_51, cell8_3_52, cell8_3_53, cell8_3_54, cell8_3_55, cell8_3_56, cell8_3_57, cell8_3_58, cell8_3_59, cell8_3_60, cell8_3_61, cell8_3_62, cell8_3_63, cell8_3_64, cell8_3_65, cell8_3_66, cell8_3_67, cell8_3_68, cell8_3_69, cell8_3_70, cell8_3_71, cell8_3_72, cell8_3_73, cell8_3_74, cell8_3_75, cell8_3_76, cell8_3_77, cell8_3_78, cell8_3_79, cell8_3_80, cell8_3_81, cell8_3_82, cell8_3_83, cell8_3_84, cell8_3_85, cell8_3_86, cell8_3_87, cell8_3_88, cell8_3_89, cell8_3_90, cell8_3_91, cell8_3_92, cell8_3_93, cell8_3_94, cell8_3_95, cell8_3_96, cell8_3_97, cell8_3_98, cell8_3_99, cell8_3_100, cell8_3_101, cell8_3_102, cell8_3_103, cell8_3_104, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_2_0 : (band8_2_0).valid 8 6 bounds8_3 bounds8_2 (39/50) (23947/12500) (138832971/125000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_2_1 : (band8_2_1).valid 8 6 bounds8_3 bounds8_2 (39/50) (23947/12500) (138832971/125000000) (1439/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_2_2 : (band8_2_2).valid 8 6 bounds8_3 bounds8_2 (39/50) (23947/12500) (138832971/125000000) (23/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_2_3 : (band8_2_3).valid 8 6 bounds8_3 bounds8_2 (39/50) (23947/12500) (138832971/125000000) (739/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_2_4 : (band8_2_4).valid 8 6 bounds8_3 bounds8_2 (39/50) (23947/12500) (138832971/125000000) (1479/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_2_5 : (band8_2_5).valid 8 6 bounds8_3 bounds8_2 (39/50) (23947/12500) (138832971/125000000) (743/1024) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell8_2_6 : (band8_2_6).valid 8 6 bounds8_3 bounds8_2 (39/50) (23947/12500) (138832971/125000000) (1545/2048) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked8_2 : (step8_2).valid 8 bounds8_3 (39/50) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step8_2, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell8_2_0, cell8_2_1, cell8_2_2, cell8_2_3, cell8_2_4, cell8_2_5, cell8_2_6, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_0 : (band9_4_0).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_1 : (band9_4_1).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (153/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_2 : (band9_4_2).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (157/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_3 : (band9_4_3).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (5/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_4 : (band9_4_4).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (163/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_5 : (band9_4_5).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (165/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_6 : (band9_4_6).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (167/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_7 : (band9_4_7).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (169/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_8 : (band9_4_8).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (171/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_9 : (band9_4_9).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (173/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_10 : (band9_4_10).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (87/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_11 : (band9_4_11).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (175/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_12 : (band9_4_12).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (11/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_13 : (band9_4_13).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (177/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_14 : (band9_4_14).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (89/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_15 : (band9_4_15).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (179/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_16 : (band9_4_16).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (45/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_17 : (band9_4_17).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (181/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_18 : (band9_4_18).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (91/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_19 : (band9_4_19).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (183/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_20 : (band9_4_20).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (23/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_21 : (band9_4_21).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (185/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_22 : (band9_4_22).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (93/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_23 : (band9_4_23).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (187/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_24 : (band9_4_24).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (47/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_25 : (band9_4_25).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (189/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_26 : (band9_4_26).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (95/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_27 : (band9_4_27).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (191/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_28 : (band9_4_28).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (3/4) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_29 : (band9_4_29).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (193/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_30 : (band9_4_30).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (97/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_31 : (band9_4_31).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (195/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_32 : (band9_4_32).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (49/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_33 : (band9_4_33).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (197/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_34 : (band9_4_34).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (99/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_35 : (band9_4_35).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (199/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_36 : (band9_4_36).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (25/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_37 : (band9_4_37).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (201/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_38 : (band9_4_38).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (101/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_39 : (band9_4_39).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (203/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_40 : (band9_4_40).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (51/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_41 : (band9_4_41).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (205/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_42 : (band9_4_42).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (103/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_43 : (band9_4_43).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (207/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_44 : (band9_4_44).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (13/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_45 : (band9_4_45).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (209/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_46 : (band9_4_46).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (105/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_47 : (band9_4_47).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (211/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_48 : (band9_4_48).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (53/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_49 : (band9_4_49).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (213/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_50 : (band9_4_50).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (107/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_51 : (band9_4_51).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (215/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_52 : (band9_4_52).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (27/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_53 : (band9_4_53).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (217/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_54 : (band9_4_54).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (109/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_55 : (band9_4_55).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (219/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_56 : (band9_4_56).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (55/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_57 : (band9_4_57).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (221/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_58 : (band9_4_58).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (111/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_59 : (band9_4_59).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (223/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_60 : (band9_4_60).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (7/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_61 : (band9_4_61).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (225/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_62 : (band9_4_62).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (113/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_63 : (band9_4_63).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (227/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_64 : (band9_4_64).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (57/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_65 : (band9_4_65).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (229/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_66 : (band9_4_66).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (115/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_67 : (band9_4_67).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (231/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_68 : (band9_4_68).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (29/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_69 : (band9_4_69).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (233/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_70 : (band9_4_70).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (235/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_71 : (band9_4_71).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (119/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_72 : (band9_4_72).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (61/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_4_73 : (band9_4_73).valid 9 5 #[] bounds9_4 (41/50) (39313/100000) (1026171387/1000000000) (249/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked9_4 : (step9_4).valid 9 #[] (41/50) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step9_4, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell9_4_0, cell9_4_1, cell9_4_2, cell9_4_3, cell9_4_4, cell9_4_5, cell9_4_6, cell9_4_7, cell9_4_8, cell9_4_9, cell9_4_10, cell9_4_11, cell9_4_12, cell9_4_13, cell9_4_14, cell9_4_15, cell9_4_16, cell9_4_17, cell9_4_18, cell9_4_19, cell9_4_20, cell9_4_21, cell9_4_22, cell9_4_23, cell9_4_24, cell9_4_25, cell9_4_26, cell9_4_27, cell9_4_28, cell9_4_29, cell9_4_30, cell9_4_31, cell9_4_32, cell9_4_33, cell9_4_34, cell9_4_35, cell9_4_36, cell9_4_37, cell9_4_38, cell9_4_39, cell9_4_40, cell9_4_41, cell9_4_42, cell9_4_43, cell9_4_44, cell9_4_45, cell9_4_46, cell9_4_47, cell9_4_48, cell9_4_49, cell9_4_50, cell9_4_51, cell9_4_52, cell9_4_53, cell9_4_54, cell9_4_55, cell9_4_56, cell9_4_57, cell9_4_58, cell9_4_59, cell9_4_60, cell9_4_61, cell9_4_62, cell9_4_63, cell9_4_64, cell9_4_65, cell9_4_66, cell9_4_67, cell9_4_68, cell9_4_69, cell9_4_70, cell9_4_71, cell9_4_72, cell9_4_73, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_0 : (band9_3_0).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_1 : (band9_3_1).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (41/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_2 : (band9_3_2).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (43/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_3 : (band9_3_3).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (89/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_4 : (band9_3_4).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (91/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_5 : (band9_3_5).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (185/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_6 : (band9_3_6).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (187/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_7 : (band9_3_7).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (189/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_8 : (band9_3_8).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (95/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_9 : (band9_3_9).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (191/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_10 : (band9_3_10).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (3/4) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_11 : (band9_3_11).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (193/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_12 : (band9_3_12).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (97/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_13 : (band9_3_13).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (195/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_14 : (band9_3_14).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (49/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_15 : (band9_3_15).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (197/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_16 : (band9_3_16).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (99/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_17 : (band9_3_17).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (199/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_18 : (band9_3_18).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (25/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_19 : (band9_3_19).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (201/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_20 : (band9_3_20).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (101/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_21 : (band9_3_21).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (203/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_22 : (band9_3_22).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (51/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_23 : (band9_3_23).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (205/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_24 : (band9_3_24).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (103/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_25 : (band9_3_25).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (207/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_26 : (band9_3_26).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (13/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_27 : (band9_3_27).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (209/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_28 : (band9_3_28).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (105/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_29 : (band9_3_29).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (211/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_30 : (band9_3_30).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (53/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_31 : (band9_3_31).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (213/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_32 : (band9_3_32).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (107/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_33 : (band9_3_33).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (215/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_34 : (band9_3_34).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (27/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_35 : (band9_3_35).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (217/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_36 : (band9_3_36).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (109/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_37 : (band9_3_37).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (219/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_38 : (band9_3_38).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (55/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_39 : (band9_3_39).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (221/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_40 : (band9_3_40).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (111/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_41 : (band9_3_41).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (223/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_42 : (band9_3_42).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (7/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_43 : (band9_3_43).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (225/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_44 : (band9_3_44).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (113/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_45 : (band9_3_45).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (227/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_46 : (band9_3_46).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (229/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_47 : (band9_3_47).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (231/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_48 : (band9_3_48).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (233/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_49 : (band9_3_49).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (235/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_50 : (band9_3_50).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (119/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_51 : (band9_3_51).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (241/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_52 : (band9_3_52).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (245/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_53 : (band9_3_53).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (31/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_54 : (band9_3_54).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (125/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_55 : (band9_3_55).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (251/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_56 : (band9_3_56).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (63/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_57 : (band9_3_57).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (253/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_3_58 : (band9_3_58).valid 9 6 bounds9_4 bounds9_3 (41/50) (82707/100000) (523596541/500000000) (127/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked9_3 : (step9_3).valid 9 bounds9_4 (41/50) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step9_3, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell9_3_0, cell9_3_1, cell9_3_2, cell9_3_3, cell9_3_4, cell9_3_5, cell9_3_6, cell9_3_7, cell9_3_8, cell9_3_9, cell9_3_10, cell9_3_11, cell9_3_12, cell9_3_13, cell9_3_14, cell9_3_15, cell9_3_16, cell9_3_17, cell9_3_18, cell9_3_19, cell9_3_20, cell9_3_21, cell9_3_22, cell9_3_23, cell9_3_24, cell9_3_25, cell9_3_26, cell9_3_27, cell9_3_28, cell9_3_29, cell9_3_30, cell9_3_31, cell9_3_32, cell9_3_33, cell9_3_34, cell9_3_35, cell9_3_36, cell9_3_37, cell9_3_38, cell9_3_39, cell9_3_40, cell9_3_41, cell9_3_42, cell9_3_43, cell9_3_44, cell9_3_45, cell9_3_46, cell9_3_47, cell9_3_48, cell9_3_49, cell9_3_50, cell9_3_51, cell9_3_52, cell9_3_53, cell9_3_54, cell9_3_55, cell9_3_56, cell9_3_57, cell9_3_58, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_2_0 : (band9_2_0).valid 9 7 bounds9_3 bounds9_2 (41/50) (54813/25000) (138832971/125000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_2_1 : (band9_2_1).valid 9 7 bounds9_3 bounds9_2 (41/50) (54813/25000) (138832971/125000000) (165/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_2_2 : (band9_2_2).valid 9 7 bounds9_3 bounds9_2 (41/50) (54813/25000) (138832971/125000000) (21/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_2_3 : (band9_2_3).valid 9 7 bounds9_3 bounds9_2 (41/50) (54813/25000) (138832971/125000000) (169/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_2_4 : (band9_2_4).valid 9 7 bounds9_3 bounds9_2 (41/50) (54813/25000) (138832971/125000000) (85/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell9_2_5 : (band9_2_5).valid 9 7 bounds9_3 bounds9_2 (41/50) (54813/25000) (138832971/125000000) (179/256) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked9_2 : (step9_2).valid 9 bounds9_3 (41/50) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step9_2, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell9_2_0, cell9_2_1, cell9_2_2, cell9_2_3, cell9_2_4, cell9_2_5, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
