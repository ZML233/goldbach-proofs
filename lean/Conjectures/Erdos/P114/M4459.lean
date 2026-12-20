import Conjectures.Erdos.P114.M0303
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_5_0 : (band10_5_0).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_5_1 : (band10_5_1).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (97/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_5_2 : (band10_5_2).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (49/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_5_3 : (band10_5_3).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (99/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_5_4 : (band10_5_4).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (25/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_5_5 : (band10_5_5).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (101/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_5_6 : (band10_5_6).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (51/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_5_7 : (band10_5_7).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (103/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_5_8 : (band10_5_8).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (13/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_5_9 : (band10_5_9).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (105/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_5_10 : (band10_5_10).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (107/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_5_11 : (band10_5_11).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (27/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_5_12 : (band10_5_12).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (109/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_5_13 : (band10_5_13).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (111/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_5_14 : (band10_5_14).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (115/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_5_15 : (band10_5_15).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (15/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_5_16 : (band10_5_16).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (31/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_5_17 : (band10_5_17).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (127/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked10_5 : (step10_5).valid 10 #[] (841/1000) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step10_5, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell10_5_0, cell10_5_1, cell10_5_2, cell10_5_3, cell10_5_4, cell10_5_5, cell10_5_6, cell10_5_7, cell10_5_8, cell10_5_9, cell10_5_10, cell10_5_11, cell10_5_12, cell10_5_13, cell10_5_14, cell10_5_15, cell10_5_16, cell10_5_17, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_0 : (band10_4_0).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_1 : (band10_4_1).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (69/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_2 : (band10_4_2).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (35/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_3 : (band10_4_3).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (71/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_4 : (band10_4_4).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (9/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_5 : (band10_4_5).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (73/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_6 : (band10_4_6).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (37/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_7 : (band10_4_7).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (75/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_8 : (band10_4_8).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (19/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_9 : (band10_4_9).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (77/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_10 : (band10_4_10).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (39/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_11 : (band10_4_11).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (79/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_12 : (band10_4_12).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (5/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_13 : (band10_4_13).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (81/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_14 : (band10_4_14).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (41/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_15 : (band10_4_15).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (83/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_16 : (band10_4_16).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (21/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_17 : (band10_4_17).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (85/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_18 : (band10_4_18).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (43/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_19 : (band10_4_19).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (87/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_20 : (band10_4_20).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (11/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_21 : (band10_4_21).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (89/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_22 : (band10_4_22).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (45/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_23 : (band10_4_23).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (91/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_24 : (band10_4_24).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (23/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_25 : (band10_4_25).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (93/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_26 : (band10_4_26).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (47/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_27 : (band10_4_27).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (95/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_28 : (band10_4_28).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (3/4) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_29 : (band10_4_29).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (97/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_30 : (band10_4_30).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (99/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_31 : (band10_4_31).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (51/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_32 : (band10_4_32).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (53/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_33 : (band10_4_33).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (55/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_34 : (band10_4_34).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (111/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_35 : (band10_4_35).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (7/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_36 : (band10_4_36).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (113/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_37 : (band10_4_37).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (115/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_38 : (band10_4_38).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (117/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_39 : (band10_4_39).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (119/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_40 : (band10_4_40).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (15/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_41 : (band10_4_41).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (121/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_42 : (band10_4_42).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (61/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_43 : (band10_4_43).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (123/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_44 : (band10_4_44).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (31/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_45 : (band10_4_45).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (125/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_46 : (band10_4_46).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (63/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_4_47 : (band10_4_47).valid 10 6 bounds10_5 bounds10_4 (841/1000) (463/1000) (1026171387/1000000000) (127/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked10_4 : (step10_4).valid 10 bounds10_5 (841/1000) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step10_4, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell10_4_0, cell10_4_1, cell10_4_2, cell10_4_3, cell10_4_4, cell10_4_5, cell10_4_6, cell10_4_7, cell10_4_8, cell10_4_9, cell10_4_10, cell10_4_11, cell10_4_12, cell10_4_13, cell10_4_14, cell10_4_15, cell10_4_16, cell10_4_17, cell10_4_18, cell10_4_19, cell10_4_20, cell10_4_21, cell10_4_22, cell10_4_23, cell10_4_24, cell10_4_25, cell10_4_26, cell10_4_27, cell10_4_28, cell10_4_29, cell10_4_30, cell10_4_31, cell10_4_32, cell10_4_33, cell10_4_34, cell10_4_35, cell10_4_36, cell10_4_37, cell10_4_38, cell10_4_39, cell10_4_40, cell10_4_41, cell10_4_42, cell10_4_43, cell10_4_44, cell10_4_45, cell10_4_46, cell10_4_47, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_3_0 : (band10_3_0).valid 10 7 bounds10_4 bounds10_3 (841/1000) (237/250) (523596541/500000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_3_1 : (band10_3_1).valid 10 7 bounds10_4 bounds10_3 (841/1000) (237/250) (523596541/500000000) (117/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_3_2 : (band10_3_2).valid 10 7 bounds10_4 bounds10_3 (841/1000) (237/250) (523596541/500000000) (59/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_3_3 : (band10_3_3).valid 10 7 bounds10_4 bounds10_3 (841/1000) (237/250) (523596541/500000000) (119/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_3_4 : (band10_3_4).valid 10 7 bounds10_4 bounds10_3 (841/1000) (237/250) (523596541/500000000) (121/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked10_3 : (step10_3).valid 10 bounds10_4 (841/1000) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step10_3, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell10_3_0, cell10_3_1, cell10_3_2, cell10_3_3, cell10_3_4, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_2_0 : (band10_2_0).valid 10 8 bounds10_3 bounds10_2 (841/1000) (617/250) (138832971/125000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell10_2_1 : (band10_2_1).valid 10 8 bounds10_3 bounds10_2 (841/1000) (617/250) (138832971/125000000) (19/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked10_2 : (step10_2).valid 10 bounds10_3 (841/1000) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step10_2, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell10_2_0, cell10_2_1, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def steps10 : List ConditionalDescentStep := [step10_5, step10_4, step10_3, step10_2]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked10 : row10.valid 10 ∧ conditionalDescentCovers (841/1000) row10 10 #[] steps10=true := by
  refine ⟨by decide +kernel, ?_⟩
  simp only [steps10, conditionalDescentCovers, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨checked10_5, checked10_4, checked10_3, checked10_2, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
