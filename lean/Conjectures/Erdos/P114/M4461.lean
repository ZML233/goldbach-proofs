import Conjectures.Erdos.P114.M4424
import Conjectures.Erdos.P114.M0303
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_9_0 : (band14_9_0).valid 14 5 #[] bounds14_9 (33/40) (10450124619293/100000000000000) (251273763/250000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_9_1 : (band14_9_1).valid 14 5 #[] bounds14_9 (33/40) (10450124619293/100000000000000) (251273763/250000000) (7/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_9_2 : (band14_9_2).valid 14 5 #[] bounds14_9 (33/40) (10450124619293/100000000000000) (251273763/250000000) (15/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked14_9 : (step14_9).valid 14 #[] (33/40) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step14_9, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell14_9_0, cell14_9_1, cell14_9_2, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_8_0 : (band14_8_0).valid 14 6 bounds14_9 bounds14_8 (33/40) (15892144209013/100000000000000) (1006454531/1000000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_8_1 : (band14_8_1).valid 14 6 bounds14_9 bounds14_8 (33/40) (15892144209013/100000000000000) (1006454531/1000000000) (5/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_8_2 : (band14_8_2).valid 14 6 bounds14_9 bounds14_8 (33/40) (15892144209013/100000000000000) (1006454531/1000000000) (11/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_8_3 : (band14_8_3).valid 14 6 bounds14_9 bounds14_8 (33/40) (15892144209013/100000000000000) (1006454531/1000000000) (3/4) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_8_4 : (band14_8_4).valid 14 6 bounds14_9 bounds14_8 (33/40) (15892144209013/100000000000000) (1006454531/1000000000) (13/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_8_5 : (band14_8_5).valid 14 6 bounds14_9 bounds14_8 (33/40) (15892144209013/100000000000000) (1006454531/1000000000) (7/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_8_6 : (band14_8_6).valid 14 6 bounds14_9 bounds14_8 (33/40) (15892144209013/100000000000000) (1006454531/1000000000) (15/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked14_8 : (step14_8).valid 14 bounds14_9 (33/40) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step14_8, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell14_8_0, cell14_8_1, cell14_8_2, cell14_8_3, cell14_8_4, cell14_8_5, cell14_8_6, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_7_0 : (band14_7_0).valid 14 7 bounds14_8 bounds14_7 (33/40) (12131744222157/50000000000000) (1008442061/1000000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_7_1 : (band14_7_1).valid 14 7 bounds14_8 bounds14_7 (33/40) (12131744222157/50000000000000) (1008442061/1000000000) (5/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_7_2 : (band14_7_2).valid 14 7 bounds14_8 bounds14_7 (33/40) (12131744222157/50000000000000) (1008442061/1000000000) (11/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_7_3 : (band14_7_3).valid 14 7 bounds14_8 bounds14_7 (33/40) (12131744222157/50000000000000) (1008442061/1000000000) (3/4) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_7_4 : (band14_7_4).valid 14 7 bounds14_8 bounds14_7 (33/40) (12131744222157/50000000000000) (1008442061/1000000000) (13/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_7_5 : (band14_7_5).valid 14 7 bounds14_8 bounds14_7 (33/40) (12131744222157/50000000000000) (1008442061/1000000000) (7/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_7_6 : (band14_7_6).valid 14 7 bounds14_8 bounds14_7 (33/40) (12131744222157/50000000000000) (1008442061/1000000000) (15/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked14_7 : (step14_7).valid 14 bounds14_8 (33/40) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step14_7, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell14_7_0, cell14_7_1, cell14_7_2, cell14_7_3, cell14_7_4, cell14_7_5, cell14_7_6, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_6_0 : (band14_6_0).valid 14 8 bounds14_7 bounds14_6 (33/40) (757123554941/2000000000000) (505757547/500000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_6_1 : (band14_6_1).valid 14 8 bounds14_7 bounds14_6 (33/40) (757123554941/2000000000000) (505757547/500000000) (5/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_6_2 : (band14_6_2).valid 14 8 bounds14_7 bounds14_6 (33/40) (757123554941/2000000000000) (505757547/500000000) (11/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_6_3 : (band14_6_3).valid 14 8 bounds14_7 bounds14_6 (33/40) (757123554941/2000000000000) (505757547/500000000) (3/4) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_6_4 : (band14_6_4).valid 14 8 bounds14_7 bounds14_6 (33/40) (757123554941/2000000000000) (505757547/500000000) (13/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_6_5 : (band14_6_5).valid 14 8 bounds14_7 bounds14_6 (33/40) (757123554941/2000000000000) (505757547/500000000) (7/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_6_6 : (band14_6_6).valid 14 8 bounds14_7 bounds14_6 (33/40) (757123554941/2000000000000) (505757547/500000000) (15/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked14_6 : (step14_6).valid 14 bounds14_7 (33/40) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step14_6, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell14_6_0, cell14_6_1, cell14_6_2, cell14_6_3, cell14_6_4, cell14_6_5, cell14_6_6, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_5_0 : (band14_5_0).valid 14 9 bounds14_6 bounds14_5 (33/40) (12326614138003/20000000000000) (50832027/50000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_5_1 : (band14_5_1).valid 14 9 bounds14_6 bounds14_5 (33/40) (12326614138003/20000000000000) (50832027/50000000) (9/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_5_2 : (band14_5_2).valid 14 9 bounds14_6 bounds14_5 (33/40) (12326614138003/20000000000000) (50832027/50000000) (5/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_5_3 : (band14_5_3).valid 14 9 bounds14_6 bounds14_5 (33/40) (12326614138003/20000000000000) (50832027/50000000) (11/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_5_4 : (band14_5_4).valid 14 9 bounds14_6 bounds14_5 (33/40) (12326614138003/20000000000000) (50832027/50000000) (3/4) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_5_5 : (band14_5_5).valid 14 9 bounds14_6 bounds14_5 (33/40) (12326614138003/20000000000000) (50832027/50000000) (13/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_5_6 : (band14_5_6).valid 14 9 bounds14_6 bounds14_5 (33/40) (12326614138003/20000000000000) (50832027/50000000) (7/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_5_7 : (band14_5_7).valid 14 9 bounds14_6 bounds14_5 (33/40) (12326614138003/20000000000000) (50832027/50000000) (15/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked14_5 : (step14_5).valid 14 bounds14_6 (33/40) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step14_5, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell14_5_0, cell14_5_1, cell14_5_2, cell14_5_3, cell14_5_4, cell14_5_5, cell14_5_6, cell14_5_7, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_4_0 : (band14_4_0).valid 14 10 bounds14_5 bounds14_4 (33/40) (53997235410193/50000000000000) (1026171387/1000000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_4_1 : (band14_4_1).valid 14 10 bounds14_5 bounds14_4 (33/40) (53997235410193/50000000000000) (1026171387/1000000000) (7/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked14_4 : (step14_4).valid 14 bounds14_5 (33/40) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step14_4, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell14_4_0, cell14_4_1, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_3_0 : (band14_3_0).valid 14 11 bounds14_4 bounds14_3 (33/40) (53877913640793/25000000000000) (523596541/500000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_3_1 : (band14_3_1).valid 14 11 bounds14_4 bounds14_3 (33/40) (53877913640793/25000000000000) (523596541/500000000) (5/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked14_3 : (step14_3).valid 14 bounds14_4 (33/40) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step14_3, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell14_3_0, cell14_3_1, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_2_0 : (band14_2_0).valid 14 12 bounds14_3 bounds14_2 (33/40) (280951195824479/50000000000000) (138832971/125000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell14_2_1 : (band14_2_1).valid 14 12 bounds14_3 bounds14_2 (33/40) (280951195824479/50000000000000) (138832971/125000000) (5/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked14_2 : (step14_2).valid 14 bounds14_3 (33/40) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step14_2, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell14_2_0, cell14_2_1, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def steps14 : List ConditionalDescentStep := [step14_9, step14_8, step14_7, step14_6, step14_5, step14_4, step14_3, step14_2]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked14 : row14.valid 14 ∧ conditionalDescentCovers (33/40) row14 14 #[] steps14=true := by
  refine ⟨by decide +kernel, ?_⟩
  simp only [steps14, conditionalDescentCovers, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨checked14_9, checked14_8, checked14_7, checked14_6, checked14_5, checked14_4, checked14_3, checked14_2, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_8_0 : (band13_8_0).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_8_1 : (band13_8_1).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (93/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_8_2 : (band13_8_2).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (47/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_8_3 : (band13_8_3).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (95/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_8_4 : (band13_8_4).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (3/4) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_8_5 : (band13_8_5).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (97/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_8_6 : (band13_8_6).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (49/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_8_7 : (band13_8_7).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (99/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_8_8 : (band13_8_8).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (25/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_8_9 : (band13_8_9).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (101/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_8_10 : (band13_8_10).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (51/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_8_11 : (band13_8_11).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (103/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_8_12 : (band13_8_12).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (13/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_8_13 : (band13_8_13).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (53/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_8_14 : (band13_8_14).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (27/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_8_15 : (band13_8_15).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (109/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_8_16 : (band13_8_16).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (7/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_8_17 : (band13_8_17).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (59/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_8_18 : (band13_8_18).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (31/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked13_8 : (step13_8).valid 13 #[] (827/1000) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step13_8, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell13_8_0, cell13_8_1, cell13_8_2, cell13_8_3, cell13_8_4, cell13_8_5, cell13_8_6, cell13_8_7, cell13_8_8, cell13_8_9, cell13_8_10, cell13_8_11, cell13_8_12, cell13_8_13, cell13_8_14, cell13_8_15, cell13_8_16, cell13_8_17, cell13_8_18, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_0 : (band13_7_0).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_1 : (band13_7_1).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (17/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_2 : (band13_7_2).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (69/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_3 : (band13_7_3).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (35/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_4 : (band13_7_4).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (71/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_5 : (band13_7_5).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (9/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_6 : (band13_7_6).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (73/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_7 : (band13_7_7).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (75/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_8 : (band13_7_8).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (77/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_9 : (band13_7_9).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (79/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_10 : (band13_7_10).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (41/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_11 : (band13_7_11).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (83/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_12 : (band13_7_12).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (21/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_13 : (band13_7_13).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (85/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_14 : (band13_7_14).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (43/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_15 : (band13_7_15).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (87/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_16 : (band13_7_16).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (11/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_17 : (band13_7_17).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (89/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_18 : (band13_7_18).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (45/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_19 : (band13_7_19).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (91/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_20 : (band13_7_20).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (23/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_21 : (band13_7_21).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (93/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_22 : (band13_7_22).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (47/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_23 : (band13_7_23).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (95/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_24 : (band13_7_24).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (3/4) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_25 : (band13_7_25).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (97/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_26 : (band13_7_26).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (49/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_27 : (band13_7_27).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (25/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_28 : (band13_7_28).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (51/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_29 : (band13_7_29).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (105/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_30 : (band13_7_30).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (27/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_31 : (band13_7_31).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (111/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_32 : (band13_7_32).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (7/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_33 : (band13_7_33).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (57/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_34 : (band13_7_34).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (117/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_35 : (band13_7_35).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (15/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_36 : (band13_7_36).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (121/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_37 : (band13_7_37).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (31/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_7_38 : (band13_7_38).valid 13 6 bounds13_8 bounds13_7 (827/1000) (10478634696773/50000000000000) (1008442061/1000000000) (127/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked13_7 : (step13_7).valid 13 bounds13_8 (827/1000) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step13_7, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell13_7_0, cell13_7_1, cell13_7_2, cell13_7_3, cell13_7_4, cell13_7_5, cell13_7_6, cell13_7_7, cell13_7_8, cell13_7_9, cell13_7_10, cell13_7_11, cell13_7_12, cell13_7_13, cell13_7_14, cell13_7_15, cell13_7_16, cell13_7_17, cell13_7_18, cell13_7_19, cell13_7_20, cell13_7_21, cell13_7_22, cell13_7_23, cell13_7_24, cell13_7_25, cell13_7_26, cell13_7_27, cell13_7_28, cell13_7_29, cell13_7_30, cell13_7_31, cell13_7_32, cell13_7_33, cell13_7_34, cell13_7_35, cell13_7_36, cell13_7_37, cell13_7_38, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_0 : (band13_6_0).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_1 : (band13_6_1).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (17/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_2 : (band13_6_2).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (69/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_3 : (band13_6_3).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (35/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_4 : (band13_6_4).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (71/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_5 : (band13_6_5).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (9/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_6 : (band13_6_6).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (73/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_7 : (band13_6_7).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (37/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_8 : (band13_6_8).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (19/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_9 : (band13_6_9).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (79/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_10 : (band13_6_10).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (83/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_11 : (band13_6_11).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (11/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_12 : (band13_6_12).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (23/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_13 : (band13_6_13).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (93/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_14 : (band13_6_14).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (47/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_15 : (band13_6_15).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (3/4) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_16 : (band13_6_16).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (99/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_17 : (band13_6_17).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (13/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_18 : (band13_6_18).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (109/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_19 : (band13_6_19).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (7/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_20 : (band13_6_20).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (113/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_21 : (band13_6_21).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (29/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_22 : (band13_6_22).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (117/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_23 : (band13_6_23).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (59/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_24 : (band13_6_24).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (15/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_25 : (band13_6_25).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (61/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_26 : (band13_6_26).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (123/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_27 : (band13_6_27).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (31/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_28 : (band13_6_28).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (125/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_29 : (band13_6_29).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (63/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_6_30 : (band13_6_30).valid 13 7 bounds13_7 bounds13_6 (827/1000) (4172277416171/12500000000000) (505757547/500000000) (127/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked13_6 : (step13_6).valid 13 bounds13_7 (827/1000) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step13_6, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell13_6_0, cell13_6_1, cell13_6_2, cell13_6_3, cell13_6_4, cell13_6_5, cell13_6_6, cell13_6_7, cell13_6_8, cell13_6_9, cell13_6_10, cell13_6_11, cell13_6_12, cell13_6_13, cell13_6_14, cell13_6_15, cell13_6_16, cell13_6_17, cell13_6_18, cell13_6_19, cell13_6_20, cell13_6_21, cell13_6_22, cell13_6_23, cell13_6_24, cell13_6_25, cell13_6_26, cell13_6_27, cell13_6_28, cell13_6_29, cell13_6_30, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_0 : (band13_5_0).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_1 : (band13_5_1).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (1/2) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_2 : (band13_5_2).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (33/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_3 : (band13_5_3).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (67/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_4 : (band13_5_4).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (17/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_5 : (band13_5_5).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (69/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_6 : (band13_5_6).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (35/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_7 : (band13_5_7).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (71/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_8 : (band13_5_8).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (9/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_9 : (band13_5_9).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (73/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_10 : (band13_5_10).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (37/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_11 : (band13_5_11).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (75/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_12 : (band13_5_12).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (19/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_13 : (band13_5_13).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (77/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_14 : (band13_5_14).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (39/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_15 : (band13_5_15).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (79/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_16 : (band13_5_16).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (5/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_17 : (band13_5_17).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (41/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_18 : (band13_5_18).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (21/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_19 : (band13_5_19).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (43/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_20 : (band13_5_20).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (11/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_21 : (band13_5_21).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (45/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_22 : (band13_5_22).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (93/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_23 : (band13_5_23).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (3/4) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_24 : (band13_5_24).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (25/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_25 : (band13_5_25).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (101/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_26 : (band13_5_26).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (51/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_27 : (band13_5_27).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (103/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_28 : (band13_5_28).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (105/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_29 : (band13_5_29).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (27/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_30 : (band13_5_30).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (55/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_31 : (band13_5_31).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (111/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_32 : (band13_5_32).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (113/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_33 : (band13_5_33).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (57/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_34 : (band13_5_34).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (115/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_35 : (band13_5_35).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (117/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_36 : (band13_5_36).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (61/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_37 : (band13_5_37).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (125/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_38 : (band13_5_38).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (63/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_5_39 : (band13_5_39).valid 13 8 bounds13_6 bounds13_5 (827/1000) (11040613606417/20000000000000) (50832027/50000000) (127/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked13_5 : (step13_5).valid 13 bounds13_6 (827/1000) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step13_5, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell13_5_0, cell13_5_1, cell13_5_2, cell13_5_3, cell13_5_4, cell13_5_5, cell13_5_6, cell13_5_7, cell13_5_8, cell13_5_9, cell13_5_10, cell13_5_11, cell13_5_12, cell13_5_13, cell13_5_14, cell13_5_15, cell13_5_16, cell13_5_17, cell13_5_18, cell13_5_19, cell13_5_20, cell13_5_21, cell13_5_22, cell13_5_23, cell13_5_24, cell13_5_25, cell13_5_26, cell13_5_27, cell13_5_28, cell13_5_29, cell13_5_30, cell13_5_31, cell13_5_32, cell13_5_33, cell13_5_34, cell13_5_35, cell13_5_36, cell13_5_37, cell13_5_38, cell13_5_39, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_4_0 : (band13_4_0).valid 13 9 bounds13_5 bounds13_4 (827/1000) (97929993639681/100000000000000) (1026171387/1000000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_4_1 : (band13_4_1).valid 13 9 bounds13_5 bounds13_4 (827/1000) (97929993639681/100000000000000) (1026171387/1000000000) (7/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_4_2 : (band13_4_2).valid 13 9 bounds13_5 bounds13_4 (827/1000) (97929993639681/100000000000000) (1026171387/1000000000) (113/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_4_3 : (band13_4_3).valid 13 9 bounds13_5 bounds13_4 (827/1000) (97929993639681/100000000000000) (1026171387/1000000000) (57/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_4_4 : (band13_4_4).valid 13 9 bounds13_5 bounds13_4 (827/1000) (97929993639681/100000000000000) (1026171387/1000000000) (115/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_4_5 : (band13_4_5).valid 13 9 bounds13_5 bounds13_4 (827/1000) (97929993639681/100000000000000) (1026171387/1000000000) (59/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked13_4 : (step13_4).valid 13 bounds13_5 (827/1000) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step13_4, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell13_4_0, cell13_4_1, cell13_4_2, cell13_4_3, cell13_4_4, cell13_4_5, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_3_0 : (band13_3_0).valid 13 10 bounds13_4 bounds13_3 (827/1000) (197371478102009/100000000000000) (523596541/500000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_3_1 : (band13_3_1).valid 13 10 bounds13_4 bounds13_3 (827/1000) (197371478102009/100000000000000) (523596541/500000000) (83/128) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked13_3 : (step13_3).valid 13 bounds13_4 (827/1000) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step13_3, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell13_3_0, cell13_3_1, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_2_0 : (band13_2_0).valid 13 11 bounds13_3 bounds13_2 (827/1000) (51867037741667/10000000000000) (138832971/125000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell13_2_1 : (band13_2_1).valid 13 11 bounds13_3 bounds13_2 (827/1000) (51867037741667/10000000000000) (138832971/125000000) (21/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked13_2 : (step13_2).valid 13 bounds13_3 (827/1000) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step13_2, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell13_2_0, cell13_2_1, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def steps13 : List ConditionalDescentStep := [step13_8, step13_7, step13_6, step13_5, step13_4, step13_3, step13_2]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked13 : row13.valid 13 ∧ conditionalDescentCovers (827/1000) row13 13 #[] steps13=true := by
  refine ⟨by decide +kernel, ?_⟩
  simp only [steps13, conditionalDescentCovers, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨checked13_8, checked13_7, checked13_6, checked13_5, checked13_4, checked13_3, checked13_2, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_7_0 : (band12_7_0).valid 12 5 #[] bounds12_7 (43/50) (15250895800219/100000000000000) (1008442061/1000000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_7_1 : (band12_7_1).valid 12 5 #[] bounds12_7 (43/50) (15250895800219/100000000000000) (1008442061/1000000000) (25/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_7_2 : (band12_7_2).valid 12 5 #[] bounds12_7 (43/50) (15250895800219/100000000000000) (1008442061/1000000000) (51/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_7_3 : (band12_7_3).valid 12 5 #[] bounds12_7 (43/50) (15250895800219/100000000000000) (1008442061/1000000000) (13/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_7_4 : (band12_7_4).valid 12 5 #[] bounds12_7 (43/50) (15250895800219/100000000000000) (1008442061/1000000000) (53/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_7_5 : (band12_7_5).valid 12 5 #[] bounds12_7 (43/50) (15250895800219/100000000000000) (1008442061/1000000000) (55/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_7_6 : (band12_7_6).valid 12 5 #[] bounds12_7 (43/50) (15250895800219/100000000000000) (1008442061/1000000000) (57/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_7_7 : (band12_7_7).valid 12 5 #[] bounds12_7 (43/50) (15250895800219/100000000000000) (1008442061/1000000000) (15/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_7_8 : (band12_7_8).valid 12 5 #[] bounds12_7 (43/50) (15250895800219/100000000000000) (1008442061/1000000000) (31/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_7_9 : (band12_7_9).valid 12 5 #[] bounds12_7 (43/50) (15250895800219/100000000000000) (1008442061/1000000000) (63/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked12_7 : (step12_7).valid 12 #[] (43/50) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step12_7, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell12_7_0, cell12_7_1, cell12_7_2, cell12_7_3, cell12_7_4, cell12_7_5, cell12_7_6, cell12_7_7, cell12_7_8, cell12_7_9, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_0 : (band12_6_0).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_1 : (band12_6_1).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (35/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_2 : (band12_6_2).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (9/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_3 : (band12_6_3).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (37/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_4 : (band12_6_4).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (19/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_5 : (band12_6_5).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (39/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_6 : (band12_6_6).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (5/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_7 : (band12_6_7).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (41/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_8 : (band12_6_8).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (43/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_9 : (band12_6_9).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (11/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_10 : (band12_6_10).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (45/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_11 : (band12_6_11).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (23/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_12 : (band12_6_12).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (47/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_13 : (band12_6_13).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (3/4) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_14 : (band12_6_14).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (49/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_15 : (band12_6_15).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (25/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_16 : (band12_6_16).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (51/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_17 : (band12_6_17).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (13/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_18 : (band12_6_18).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (53/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_19 : (band12_6_19).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (27/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_20 : (band12_6_20).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (55/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_21 : (band12_6_21).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (7/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_22 : (band12_6_22).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (57/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_23 : (band12_6_23).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (29/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_24 : (band12_6_24).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (59/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_25 : (band12_6_25).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (15/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_26 : (band12_6_26).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (61/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_27 : (band12_6_27).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (31/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_6_28 : (band12_6_28).valid 12 6 bounds12_7 bounds12_6 (43/50) (24489300576637/100000000000000) (505757547/500000000) (63/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked12_6 : (step12_6).valid 12 bounds12_7 (43/50) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step12_6, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell12_6_0, cell12_6_1, cell12_6_2, cell12_6_3, cell12_6_4, cell12_6_5, cell12_6_6, cell12_6_7, cell12_6_8, cell12_6_9, cell12_6_10, cell12_6_11, cell12_6_12, cell12_6_13, cell12_6_14, cell12_6_15, cell12_6_16, cell12_6_17, cell12_6_18, cell12_6_19, cell12_6_20, cell12_6_21, cell12_6_22, cell12_6_23, cell12_6_24, cell12_6_25, cell12_6_26, cell12_6_27, cell12_6_28, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_5_0 : (band12_5_0).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_5_1 : (band12_5_1).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (35/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_5_2 : (band12_5_2).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (9/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_5_3 : (band12_5_3).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (37/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_5_4 : (band12_5_4).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (19/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_5_5 : (band12_5_5).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (39/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_5_6 : (band12_5_6).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (5/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_5_7 : (band12_5_7).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (21/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_5_8 : (band12_5_8).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (11/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_5_9 : (band12_5_9).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (47/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_5_10 : (band12_5_10).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (3/4) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_5_11 : (band12_5_11).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (49/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_5_12 : (band12_5_12).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (51/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_5_13 : (band12_5_13).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (27/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_5_14 : (band12_5_14).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (57/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_5_15 : (band12_5_15).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (59/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_5_16 : (band12_5_16).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (15/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_5_17 : (band12_5_17).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (61/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_5_18 : (band12_5_18).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (31/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_5_19 : (band12_5_19).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (63/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked12_5 : (step12_5).valid 12 bounds12_6 (43/50) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step12_5, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell12_5_0, cell12_5_1, cell12_5_2, cell12_5_3, cell12_5_4, cell12_5_5, cell12_5_6, cell12_5_7, cell12_5_8, cell12_5_9, cell12_5_10, cell12_5_11, cell12_5_12, cell12_5_13, cell12_5_14, cell12_5_15, cell12_5_16, cell12_5_17, cell12_5_18, cell12_5_19, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_0 : (band12_4_0).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_1 : (band12_4_1).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (35/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_2 : (band12_4_2).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (9/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_3 : (band12_4_3).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (37/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_4 : (band12_4_4).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (19/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_5 : (band12_4_5).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (39/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_6 : (band12_4_6).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (5/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_7 : (band12_4_7).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (41/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_8 : (band12_4_8).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (21/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_9 : (band12_4_9).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (43/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_10 : (band12_4_10).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (11/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_11 : (band12_4_11).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (45/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_12 : (band12_4_12).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (23/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_13 : (band12_4_13).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (47/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_14 : (band12_4_14).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (3/4) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_15 : (band12_4_15).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (49/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_16 : (band12_4_16).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (25/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_17 : (band12_4_17).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (51/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_18 : (band12_4_18).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (13/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_19 : (band12_4_19).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (53/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_20 : (band12_4_20).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (27/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_21 : (band12_4_21).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (55/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_22 : (band12_4_22).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (7/8) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_23 : (band12_4_23).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (57/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_24 : (band12_4_24).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (29/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_25 : (band12_4_25).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (59/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_26 : (band12_4_26).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (15/16) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_27 : (band12_4_27).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (61/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_28 : (band12_4_28).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (31/32) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_4_29 : (band12_4_29).valid 12 8 bounds12_5 bounds12_4 (43/50) (36353574926109/50000000000000) (1026171387/1000000000) (63/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked12_4 : (step12_4).valid 12 bounds12_5 (43/50) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step12_4, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell12_4_0, cell12_4_1, cell12_4_2, cell12_4_3, cell12_4_4, cell12_4_5, cell12_4_6, cell12_4_7, cell12_4_8, cell12_4_9, cell12_4_10, cell12_4_11, cell12_4_12, cell12_4_13, cell12_4_14, cell12_4_15, cell12_4_16, cell12_4_17, cell12_4_18, cell12_4_19, cell12_4_20, cell12_4_21, cell12_4_22, cell12_4_23, cell12_4_24, cell12_4_25, cell12_4_26, cell12_4_27, cell12_4_28, cell12_4_29, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_3_0 : (band12_3_0).valid 12 9 bounds12_4 bounds12_3 (43/50) (147336590181147/100000000000000) (523596541/500000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_3_1 : (band12_3_1).valid 12 9 bounds12_4 bounds12_3 (43/50) (147336590181147/100000000000000) (523596541/500000000) (49/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked12_3 : (step12_3).valid 12 bounds12_4 (43/50) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step12_3, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell12_3_0, cell12_3_1, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_2_0 : (band12_2_0).valid 12 10 bounds12_3 bounds12_2 (43/50) (77905672144937/20000000000000) (138832971/125000000) (0) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell12_2_1 : (band12_2_1).valid 12 10 bounds12_3 bounds12_2 (43/50) (77905672144937/20000000000000) (138832971/125000000) (27/64) := by
  decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked12_2 : (step12_2).valid 12 bounds12_3 (43/50) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step12_2, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell12_2_0, cell12_2_1, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
section
namespace EHP.Certificates.ConditionalDescent
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def steps12 : List ConditionalDescentStep := [step12_7, step12_6, step12_5, step12_4, step12_3, step12_2]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked12 : row12.valid 12 ∧ conditionalDescentCovers (43/50) row12 12 #[] steps12=true := by
  refine ⟨by decide +kernel, ?_⟩
  simp only [steps12, conditionalDescentCovers, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨checked12_7, checked12_6, checked12_5, checked12_4, checked12_3, checked12_2, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
