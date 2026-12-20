import Conjectures.Erdos.P114.M2781
section
namespace EHP.Certificates.PairedFirstDerivative
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_0_from0 : ∀ j : Fin 4, 8836 ≤ area6 0 (0+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_0_from4 : ∀ j : Fin 4, 8836 ≤ area6 0 (4+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_0_from8 : ∀ j : Fin 4, 8836 ≤ area6 0 (8+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_0_from12 : ∀ j : Fin 4, 8836 ≤ area6 0 (12+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_0_from16 : ∀ j : Fin 4, 8836 ≤ area6 0 (16+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_0_from20 : ∀ j : Fin 4, 8836 ≤ area6 0 (20+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_0_from24 : ∀ j : Fin 4, 8836 ≤ area6 0 (24+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_0_from28 : ∀ j : Fin 4, 8836 ≤ area6 0 (28+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_0_from32 : ∀ j : Fin 4, 8836 ≤ area6 0 (32+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_0_from36 : ∀ j : Fin 4, 8836 ≤ area6 0 (36+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_0_from40 : ∀ j : Fin 4, 8836 ≤ area6 0 (40+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_0_from44 : ∀ j : Fin 4, 8836 ≤ area6 0 (44+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_0_from48 : ∀ j : Fin 4, 8836 ≤ area6 0 (48+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_0_from52 : ∀ j : Fin 4, 8836 ≤ area6 0 (52+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_0_from56 : ∀ j : Fin 4, 8836 ≤ area6 0 (56+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_0_from60 : ∀ j : Fin 4, 8836 ≤ area6 0 (60+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_0_from64 : ∀ j : Fin 4, 8836 ≤ area6 0 (64+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_0_from68 : ∀ j : Fin 4, 8836 ≤ area6 0 (68+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase6_0 : ∀ k : Fin 72, 8836 ≤ area6 0 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area6_0_from0 ⟨0, by decide⟩
  · exact area6_0_from0 ⟨1, by decide⟩
  · exact area6_0_from0 ⟨2, by decide⟩
  · exact area6_0_from0 ⟨3, by decide⟩
  · exact area6_0_from4 ⟨0, by decide⟩
  · exact area6_0_from4 ⟨1, by decide⟩
  · exact area6_0_from4 ⟨2, by decide⟩
  · exact area6_0_from4 ⟨3, by decide⟩
  · exact area6_0_from8 ⟨0, by decide⟩
  · exact area6_0_from8 ⟨1, by decide⟩
  · exact area6_0_from8 ⟨2, by decide⟩
  · exact area6_0_from8 ⟨3, by decide⟩
  · exact area6_0_from12 ⟨0, by decide⟩
  · exact area6_0_from12 ⟨1, by decide⟩
  · exact area6_0_from12 ⟨2, by decide⟩
  · exact area6_0_from12 ⟨3, by decide⟩
  · exact area6_0_from16 ⟨0, by decide⟩
  · exact area6_0_from16 ⟨1, by decide⟩
  · exact area6_0_from16 ⟨2, by decide⟩
  · exact area6_0_from16 ⟨3, by decide⟩
  · exact area6_0_from20 ⟨0, by decide⟩
  · exact area6_0_from20 ⟨1, by decide⟩
  · exact area6_0_from20 ⟨2, by decide⟩
  · exact area6_0_from20 ⟨3, by decide⟩
  · exact area6_0_from24 ⟨0, by decide⟩
  · exact area6_0_from24 ⟨1, by decide⟩
  · exact area6_0_from24 ⟨2, by decide⟩
  · exact area6_0_from24 ⟨3, by decide⟩
  · exact area6_0_from28 ⟨0, by decide⟩
  · exact area6_0_from28 ⟨1, by decide⟩
  · exact area6_0_from28 ⟨2, by decide⟩
  · exact area6_0_from28 ⟨3, by decide⟩
  · exact area6_0_from32 ⟨0, by decide⟩
  · exact area6_0_from32 ⟨1, by decide⟩
  · exact area6_0_from32 ⟨2, by decide⟩
  · exact area6_0_from32 ⟨3, by decide⟩
  · exact area6_0_from36 ⟨0, by decide⟩
  · exact area6_0_from36 ⟨1, by decide⟩
  · exact area6_0_from36 ⟨2, by decide⟩
  · exact area6_0_from36 ⟨3, by decide⟩
  · exact area6_0_from40 ⟨0, by decide⟩
  · exact area6_0_from40 ⟨1, by decide⟩
  · exact area6_0_from40 ⟨2, by decide⟩
  · exact area6_0_from40 ⟨3, by decide⟩
  · exact area6_0_from44 ⟨0, by decide⟩
  · exact area6_0_from44 ⟨1, by decide⟩
  · exact area6_0_from44 ⟨2, by decide⟩
  · exact area6_0_from44 ⟨3, by decide⟩
  · exact area6_0_from48 ⟨0, by decide⟩
  · exact area6_0_from48 ⟨1, by decide⟩
  · exact area6_0_from48 ⟨2, by decide⟩
  · exact area6_0_from48 ⟨3, by decide⟩
  · exact area6_0_from52 ⟨0, by decide⟩
  · exact area6_0_from52 ⟨1, by decide⟩
  · exact area6_0_from52 ⟨2, by decide⟩
  · exact area6_0_from52 ⟨3, by decide⟩
  · exact area6_0_from56 ⟨0, by decide⟩
  · exact area6_0_from56 ⟨1, by decide⟩
  · exact area6_0_from56 ⟨2, by decide⟩
  · exact area6_0_from56 ⟨3, by decide⟩
  · exact area6_0_from60 ⟨0, by decide⟩
  · exact area6_0_from60 ⟨1, by decide⟩
  · exact area6_0_from60 ⟨2, by decide⟩
  · exact area6_0_from60 ⟨3, by decide⟩
  · exact area6_0_from64 ⟨0, by decide⟩
  · exact area6_0_from64 ⟨1, by decide⟩
  · exact area6_0_from64 ⟨2, by decide⟩
  · exact area6_0_from64 ⟨3, by decide⟩
  · exact area6_0_from68 ⟨0, by decide⟩
  · exact area6_0_from68 ⟨1, by decide⟩
  · exact area6_0_from68 ⟨2, by decide⟩
  · exact area6_0_from68 ⟨3, by decide⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_1_from0 : ∀ j : Fin 4, 8836 ≤ area6 1 (0+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_1_from4 : ∀ j : Fin 4, 8836 ≤ area6 1 (4+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_1_from8 : ∀ j : Fin 4, 8836 ≤ area6 1 (8+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_1_from12 : ∀ j : Fin 4, 8836 ≤ area6 1 (12+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_1_from16 : ∀ j : Fin 4, 8836 ≤ area6 1 (16+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_1_from20 : ∀ j : Fin 4, 8836 ≤ area6 1 (20+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_1_from24 : ∀ j : Fin 4, 8836 ≤ area6 1 (24+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_1_from28 : ∀ j : Fin 4, 8836 ≤ area6 1 (28+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_1_from32 : ∀ j : Fin 4, 8836 ≤ area6 1 (32+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_1_from36 : ∀ j : Fin 4, 8836 ≤ area6 1 (36+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_1_from40 : ∀ j : Fin 4, 8836 ≤ area6 1 (40+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_1_from44 : ∀ j : Fin 4, 8836 ≤ area6 1 (44+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_1_from48 : ∀ j : Fin 4, 8836 ≤ area6 1 (48+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_1_from52 : ∀ j : Fin 4, 8836 ≤ area6 1 (52+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_1_from56 : ∀ j : Fin 4, 8836 ≤ area6 1 (56+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_1_from60 : ∀ j : Fin 4, 8836 ≤ area6 1 (60+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_1_from64 : ∀ j : Fin 4, 8836 ≤ area6 1 (64+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_1_from68 : ∀ j : Fin 4, 8836 ≤ area6 1 (68+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase6_1 : ∀ k : Fin 72, 8836 ≤ area6 1 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area6_1_from0 ⟨0, by decide⟩
  · exact area6_1_from0 ⟨1, by decide⟩
  · exact area6_1_from0 ⟨2, by decide⟩
  · exact area6_1_from0 ⟨3, by decide⟩
  · exact area6_1_from4 ⟨0, by decide⟩
  · exact area6_1_from4 ⟨1, by decide⟩
  · exact area6_1_from4 ⟨2, by decide⟩
  · exact area6_1_from4 ⟨3, by decide⟩
  · exact area6_1_from8 ⟨0, by decide⟩
  · exact area6_1_from8 ⟨1, by decide⟩
  · exact area6_1_from8 ⟨2, by decide⟩
  · exact area6_1_from8 ⟨3, by decide⟩
  · exact area6_1_from12 ⟨0, by decide⟩
  · exact area6_1_from12 ⟨1, by decide⟩
  · exact area6_1_from12 ⟨2, by decide⟩
  · exact area6_1_from12 ⟨3, by decide⟩
  · exact area6_1_from16 ⟨0, by decide⟩
  · exact area6_1_from16 ⟨1, by decide⟩
  · exact area6_1_from16 ⟨2, by decide⟩
  · exact area6_1_from16 ⟨3, by decide⟩
  · exact area6_1_from20 ⟨0, by decide⟩
  · exact area6_1_from20 ⟨1, by decide⟩
  · exact area6_1_from20 ⟨2, by decide⟩
  · exact area6_1_from20 ⟨3, by decide⟩
  · exact area6_1_from24 ⟨0, by decide⟩
  · exact area6_1_from24 ⟨1, by decide⟩
  · exact area6_1_from24 ⟨2, by decide⟩
  · exact area6_1_from24 ⟨3, by decide⟩
  · exact area6_1_from28 ⟨0, by decide⟩
  · exact area6_1_from28 ⟨1, by decide⟩
  · exact area6_1_from28 ⟨2, by decide⟩
  · exact area6_1_from28 ⟨3, by decide⟩
  · exact area6_1_from32 ⟨0, by decide⟩
  · exact area6_1_from32 ⟨1, by decide⟩
  · exact area6_1_from32 ⟨2, by decide⟩
  · exact area6_1_from32 ⟨3, by decide⟩
  · exact area6_1_from36 ⟨0, by decide⟩
  · exact area6_1_from36 ⟨1, by decide⟩
  · exact area6_1_from36 ⟨2, by decide⟩
  · exact area6_1_from36 ⟨3, by decide⟩
  · exact area6_1_from40 ⟨0, by decide⟩
  · exact area6_1_from40 ⟨1, by decide⟩
  · exact area6_1_from40 ⟨2, by decide⟩
  · exact area6_1_from40 ⟨3, by decide⟩
  · exact area6_1_from44 ⟨0, by decide⟩
  · exact area6_1_from44 ⟨1, by decide⟩
  · exact area6_1_from44 ⟨2, by decide⟩
  · exact area6_1_from44 ⟨3, by decide⟩
  · exact area6_1_from48 ⟨0, by decide⟩
  · exact area6_1_from48 ⟨1, by decide⟩
  · exact area6_1_from48 ⟨2, by decide⟩
  · exact area6_1_from48 ⟨3, by decide⟩
  · exact area6_1_from52 ⟨0, by decide⟩
  · exact area6_1_from52 ⟨1, by decide⟩
  · exact area6_1_from52 ⟨2, by decide⟩
  · exact area6_1_from52 ⟨3, by decide⟩
  · exact area6_1_from56 ⟨0, by decide⟩
  · exact area6_1_from56 ⟨1, by decide⟩
  · exact area6_1_from56 ⟨2, by decide⟩
  · exact area6_1_from56 ⟨3, by decide⟩
  · exact area6_1_from60 ⟨0, by decide⟩
  · exact area6_1_from60 ⟨1, by decide⟩
  · exact area6_1_from60 ⟨2, by decide⟩
  · exact area6_1_from60 ⟨3, by decide⟩
  · exact area6_1_from64 ⟨0, by decide⟩
  · exact area6_1_from64 ⟨1, by decide⟩
  · exact area6_1_from64 ⟨2, by decide⟩
  · exact area6_1_from64 ⟨3, by decide⟩
  · exact area6_1_from68 ⟨0, by decide⟩
  · exact area6_1_from68 ⟨1, by decide⟩
  · exact area6_1_from68 ⟨2, by decide⟩
  · exact area6_1_from68 ⟨3, by decide⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_2_from0 : ∀ j : Fin 4, 8836 ≤ area6 2 (0+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_2_from4 : ∀ j : Fin 4, 8836 ≤ area6 2 (4+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_2_from8 : ∀ j : Fin 4, 8836 ≤ area6 2 (8+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_2_from12 : ∀ j : Fin 4, 8836 ≤ area6 2 (12+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_2_from16 : ∀ j : Fin 4, 8836 ≤ area6 2 (16+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_2_from20 : ∀ j : Fin 4, 8836 ≤ area6 2 (20+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_2_from24 : ∀ j : Fin 4, 8836 ≤ area6 2 (24+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_2_from28 : ∀ j : Fin 4, 8836 ≤ area6 2 (28+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_2_from32 : ∀ j : Fin 4, 8836 ≤ area6 2 (32+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_2_from36 : ∀ j : Fin 4, 8836 ≤ area6 2 (36+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_2_from40 : ∀ j : Fin 4, 8836 ≤ area6 2 (40+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_2_from44 : ∀ j : Fin 4, 8836 ≤ area6 2 (44+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_2_from48 : ∀ j : Fin 4, 8836 ≤ area6 2 (48+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_2_from52 : ∀ j : Fin 4, 8836 ≤ area6 2 (52+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_2_from56 : ∀ j : Fin 4, 8836 ≤ area6 2 (56+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_2_from60 : ∀ j : Fin 4, 8836 ≤ area6 2 (60+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_2_from64 : ∀ j : Fin 4, 8836 ≤ area6 2 (64+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_2_from68 : ∀ j : Fin 4, 8836 ≤ area6 2 (68+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase6_2 : ∀ k : Fin 72, 8836 ≤ area6 2 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area6_2_from0 ⟨0, by decide⟩
  · exact area6_2_from0 ⟨1, by decide⟩
  · exact area6_2_from0 ⟨2, by decide⟩
  · exact area6_2_from0 ⟨3, by decide⟩
  · exact area6_2_from4 ⟨0, by decide⟩
  · exact area6_2_from4 ⟨1, by decide⟩
  · exact area6_2_from4 ⟨2, by decide⟩
  · exact area6_2_from4 ⟨3, by decide⟩
  · exact area6_2_from8 ⟨0, by decide⟩
  · exact area6_2_from8 ⟨1, by decide⟩
  · exact area6_2_from8 ⟨2, by decide⟩
  · exact area6_2_from8 ⟨3, by decide⟩
  · exact area6_2_from12 ⟨0, by decide⟩
  · exact area6_2_from12 ⟨1, by decide⟩
  · exact area6_2_from12 ⟨2, by decide⟩
  · exact area6_2_from12 ⟨3, by decide⟩
  · exact area6_2_from16 ⟨0, by decide⟩
  · exact area6_2_from16 ⟨1, by decide⟩
  · exact area6_2_from16 ⟨2, by decide⟩
  · exact area6_2_from16 ⟨3, by decide⟩
  · exact area6_2_from20 ⟨0, by decide⟩
  · exact area6_2_from20 ⟨1, by decide⟩
  · exact area6_2_from20 ⟨2, by decide⟩
  · exact area6_2_from20 ⟨3, by decide⟩
  · exact area6_2_from24 ⟨0, by decide⟩
  · exact area6_2_from24 ⟨1, by decide⟩
  · exact area6_2_from24 ⟨2, by decide⟩
  · exact area6_2_from24 ⟨3, by decide⟩
  · exact area6_2_from28 ⟨0, by decide⟩
  · exact area6_2_from28 ⟨1, by decide⟩
  · exact area6_2_from28 ⟨2, by decide⟩
  · exact area6_2_from28 ⟨3, by decide⟩
  · exact area6_2_from32 ⟨0, by decide⟩
  · exact area6_2_from32 ⟨1, by decide⟩
  · exact area6_2_from32 ⟨2, by decide⟩
  · exact area6_2_from32 ⟨3, by decide⟩
  · exact area6_2_from36 ⟨0, by decide⟩
  · exact area6_2_from36 ⟨1, by decide⟩
  · exact area6_2_from36 ⟨2, by decide⟩
  · exact area6_2_from36 ⟨3, by decide⟩
  · exact area6_2_from40 ⟨0, by decide⟩
  · exact area6_2_from40 ⟨1, by decide⟩
  · exact area6_2_from40 ⟨2, by decide⟩
  · exact area6_2_from40 ⟨3, by decide⟩
  · exact area6_2_from44 ⟨0, by decide⟩
  · exact area6_2_from44 ⟨1, by decide⟩
  · exact area6_2_from44 ⟨2, by decide⟩
  · exact area6_2_from44 ⟨3, by decide⟩
  · exact area6_2_from48 ⟨0, by decide⟩
  · exact area6_2_from48 ⟨1, by decide⟩
  · exact area6_2_from48 ⟨2, by decide⟩
  · exact area6_2_from48 ⟨3, by decide⟩
  · exact area6_2_from52 ⟨0, by decide⟩
  · exact area6_2_from52 ⟨1, by decide⟩
  · exact area6_2_from52 ⟨2, by decide⟩
  · exact area6_2_from52 ⟨3, by decide⟩
  · exact area6_2_from56 ⟨0, by decide⟩
  · exact area6_2_from56 ⟨1, by decide⟩
  · exact area6_2_from56 ⟨2, by decide⟩
  · exact area6_2_from56 ⟨3, by decide⟩
  · exact area6_2_from60 ⟨0, by decide⟩
  · exact area6_2_from60 ⟨1, by decide⟩
  · exact area6_2_from60 ⟨2, by decide⟩
  · exact area6_2_from60 ⟨3, by decide⟩
  · exact area6_2_from64 ⟨0, by decide⟩
  · exact area6_2_from64 ⟨1, by decide⟩
  · exact area6_2_from64 ⟨2, by decide⟩
  · exact area6_2_from64 ⟨3, by decide⟩
  · exact area6_2_from68 ⟨0, by decide⟩
  · exact area6_2_from68 ⟨1, by decide⟩
  · exact area6_2_from68 ⟨2, by decide⟩
  · exact area6_2_from68 ⟨3, by decide⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_3_from0 : ∀ j : Fin 4, 8836 ≤ area6 3 (0+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_3_from4 : ∀ j : Fin 4, 8836 ≤ area6 3 (4+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_3_from8 : ∀ j : Fin 4, 8836 ≤ area6 3 (8+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_3_from12 : ∀ j : Fin 4, 8836 ≤ area6 3 (12+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_3_from16 : ∀ j : Fin 4, 8836 ≤ area6 3 (16+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_3_from20 : ∀ j : Fin 4, 8836 ≤ area6 3 (20+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_3_from24 : ∀ j : Fin 4, 8836 ≤ area6 3 (24+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_3_from28 : ∀ j : Fin 4, 8836 ≤ area6 3 (28+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_3_from32 : ∀ j : Fin 4, 8836 ≤ area6 3 (32+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_3_from36 : ∀ j : Fin 4, 8836 ≤ area6 3 (36+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_3_from40 : ∀ j : Fin 4, 8836 ≤ area6 3 (40+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_3_from44 : ∀ j : Fin 4, 8836 ≤ area6 3 (44+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_3_from48 : ∀ j : Fin 4, 8836 ≤ area6 3 (48+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_3_from52 : ∀ j : Fin 4, 8836 ≤ area6 3 (52+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_3_from56 : ∀ j : Fin 4, 8836 ≤ area6 3 (56+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_3_from60 : ∀ j : Fin 4, 8836 ≤ area6 3 (60+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_3_from64 : ∀ j : Fin 4, 8836 ≤ area6 3 (64+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_3_from68 : ∀ j : Fin 4, 8836 ≤ area6 3 (68+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase6_3 : ∀ k : Fin 72, 8836 ≤ area6 3 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area6_3_from0 ⟨0, by decide⟩
  · exact area6_3_from0 ⟨1, by decide⟩
  · exact area6_3_from0 ⟨2, by decide⟩
  · exact area6_3_from0 ⟨3, by decide⟩
  · exact area6_3_from4 ⟨0, by decide⟩
  · exact area6_3_from4 ⟨1, by decide⟩
  · exact area6_3_from4 ⟨2, by decide⟩
  · exact area6_3_from4 ⟨3, by decide⟩
  · exact area6_3_from8 ⟨0, by decide⟩
  · exact area6_3_from8 ⟨1, by decide⟩
  · exact area6_3_from8 ⟨2, by decide⟩
  · exact area6_3_from8 ⟨3, by decide⟩
  · exact area6_3_from12 ⟨0, by decide⟩
  · exact area6_3_from12 ⟨1, by decide⟩
  · exact area6_3_from12 ⟨2, by decide⟩
  · exact area6_3_from12 ⟨3, by decide⟩
  · exact area6_3_from16 ⟨0, by decide⟩
  · exact area6_3_from16 ⟨1, by decide⟩
  · exact area6_3_from16 ⟨2, by decide⟩
  · exact area6_3_from16 ⟨3, by decide⟩
  · exact area6_3_from20 ⟨0, by decide⟩
  · exact area6_3_from20 ⟨1, by decide⟩
  · exact area6_3_from20 ⟨2, by decide⟩
  · exact area6_3_from20 ⟨3, by decide⟩
  · exact area6_3_from24 ⟨0, by decide⟩
  · exact area6_3_from24 ⟨1, by decide⟩
  · exact area6_3_from24 ⟨2, by decide⟩
  · exact area6_3_from24 ⟨3, by decide⟩
  · exact area6_3_from28 ⟨0, by decide⟩
  · exact area6_3_from28 ⟨1, by decide⟩
  · exact area6_3_from28 ⟨2, by decide⟩
  · exact area6_3_from28 ⟨3, by decide⟩
  · exact area6_3_from32 ⟨0, by decide⟩
  · exact area6_3_from32 ⟨1, by decide⟩
  · exact area6_3_from32 ⟨2, by decide⟩
  · exact area6_3_from32 ⟨3, by decide⟩
  · exact area6_3_from36 ⟨0, by decide⟩
  · exact area6_3_from36 ⟨1, by decide⟩
  · exact area6_3_from36 ⟨2, by decide⟩
  · exact area6_3_from36 ⟨3, by decide⟩
  · exact area6_3_from40 ⟨0, by decide⟩
  · exact area6_3_from40 ⟨1, by decide⟩
  · exact area6_3_from40 ⟨2, by decide⟩
  · exact area6_3_from40 ⟨3, by decide⟩
  · exact area6_3_from44 ⟨0, by decide⟩
  · exact area6_3_from44 ⟨1, by decide⟩
  · exact area6_3_from44 ⟨2, by decide⟩
  · exact area6_3_from44 ⟨3, by decide⟩
  · exact area6_3_from48 ⟨0, by decide⟩
  · exact area6_3_from48 ⟨1, by decide⟩
  · exact area6_3_from48 ⟨2, by decide⟩
  · exact area6_3_from48 ⟨3, by decide⟩
  · exact area6_3_from52 ⟨0, by decide⟩
  · exact area6_3_from52 ⟨1, by decide⟩
  · exact area6_3_from52 ⟨2, by decide⟩
  · exact area6_3_from52 ⟨3, by decide⟩
  · exact area6_3_from56 ⟨0, by decide⟩
  · exact area6_3_from56 ⟨1, by decide⟩
  · exact area6_3_from56 ⟨2, by decide⟩
  · exact area6_3_from56 ⟨3, by decide⟩
  · exact area6_3_from60 ⟨0, by decide⟩
  · exact area6_3_from60 ⟨1, by decide⟩
  · exact area6_3_from60 ⟨2, by decide⟩
  · exact area6_3_from60 ⟨3, by decide⟩
  · exact area6_3_from64 ⟨0, by decide⟩
  · exact area6_3_from64 ⟨1, by decide⟩
  · exact area6_3_from64 ⟨2, by decide⟩
  · exact area6_3_from64 ⟨3, by decide⟩
  · exact area6_3_from68 ⟨0, by decide⟩
  · exact area6_3_from68 ⟨1, by decide⟩
  · exact area6_3_from68 ⟨2, by decide⟩
  · exact area6_3_from68 ⟨3, by decide⟩
end EHP.Certificates.PairedFirstDerivative
end
section
namespace EHP.Certificates.PairedFirstDerivative
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_4_from0 : ∀ j : Fin 4, 8836 ≤ area6 4 (0+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_4_from4 : ∀ j : Fin 4, 8836 ≤ area6 4 (4+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_4_from8 : ∀ j : Fin 4, 8836 ≤ area6 4 (8+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_4_from12 : ∀ j : Fin 4, 8836 ≤ area6 4 (12+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_4_from16 : ∀ j : Fin 4, 8836 ≤ area6 4 (16+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_4_from20 : ∀ j : Fin 4, 8836 ≤ area6 4 (20+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_4_from24 : ∀ j : Fin 4, 8836 ≤ area6 4 (24+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_4_from28 : ∀ j : Fin 4, 8836 ≤ area6 4 (28+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_4_from32 : ∀ j : Fin 4, 8836 ≤ area6 4 (32+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_4_from36 : ∀ j : Fin 4, 8836 ≤ area6 4 (36+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_4_from40 : ∀ j : Fin 4, 8836 ≤ area6 4 (40+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_4_from44 : ∀ j : Fin 4, 8836 ≤ area6 4 (44+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_4_from48 : ∀ j : Fin 4, 8836 ≤ area6 4 (48+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_4_from52 : ∀ j : Fin 4, 8836 ≤ area6 4 (52+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_4_from56 : ∀ j : Fin 4, 8836 ≤ area6 4 (56+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_4_from60 : ∀ j : Fin 4, 8836 ≤ area6 4 (60+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_4_from64 : ∀ j : Fin 4, 8836 ≤ area6 4 (64+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_4_from68 : ∀ j : Fin 4, 8836 ≤ area6 4 (68+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase6_4 : ∀ k : Fin 72, 8836 ≤ area6 4 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area6_4_from0 ⟨0, by decide⟩
  · exact area6_4_from0 ⟨1, by decide⟩
  · exact area6_4_from0 ⟨2, by decide⟩
  · exact area6_4_from0 ⟨3, by decide⟩
  · exact area6_4_from4 ⟨0, by decide⟩
  · exact area6_4_from4 ⟨1, by decide⟩
  · exact area6_4_from4 ⟨2, by decide⟩
  · exact area6_4_from4 ⟨3, by decide⟩
  · exact area6_4_from8 ⟨0, by decide⟩
  · exact area6_4_from8 ⟨1, by decide⟩
  · exact area6_4_from8 ⟨2, by decide⟩
  · exact area6_4_from8 ⟨3, by decide⟩
  · exact area6_4_from12 ⟨0, by decide⟩
  · exact area6_4_from12 ⟨1, by decide⟩
  · exact area6_4_from12 ⟨2, by decide⟩
  · exact area6_4_from12 ⟨3, by decide⟩
  · exact area6_4_from16 ⟨0, by decide⟩
  · exact area6_4_from16 ⟨1, by decide⟩
  · exact area6_4_from16 ⟨2, by decide⟩
  · exact area6_4_from16 ⟨3, by decide⟩
  · exact area6_4_from20 ⟨0, by decide⟩
  · exact area6_4_from20 ⟨1, by decide⟩
  · exact area6_4_from20 ⟨2, by decide⟩
  · exact area6_4_from20 ⟨3, by decide⟩
  · exact area6_4_from24 ⟨0, by decide⟩
  · exact area6_4_from24 ⟨1, by decide⟩
  · exact area6_4_from24 ⟨2, by decide⟩
  · exact area6_4_from24 ⟨3, by decide⟩
  · exact area6_4_from28 ⟨0, by decide⟩
  · exact area6_4_from28 ⟨1, by decide⟩
  · exact area6_4_from28 ⟨2, by decide⟩
  · exact area6_4_from28 ⟨3, by decide⟩
  · exact area6_4_from32 ⟨0, by decide⟩
  · exact area6_4_from32 ⟨1, by decide⟩
  · exact area6_4_from32 ⟨2, by decide⟩
  · exact area6_4_from32 ⟨3, by decide⟩
  · exact area6_4_from36 ⟨0, by decide⟩
  · exact area6_4_from36 ⟨1, by decide⟩
  · exact area6_4_from36 ⟨2, by decide⟩
  · exact area6_4_from36 ⟨3, by decide⟩
  · exact area6_4_from40 ⟨0, by decide⟩
  · exact area6_4_from40 ⟨1, by decide⟩
  · exact area6_4_from40 ⟨2, by decide⟩
  · exact area6_4_from40 ⟨3, by decide⟩
  · exact area6_4_from44 ⟨0, by decide⟩
  · exact area6_4_from44 ⟨1, by decide⟩
  · exact area6_4_from44 ⟨2, by decide⟩
  · exact area6_4_from44 ⟨3, by decide⟩
  · exact area6_4_from48 ⟨0, by decide⟩
  · exact area6_4_from48 ⟨1, by decide⟩
  · exact area6_4_from48 ⟨2, by decide⟩
  · exact area6_4_from48 ⟨3, by decide⟩
  · exact area6_4_from52 ⟨0, by decide⟩
  · exact area6_4_from52 ⟨1, by decide⟩
  · exact area6_4_from52 ⟨2, by decide⟩
  · exact area6_4_from52 ⟨3, by decide⟩
  · exact area6_4_from56 ⟨0, by decide⟩
  · exact area6_4_from56 ⟨1, by decide⟩
  · exact area6_4_from56 ⟨2, by decide⟩
  · exact area6_4_from56 ⟨3, by decide⟩
  · exact area6_4_from60 ⟨0, by decide⟩
  · exact area6_4_from60 ⟨1, by decide⟩
  · exact area6_4_from60 ⟨2, by decide⟩
  · exact area6_4_from60 ⟨3, by decide⟩
  · exact area6_4_from64 ⟨0, by decide⟩
  · exact area6_4_from64 ⟨1, by decide⟩
  · exact area6_4_from64 ⟨2, by decide⟩
  · exact area6_4_from64 ⟨3, by decide⟩
  · exact area6_4_from68 ⟨0, by decide⟩
  · exact area6_4_from68 ⟨1, by decide⟩
  · exact area6_4_from68 ⟨2, by decide⟩
  · exact area6_4_from68 ⟨3, by decide⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_5_from0 : ∀ j : Fin 4, 8836 ≤ area6 5 (0+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_5_from4 : ∀ j : Fin 4, 8836 ≤ area6 5 (4+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_5_from8 : ∀ j : Fin 4, 8836 ≤ area6 5 (8+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_5_from12 : ∀ j : Fin 4, 8836 ≤ area6 5 (12+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_5_from16 : ∀ j : Fin 4, 8836 ≤ area6 5 (16+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_5_from20 : ∀ j : Fin 4, 8836 ≤ area6 5 (20+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_5_from24 : ∀ j : Fin 4, 8836 ≤ area6 5 (24+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_5_from28 : ∀ j : Fin 4, 8836 ≤ area6 5 (28+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_5_from32 : ∀ j : Fin 4, 8836 ≤ area6 5 (32+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_5_from36 : ∀ j : Fin 4, 8836 ≤ area6 5 (36+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_5_from40 : ∀ j : Fin 4, 8836 ≤ area6 5 (40+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_5_from44 : ∀ j : Fin 4, 8836 ≤ area6 5 (44+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_5_from48 : ∀ j : Fin 4, 8836 ≤ area6 5 (48+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_5_from52 : ∀ j : Fin 4, 8836 ≤ area6 5 (52+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_5_from56 : ∀ j : Fin 4, 8836 ≤ area6 5 (56+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_5_from60 : ∀ j : Fin 4, 8836 ≤ area6 5 (60+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_5_from64 : ∀ j : Fin 4, 8836 ≤ area6 5 (64+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_5_from68 : ∀ j : Fin 4, 8836 ≤ area6 5 (68+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase6_5 : ∀ k : Fin 72, 8836 ≤ area6 5 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area6_5_from0 ⟨0, by decide⟩
  · exact area6_5_from0 ⟨1, by decide⟩
  · exact area6_5_from0 ⟨2, by decide⟩
  · exact area6_5_from0 ⟨3, by decide⟩
  · exact area6_5_from4 ⟨0, by decide⟩
  · exact area6_5_from4 ⟨1, by decide⟩
  · exact area6_5_from4 ⟨2, by decide⟩
  · exact area6_5_from4 ⟨3, by decide⟩
  · exact area6_5_from8 ⟨0, by decide⟩
  · exact area6_5_from8 ⟨1, by decide⟩
  · exact area6_5_from8 ⟨2, by decide⟩
  · exact area6_5_from8 ⟨3, by decide⟩
  · exact area6_5_from12 ⟨0, by decide⟩
  · exact area6_5_from12 ⟨1, by decide⟩
  · exact area6_5_from12 ⟨2, by decide⟩
  · exact area6_5_from12 ⟨3, by decide⟩
  · exact area6_5_from16 ⟨0, by decide⟩
  · exact area6_5_from16 ⟨1, by decide⟩
  · exact area6_5_from16 ⟨2, by decide⟩
  · exact area6_5_from16 ⟨3, by decide⟩
  · exact area6_5_from20 ⟨0, by decide⟩
  · exact area6_5_from20 ⟨1, by decide⟩
  · exact area6_5_from20 ⟨2, by decide⟩
  · exact area6_5_from20 ⟨3, by decide⟩
  · exact area6_5_from24 ⟨0, by decide⟩
  · exact area6_5_from24 ⟨1, by decide⟩
  · exact area6_5_from24 ⟨2, by decide⟩
  · exact area6_5_from24 ⟨3, by decide⟩
  · exact area6_5_from28 ⟨0, by decide⟩
  · exact area6_5_from28 ⟨1, by decide⟩
  · exact area6_5_from28 ⟨2, by decide⟩
  · exact area6_5_from28 ⟨3, by decide⟩
  · exact area6_5_from32 ⟨0, by decide⟩
  · exact area6_5_from32 ⟨1, by decide⟩
  · exact area6_5_from32 ⟨2, by decide⟩
  · exact area6_5_from32 ⟨3, by decide⟩
  · exact area6_5_from36 ⟨0, by decide⟩
  · exact area6_5_from36 ⟨1, by decide⟩
  · exact area6_5_from36 ⟨2, by decide⟩
  · exact area6_5_from36 ⟨3, by decide⟩
  · exact area6_5_from40 ⟨0, by decide⟩
  · exact area6_5_from40 ⟨1, by decide⟩
  · exact area6_5_from40 ⟨2, by decide⟩
  · exact area6_5_from40 ⟨3, by decide⟩
  · exact area6_5_from44 ⟨0, by decide⟩
  · exact area6_5_from44 ⟨1, by decide⟩
  · exact area6_5_from44 ⟨2, by decide⟩
  · exact area6_5_from44 ⟨3, by decide⟩
  · exact area6_5_from48 ⟨0, by decide⟩
  · exact area6_5_from48 ⟨1, by decide⟩
  · exact area6_5_from48 ⟨2, by decide⟩
  · exact area6_5_from48 ⟨3, by decide⟩
  · exact area6_5_from52 ⟨0, by decide⟩
  · exact area6_5_from52 ⟨1, by decide⟩
  · exact area6_5_from52 ⟨2, by decide⟩
  · exact area6_5_from52 ⟨3, by decide⟩
  · exact area6_5_from56 ⟨0, by decide⟩
  · exact area6_5_from56 ⟨1, by decide⟩
  · exact area6_5_from56 ⟨2, by decide⟩
  · exact area6_5_from56 ⟨3, by decide⟩
  · exact area6_5_from60 ⟨0, by decide⟩
  · exact area6_5_from60 ⟨1, by decide⟩
  · exact area6_5_from60 ⟨2, by decide⟩
  · exact area6_5_from60 ⟨3, by decide⟩
  · exact area6_5_from64 ⟨0, by decide⟩
  · exact area6_5_from64 ⟨1, by decide⟩
  · exact area6_5_from64 ⟨2, by decide⟩
  · exact area6_5_from64 ⟨3, by decide⟩
  · exact area6_5_from68 ⟨0, by decide⟩
  · exact area6_5_from68 ⟨1, by decide⟩
  · exact area6_5_from68 ⟨2, by decide⟩
  · exact area6_5_from68 ⟨3, by decide⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_6_from0 : ∀ j : Fin 4, 8836 ≤ area6 6 (0+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_6_from4 : ∀ j : Fin 4, 8836 ≤ area6 6 (4+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_6_from8 : ∀ j : Fin 4, 8836 ≤ area6 6 (8+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_6_from12 : ∀ j : Fin 4, 8836 ≤ area6 6 (12+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_6_from16 : ∀ j : Fin 4, 8836 ≤ area6 6 (16+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_6_from20 : ∀ j : Fin 4, 8836 ≤ area6 6 (20+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_6_from24 : ∀ j : Fin 4, 8836 ≤ area6 6 (24+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_6_from28 : ∀ j : Fin 4, 8836 ≤ area6 6 (28+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_6_from32 : ∀ j : Fin 4, 8836 ≤ area6 6 (32+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_6_from36 : ∀ j : Fin 4, 8836 ≤ area6 6 (36+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_6_from40 : ∀ j : Fin 4, 8836 ≤ area6 6 (40+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_6_from44 : ∀ j : Fin 4, 8836 ≤ area6 6 (44+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_6_from48 : ∀ j : Fin 4, 8836 ≤ area6 6 (48+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_6_from52 : ∀ j : Fin 4, 8836 ≤ area6 6 (52+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_6_from56 : ∀ j : Fin 4, 8836 ≤ area6 6 (56+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_6_from60 : ∀ j : Fin 4, 8836 ≤ area6 6 (60+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_6_from64 : ∀ j : Fin 4, 8836 ≤ area6 6 (64+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_6_from68 : ∀ j : Fin 4, 8836 ≤ area6 6 (68+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase6_6 : ∀ k : Fin 72, 8836 ≤ area6 6 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area6_6_from0 ⟨0, by decide⟩
  · exact area6_6_from0 ⟨1, by decide⟩
  · exact area6_6_from0 ⟨2, by decide⟩
  · exact area6_6_from0 ⟨3, by decide⟩
  · exact area6_6_from4 ⟨0, by decide⟩
  · exact area6_6_from4 ⟨1, by decide⟩
  · exact area6_6_from4 ⟨2, by decide⟩
  · exact area6_6_from4 ⟨3, by decide⟩
  · exact area6_6_from8 ⟨0, by decide⟩
  · exact area6_6_from8 ⟨1, by decide⟩
  · exact area6_6_from8 ⟨2, by decide⟩
  · exact area6_6_from8 ⟨3, by decide⟩
  · exact area6_6_from12 ⟨0, by decide⟩
  · exact area6_6_from12 ⟨1, by decide⟩
  · exact area6_6_from12 ⟨2, by decide⟩
  · exact area6_6_from12 ⟨3, by decide⟩
  · exact area6_6_from16 ⟨0, by decide⟩
  · exact area6_6_from16 ⟨1, by decide⟩
  · exact area6_6_from16 ⟨2, by decide⟩
  · exact area6_6_from16 ⟨3, by decide⟩
  · exact area6_6_from20 ⟨0, by decide⟩
  · exact area6_6_from20 ⟨1, by decide⟩
  · exact area6_6_from20 ⟨2, by decide⟩
  · exact area6_6_from20 ⟨3, by decide⟩
  · exact area6_6_from24 ⟨0, by decide⟩
  · exact area6_6_from24 ⟨1, by decide⟩
  · exact area6_6_from24 ⟨2, by decide⟩
  · exact area6_6_from24 ⟨3, by decide⟩
  · exact area6_6_from28 ⟨0, by decide⟩
  · exact area6_6_from28 ⟨1, by decide⟩
  · exact area6_6_from28 ⟨2, by decide⟩
  · exact area6_6_from28 ⟨3, by decide⟩
  · exact area6_6_from32 ⟨0, by decide⟩
  · exact area6_6_from32 ⟨1, by decide⟩
  · exact area6_6_from32 ⟨2, by decide⟩
  · exact area6_6_from32 ⟨3, by decide⟩
  · exact area6_6_from36 ⟨0, by decide⟩
  · exact area6_6_from36 ⟨1, by decide⟩
  · exact area6_6_from36 ⟨2, by decide⟩
  · exact area6_6_from36 ⟨3, by decide⟩
  · exact area6_6_from40 ⟨0, by decide⟩
  · exact area6_6_from40 ⟨1, by decide⟩
  · exact area6_6_from40 ⟨2, by decide⟩
  · exact area6_6_from40 ⟨3, by decide⟩
  · exact area6_6_from44 ⟨0, by decide⟩
  · exact area6_6_from44 ⟨1, by decide⟩
  · exact area6_6_from44 ⟨2, by decide⟩
  · exact area6_6_from44 ⟨3, by decide⟩
  · exact area6_6_from48 ⟨0, by decide⟩
  · exact area6_6_from48 ⟨1, by decide⟩
  · exact area6_6_from48 ⟨2, by decide⟩
  · exact area6_6_from48 ⟨3, by decide⟩
  · exact area6_6_from52 ⟨0, by decide⟩
  · exact area6_6_from52 ⟨1, by decide⟩
  · exact area6_6_from52 ⟨2, by decide⟩
  · exact area6_6_from52 ⟨3, by decide⟩
  · exact area6_6_from56 ⟨0, by decide⟩
  · exact area6_6_from56 ⟨1, by decide⟩
  · exact area6_6_from56 ⟨2, by decide⟩
  · exact area6_6_from56 ⟨3, by decide⟩
  · exact area6_6_from60 ⟨0, by decide⟩
  · exact area6_6_from60 ⟨1, by decide⟩
  · exact area6_6_from60 ⟨2, by decide⟩
  · exact area6_6_from60 ⟨3, by decide⟩
  · exact area6_6_from64 ⟨0, by decide⟩
  · exact area6_6_from64 ⟨1, by decide⟩
  · exact area6_6_from64 ⟨2, by decide⟩
  · exact area6_6_from64 ⟨3, by decide⟩
  · exact area6_6_from68 ⟨0, by decide⟩
  · exact area6_6_from68 ⟨1, by decide⟩
  · exact area6_6_from68 ⟨2, by decide⟩
  · exact area6_6_from68 ⟨3, by decide⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_7_from0 : ∀ j : Fin 4, 8836 ≤ area6 7 (0+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_7_from4 : ∀ j : Fin 4, 8836 ≤ area6 7 (4+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_7_from8 : ∀ j : Fin 4, 8836 ≤ area6 7 (8+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_7_from12 : ∀ j : Fin 4, 8836 ≤ area6 7 (12+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_7_from16 : ∀ j : Fin 4, 8836 ≤ area6 7 (16+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_7_from20 : ∀ j : Fin 4, 8836 ≤ area6 7 (20+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_7_from24 : ∀ j : Fin 4, 8836 ≤ area6 7 (24+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_7_from28 : ∀ j : Fin 4, 8836 ≤ area6 7 (28+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_7_from32 : ∀ j : Fin 4, 8836 ≤ area6 7 (32+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_7_from36 : ∀ j : Fin 4, 8836 ≤ area6 7 (36+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_7_from40 : ∀ j : Fin 4, 8836 ≤ area6 7 (40+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_7_from44 : ∀ j : Fin 4, 8836 ≤ area6 7 (44+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_7_from48 : ∀ j : Fin 4, 8836 ≤ area6 7 (48+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_7_from52 : ∀ j : Fin 4, 8836 ≤ area6 7 (52+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_7_from56 : ∀ j : Fin 4, 8836 ≤ area6 7 (56+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_7_from60 : ∀ j : Fin 4, 8836 ≤ area6 7 (60+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_7_from64 : ∀ j : Fin 4, 8836 ≤ area6 7 (64+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_7_from68 : ∀ j : Fin 4, 8836 ≤ area6 7 (68+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase6_7 : ∀ k : Fin 72, 8836 ≤ area6 7 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area6_7_from0 ⟨0, by decide⟩
  · exact area6_7_from0 ⟨1, by decide⟩
  · exact area6_7_from0 ⟨2, by decide⟩
  · exact area6_7_from0 ⟨3, by decide⟩
  · exact area6_7_from4 ⟨0, by decide⟩
  · exact area6_7_from4 ⟨1, by decide⟩
  · exact area6_7_from4 ⟨2, by decide⟩
  · exact area6_7_from4 ⟨3, by decide⟩
  · exact area6_7_from8 ⟨0, by decide⟩
  · exact area6_7_from8 ⟨1, by decide⟩
  · exact area6_7_from8 ⟨2, by decide⟩
  · exact area6_7_from8 ⟨3, by decide⟩
  · exact area6_7_from12 ⟨0, by decide⟩
  · exact area6_7_from12 ⟨1, by decide⟩
  · exact area6_7_from12 ⟨2, by decide⟩
  · exact area6_7_from12 ⟨3, by decide⟩
  · exact area6_7_from16 ⟨0, by decide⟩
  · exact area6_7_from16 ⟨1, by decide⟩
  · exact area6_7_from16 ⟨2, by decide⟩
  · exact area6_7_from16 ⟨3, by decide⟩
  · exact area6_7_from20 ⟨0, by decide⟩
  · exact area6_7_from20 ⟨1, by decide⟩
  · exact area6_7_from20 ⟨2, by decide⟩
  · exact area6_7_from20 ⟨3, by decide⟩
  · exact area6_7_from24 ⟨0, by decide⟩
  · exact area6_7_from24 ⟨1, by decide⟩
  · exact area6_7_from24 ⟨2, by decide⟩
  · exact area6_7_from24 ⟨3, by decide⟩
  · exact area6_7_from28 ⟨0, by decide⟩
  · exact area6_7_from28 ⟨1, by decide⟩
  · exact area6_7_from28 ⟨2, by decide⟩
  · exact area6_7_from28 ⟨3, by decide⟩
  · exact area6_7_from32 ⟨0, by decide⟩
  · exact area6_7_from32 ⟨1, by decide⟩
  · exact area6_7_from32 ⟨2, by decide⟩
  · exact area6_7_from32 ⟨3, by decide⟩
  · exact area6_7_from36 ⟨0, by decide⟩
  · exact area6_7_from36 ⟨1, by decide⟩
  · exact area6_7_from36 ⟨2, by decide⟩
  · exact area6_7_from36 ⟨3, by decide⟩
  · exact area6_7_from40 ⟨0, by decide⟩
  · exact area6_7_from40 ⟨1, by decide⟩
  · exact area6_7_from40 ⟨2, by decide⟩
  · exact area6_7_from40 ⟨3, by decide⟩
  · exact area6_7_from44 ⟨0, by decide⟩
  · exact area6_7_from44 ⟨1, by decide⟩
  · exact area6_7_from44 ⟨2, by decide⟩
  · exact area6_7_from44 ⟨3, by decide⟩
  · exact area6_7_from48 ⟨0, by decide⟩
  · exact area6_7_from48 ⟨1, by decide⟩
  · exact area6_7_from48 ⟨2, by decide⟩
  · exact area6_7_from48 ⟨3, by decide⟩
  · exact area6_7_from52 ⟨0, by decide⟩
  · exact area6_7_from52 ⟨1, by decide⟩
  · exact area6_7_from52 ⟨2, by decide⟩
  · exact area6_7_from52 ⟨3, by decide⟩
  · exact area6_7_from56 ⟨0, by decide⟩
  · exact area6_7_from56 ⟨1, by decide⟩
  · exact area6_7_from56 ⟨2, by decide⟩
  · exact area6_7_from56 ⟨3, by decide⟩
  · exact area6_7_from60 ⟨0, by decide⟩
  · exact area6_7_from60 ⟨1, by decide⟩
  · exact area6_7_from60 ⟨2, by decide⟩
  · exact area6_7_from60 ⟨3, by decide⟩
  · exact area6_7_from64 ⟨0, by decide⟩
  · exact area6_7_from64 ⟨1, by decide⟩
  · exact area6_7_from64 ⟨2, by decide⟩
  · exact area6_7_from64 ⟨3, by decide⟩
  · exact area6_7_from68 ⟨0, by decide⟩
  · exact area6_7_from68 ⟨1, by decide⟩
  · exact area6_7_from68 ⟨2, by decide⟩
  · exact area6_7_from68 ⟨3, by decide⟩
end EHP.Certificates.PairedFirstDerivative
end
section
namespace EHP.Certificates.PairedFirstDerivative
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_8_from0 : ∀ j : Fin 4, 8836 ≤ area6 8 (0+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_8_from4 : ∀ j : Fin 4, 8836 ≤ area6 8 (4+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_8_from8 : ∀ j : Fin 4, 8836 ≤ area6 8 (8+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_8_from12 : ∀ j : Fin 4, 8836 ≤ area6 8 (12+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_8_from16 : ∀ j : Fin 4, 8836 ≤ area6 8 (16+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_8_from20 : ∀ j : Fin 4, 8836 ≤ area6 8 (20+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_8_from24 : ∀ j : Fin 4, 8836 ≤ area6 8 (24+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_8_from28 : ∀ j : Fin 4, 8836 ≤ area6 8 (28+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_8_from32 : ∀ j : Fin 4, 8836 ≤ area6 8 (32+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_8_from36 : ∀ j : Fin 4, 8836 ≤ area6 8 (36+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_8_from40 : ∀ j : Fin 4, 8836 ≤ area6 8 (40+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_8_from44 : ∀ j : Fin 4, 8836 ≤ area6 8 (44+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_8_from48 : ∀ j : Fin 4, 8836 ≤ area6 8 (48+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_8_from52 : ∀ j : Fin 4, 8836 ≤ area6 8 (52+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_8_from56 : ∀ j : Fin 4, 8836 ≤ area6 8 (56+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_8_from60 : ∀ j : Fin 4, 8836 ≤ area6 8 (60+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_8_from64 : ∀ j : Fin 4, 8836 ≤ area6 8 (64+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_8_from68 : ∀ j : Fin 4, 8836 ≤ area6 8 (68+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase6_8 : ∀ k : Fin 72, 8836 ≤ area6 8 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area6_8_from0 ⟨0, by decide⟩
  · exact area6_8_from0 ⟨1, by decide⟩
  · exact area6_8_from0 ⟨2, by decide⟩
  · exact area6_8_from0 ⟨3, by decide⟩
  · exact area6_8_from4 ⟨0, by decide⟩
  · exact area6_8_from4 ⟨1, by decide⟩
  · exact area6_8_from4 ⟨2, by decide⟩
  · exact area6_8_from4 ⟨3, by decide⟩
  · exact area6_8_from8 ⟨0, by decide⟩
  · exact area6_8_from8 ⟨1, by decide⟩
  · exact area6_8_from8 ⟨2, by decide⟩
  · exact area6_8_from8 ⟨3, by decide⟩
  · exact area6_8_from12 ⟨0, by decide⟩
  · exact area6_8_from12 ⟨1, by decide⟩
  · exact area6_8_from12 ⟨2, by decide⟩
  · exact area6_8_from12 ⟨3, by decide⟩
  · exact area6_8_from16 ⟨0, by decide⟩
  · exact area6_8_from16 ⟨1, by decide⟩
  · exact area6_8_from16 ⟨2, by decide⟩
  · exact area6_8_from16 ⟨3, by decide⟩
  · exact area6_8_from20 ⟨0, by decide⟩
  · exact area6_8_from20 ⟨1, by decide⟩
  · exact area6_8_from20 ⟨2, by decide⟩
  · exact area6_8_from20 ⟨3, by decide⟩
  · exact area6_8_from24 ⟨0, by decide⟩
  · exact area6_8_from24 ⟨1, by decide⟩
  · exact area6_8_from24 ⟨2, by decide⟩
  · exact area6_8_from24 ⟨3, by decide⟩
  · exact area6_8_from28 ⟨0, by decide⟩
  · exact area6_8_from28 ⟨1, by decide⟩
  · exact area6_8_from28 ⟨2, by decide⟩
  · exact area6_8_from28 ⟨3, by decide⟩
  · exact area6_8_from32 ⟨0, by decide⟩
  · exact area6_8_from32 ⟨1, by decide⟩
  · exact area6_8_from32 ⟨2, by decide⟩
  · exact area6_8_from32 ⟨3, by decide⟩
  · exact area6_8_from36 ⟨0, by decide⟩
  · exact area6_8_from36 ⟨1, by decide⟩
  · exact area6_8_from36 ⟨2, by decide⟩
  · exact area6_8_from36 ⟨3, by decide⟩
  · exact area6_8_from40 ⟨0, by decide⟩
  · exact area6_8_from40 ⟨1, by decide⟩
  · exact area6_8_from40 ⟨2, by decide⟩
  · exact area6_8_from40 ⟨3, by decide⟩
  · exact area6_8_from44 ⟨0, by decide⟩
  · exact area6_8_from44 ⟨1, by decide⟩
  · exact area6_8_from44 ⟨2, by decide⟩
  · exact area6_8_from44 ⟨3, by decide⟩
  · exact area6_8_from48 ⟨0, by decide⟩
  · exact area6_8_from48 ⟨1, by decide⟩
  · exact area6_8_from48 ⟨2, by decide⟩
  · exact area6_8_from48 ⟨3, by decide⟩
  · exact area6_8_from52 ⟨0, by decide⟩
  · exact area6_8_from52 ⟨1, by decide⟩
  · exact area6_8_from52 ⟨2, by decide⟩
  · exact area6_8_from52 ⟨3, by decide⟩
  · exact area6_8_from56 ⟨0, by decide⟩
  · exact area6_8_from56 ⟨1, by decide⟩
  · exact area6_8_from56 ⟨2, by decide⟩
  · exact area6_8_from56 ⟨3, by decide⟩
  · exact area6_8_from60 ⟨0, by decide⟩
  · exact area6_8_from60 ⟨1, by decide⟩
  · exact area6_8_from60 ⟨2, by decide⟩
  · exact area6_8_from60 ⟨3, by decide⟩
  · exact area6_8_from64 ⟨0, by decide⟩
  · exact area6_8_from64 ⟨1, by decide⟩
  · exact area6_8_from64 ⟨2, by decide⟩
  · exact area6_8_from64 ⟨3, by decide⟩
  · exact area6_8_from68 ⟨0, by decide⟩
  · exact area6_8_from68 ⟨1, by decide⟩
  · exact area6_8_from68 ⟨2, by decide⟩
  · exact area6_8_from68 ⟨3, by decide⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_9_from0 : ∀ j : Fin 4, 8836 ≤ area6 9 (0+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_9_from4 : ∀ j : Fin 4, 8836 ≤ area6 9 (4+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_9_from8 : ∀ j : Fin 4, 8836 ≤ area6 9 (8+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_9_from12 : ∀ j : Fin 4, 8836 ≤ area6 9 (12+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_9_from16 : ∀ j : Fin 4, 8836 ≤ area6 9 (16+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_9_from20 : ∀ j : Fin 4, 8836 ≤ area6 9 (20+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_9_from24 : ∀ j : Fin 4, 8836 ≤ area6 9 (24+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_9_from28 : ∀ j : Fin 4, 8836 ≤ area6 9 (28+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_9_from32 : ∀ j : Fin 4, 8836 ≤ area6 9 (32+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_9_from36 : ∀ j : Fin 4, 8836 ≤ area6 9 (36+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_9_from40 : ∀ j : Fin 4, 8836 ≤ area6 9 (40+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_9_from44 : ∀ j : Fin 4, 8836 ≤ area6 9 (44+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_9_from48 : ∀ j : Fin 4, 8836 ≤ area6 9 (48+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_9_from52 : ∀ j : Fin 4, 8836 ≤ area6 9 (52+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_9_from56 : ∀ j : Fin 4, 8836 ≤ area6 9 (56+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_9_from60 : ∀ j : Fin 4, 8836 ≤ area6 9 (60+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_9_from64 : ∀ j : Fin 4, 8836 ≤ area6 9 (64+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_9_from68 : ∀ j : Fin 4, 8836 ≤ area6 9 (68+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase6_9 : ∀ k : Fin 72, 8836 ≤ area6 9 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area6_9_from0 ⟨0, by decide⟩
  · exact area6_9_from0 ⟨1, by decide⟩
  · exact area6_9_from0 ⟨2, by decide⟩
  · exact area6_9_from0 ⟨3, by decide⟩
  · exact area6_9_from4 ⟨0, by decide⟩
  · exact area6_9_from4 ⟨1, by decide⟩
  · exact area6_9_from4 ⟨2, by decide⟩
  · exact area6_9_from4 ⟨3, by decide⟩
  · exact area6_9_from8 ⟨0, by decide⟩
  · exact area6_9_from8 ⟨1, by decide⟩
  · exact area6_9_from8 ⟨2, by decide⟩
  · exact area6_9_from8 ⟨3, by decide⟩
  · exact area6_9_from12 ⟨0, by decide⟩
  · exact area6_9_from12 ⟨1, by decide⟩
  · exact area6_9_from12 ⟨2, by decide⟩
  · exact area6_9_from12 ⟨3, by decide⟩
  · exact area6_9_from16 ⟨0, by decide⟩
  · exact area6_9_from16 ⟨1, by decide⟩
  · exact area6_9_from16 ⟨2, by decide⟩
  · exact area6_9_from16 ⟨3, by decide⟩
  · exact area6_9_from20 ⟨0, by decide⟩
  · exact area6_9_from20 ⟨1, by decide⟩
  · exact area6_9_from20 ⟨2, by decide⟩
  · exact area6_9_from20 ⟨3, by decide⟩
  · exact area6_9_from24 ⟨0, by decide⟩
  · exact area6_9_from24 ⟨1, by decide⟩
  · exact area6_9_from24 ⟨2, by decide⟩
  · exact area6_9_from24 ⟨3, by decide⟩
  · exact area6_9_from28 ⟨0, by decide⟩
  · exact area6_9_from28 ⟨1, by decide⟩
  · exact area6_9_from28 ⟨2, by decide⟩
  · exact area6_9_from28 ⟨3, by decide⟩
  · exact area6_9_from32 ⟨0, by decide⟩
  · exact area6_9_from32 ⟨1, by decide⟩
  · exact area6_9_from32 ⟨2, by decide⟩
  · exact area6_9_from32 ⟨3, by decide⟩
  · exact area6_9_from36 ⟨0, by decide⟩
  · exact area6_9_from36 ⟨1, by decide⟩
  · exact area6_9_from36 ⟨2, by decide⟩
  · exact area6_9_from36 ⟨3, by decide⟩
  · exact area6_9_from40 ⟨0, by decide⟩
  · exact area6_9_from40 ⟨1, by decide⟩
  · exact area6_9_from40 ⟨2, by decide⟩
  · exact area6_9_from40 ⟨3, by decide⟩
  · exact area6_9_from44 ⟨0, by decide⟩
  · exact area6_9_from44 ⟨1, by decide⟩
  · exact area6_9_from44 ⟨2, by decide⟩
  · exact area6_9_from44 ⟨3, by decide⟩
  · exact area6_9_from48 ⟨0, by decide⟩
  · exact area6_9_from48 ⟨1, by decide⟩
  · exact area6_9_from48 ⟨2, by decide⟩
  · exact area6_9_from48 ⟨3, by decide⟩
  · exact area6_9_from52 ⟨0, by decide⟩
  · exact area6_9_from52 ⟨1, by decide⟩
  · exact area6_9_from52 ⟨2, by decide⟩
  · exact area6_9_from52 ⟨3, by decide⟩
  · exact area6_9_from56 ⟨0, by decide⟩
  · exact area6_9_from56 ⟨1, by decide⟩
  · exact area6_9_from56 ⟨2, by decide⟩
  · exact area6_9_from56 ⟨3, by decide⟩
  · exact area6_9_from60 ⟨0, by decide⟩
  · exact area6_9_from60 ⟨1, by decide⟩
  · exact area6_9_from60 ⟨2, by decide⟩
  · exact area6_9_from60 ⟨3, by decide⟩
  · exact area6_9_from64 ⟨0, by decide⟩
  · exact area6_9_from64 ⟨1, by decide⟩
  · exact area6_9_from64 ⟨2, by decide⟩
  · exact area6_9_from64 ⟨3, by decide⟩
  · exact area6_9_from68 ⟨0, by decide⟩
  · exact area6_9_from68 ⟨1, by decide⟩
  · exact area6_9_from68 ⟨2, by decide⟩
  · exact area6_9_from68 ⟨3, by decide⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_10_from0 : ∀ j : Fin 4, 8836 ≤ area6 10 (0+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_10_from4 : ∀ j : Fin 4, 8836 ≤ area6 10 (4+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_10_from8 : ∀ j : Fin 4, 8836 ≤ area6 10 (8+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_10_from12 : ∀ j : Fin 4, 8836 ≤ area6 10 (12+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_10_from16 : ∀ j : Fin 4, 8836 ≤ area6 10 (16+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_10_from20 : ∀ j : Fin 4, 8836 ≤ area6 10 (20+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_10_from24 : ∀ j : Fin 4, 8836 ≤ area6 10 (24+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_10_from28 : ∀ j : Fin 4, 8836 ≤ area6 10 (28+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_10_from32 : ∀ j : Fin 4, 8836 ≤ area6 10 (32+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_10_from36 : ∀ j : Fin 4, 8836 ≤ area6 10 (36+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_10_from40 : ∀ j : Fin 4, 8836 ≤ area6 10 (40+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_10_from44 : ∀ j : Fin 4, 8836 ≤ area6 10 (44+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_10_from48 : ∀ j : Fin 4, 8836 ≤ area6 10 (48+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_10_from52 : ∀ j : Fin 4, 8836 ≤ area6 10 (52+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_10_from56 : ∀ j : Fin 4, 8836 ≤ area6 10 (56+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_10_from60 : ∀ j : Fin 4, 8836 ≤ area6 10 (60+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_10_from64 : ∀ j : Fin 4, 8836 ≤ area6 10 (64+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_10_from68 : ∀ j : Fin 4, 8836 ≤ area6 10 (68+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase6_10 : ∀ k : Fin 72, 8836 ≤ area6 10 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area6_10_from0 ⟨0, by decide⟩
  · exact area6_10_from0 ⟨1, by decide⟩
  · exact area6_10_from0 ⟨2, by decide⟩
  · exact area6_10_from0 ⟨3, by decide⟩
  · exact area6_10_from4 ⟨0, by decide⟩
  · exact area6_10_from4 ⟨1, by decide⟩
  · exact area6_10_from4 ⟨2, by decide⟩
  · exact area6_10_from4 ⟨3, by decide⟩
  · exact area6_10_from8 ⟨0, by decide⟩
  · exact area6_10_from8 ⟨1, by decide⟩
  · exact area6_10_from8 ⟨2, by decide⟩
  · exact area6_10_from8 ⟨3, by decide⟩
  · exact area6_10_from12 ⟨0, by decide⟩
  · exact area6_10_from12 ⟨1, by decide⟩
  · exact area6_10_from12 ⟨2, by decide⟩
  · exact area6_10_from12 ⟨3, by decide⟩
  · exact area6_10_from16 ⟨0, by decide⟩
  · exact area6_10_from16 ⟨1, by decide⟩
  · exact area6_10_from16 ⟨2, by decide⟩
  · exact area6_10_from16 ⟨3, by decide⟩
  · exact area6_10_from20 ⟨0, by decide⟩
  · exact area6_10_from20 ⟨1, by decide⟩
  · exact area6_10_from20 ⟨2, by decide⟩
  · exact area6_10_from20 ⟨3, by decide⟩
  · exact area6_10_from24 ⟨0, by decide⟩
  · exact area6_10_from24 ⟨1, by decide⟩
  · exact area6_10_from24 ⟨2, by decide⟩
  · exact area6_10_from24 ⟨3, by decide⟩
  · exact area6_10_from28 ⟨0, by decide⟩
  · exact area6_10_from28 ⟨1, by decide⟩
  · exact area6_10_from28 ⟨2, by decide⟩
  · exact area6_10_from28 ⟨3, by decide⟩
  · exact area6_10_from32 ⟨0, by decide⟩
  · exact area6_10_from32 ⟨1, by decide⟩
  · exact area6_10_from32 ⟨2, by decide⟩
  · exact area6_10_from32 ⟨3, by decide⟩
  · exact area6_10_from36 ⟨0, by decide⟩
  · exact area6_10_from36 ⟨1, by decide⟩
  · exact area6_10_from36 ⟨2, by decide⟩
  · exact area6_10_from36 ⟨3, by decide⟩
  · exact area6_10_from40 ⟨0, by decide⟩
  · exact area6_10_from40 ⟨1, by decide⟩
  · exact area6_10_from40 ⟨2, by decide⟩
  · exact area6_10_from40 ⟨3, by decide⟩
  · exact area6_10_from44 ⟨0, by decide⟩
  · exact area6_10_from44 ⟨1, by decide⟩
  · exact area6_10_from44 ⟨2, by decide⟩
  · exact area6_10_from44 ⟨3, by decide⟩
  · exact area6_10_from48 ⟨0, by decide⟩
  · exact area6_10_from48 ⟨1, by decide⟩
  · exact area6_10_from48 ⟨2, by decide⟩
  · exact area6_10_from48 ⟨3, by decide⟩
  · exact area6_10_from52 ⟨0, by decide⟩
  · exact area6_10_from52 ⟨1, by decide⟩
  · exact area6_10_from52 ⟨2, by decide⟩
  · exact area6_10_from52 ⟨3, by decide⟩
  · exact area6_10_from56 ⟨0, by decide⟩
  · exact area6_10_from56 ⟨1, by decide⟩
  · exact area6_10_from56 ⟨2, by decide⟩
  · exact area6_10_from56 ⟨3, by decide⟩
  · exact area6_10_from60 ⟨0, by decide⟩
  · exact area6_10_from60 ⟨1, by decide⟩
  · exact area6_10_from60 ⟨2, by decide⟩
  · exact area6_10_from60 ⟨3, by decide⟩
  · exact area6_10_from64 ⟨0, by decide⟩
  · exact area6_10_from64 ⟨1, by decide⟩
  · exact area6_10_from64 ⟨2, by decide⟩
  · exact area6_10_from64 ⟨3, by decide⟩
  · exact area6_10_from68 ⟨0, by decide⟩
  · exact area6_10_from68 ⟨1, by decide⟩
  · exact area6_10_from68 ⟨2, by decide⟩
  · exact area6_10_from68 ⟨3, by decide⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_11_from0 : ∀ j : Fin 4, 8836 ≤ area6 11 (0+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_11_from4 : ∀ j : Fin 4, 8836 ≤ area6 11 (4+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_11_from8 : ∀ j : Fin 4, 8836 ≤ area6 11 (8+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_11_from12 : ∀ j : Fin 4, 8836 ≤ area6 11 (12+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_11_from16 : ∀ j : Fin 4, 8836 ≤ area6 11 (16+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_11_from20 : ∀ j : Fin 4, 8836 ≤ area6 11 (20+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_11_from24 : ∀ j : Fin 4, 8836 ≤ area6 11 (24+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_11_from28 : ∀ j : Fin 4, 8836 ≤ area6 11 (28+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_11_from32 : ∀ j : Fin 4, 8836 ≤ area6 11 (32+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_11_from36 : ∀ j : Fin 4, 8836 ≤ area6 11 (36+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_11_from40 : ∀ j : Fin 4, 8836 ≤ area6 11 (40+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_11_from44 : ∀ j : Fin 4, 8836 ≤ area6 11 (44+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_11_from48 : ∀ j : Fin 4, 8836 ≤ area6 11 (48+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_11_from52 : ∀ j : Fin 4, 8836 ≤ area6 11 (52+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_11_from56 : ∀ j : Fin 4, 8836 ≤ area6 11 (56+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_11_from60 : ∀ j : Fin 4, 8836 ≤ area6 11 (60+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_11_from64 : ∀ j : Fin 4, 8836 ≤ area6 11 (64+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area6_11_from68 : ∀ j : Fin 4, 8836 ≤ area6 11 (68+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase6_11 : ∀ k : Fin 72, 8836 ≤ area6 11 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area6_11_from0 ⟨0, by decide⟩
  · exact area6_11_from0 ⟨1, by decide⟩
  · exact area6_11_from0 ⟨2, by decide⟩
  · exact area6_11_from0 ⟨3, by decide⟩
  · exact area6_11_from4 ⟨0, by decide⟩
  · exact area6_11_from4 ⟨1, by decide⟩
  · exact area6_11_from4 ⟨2, by decide⟩
  · exact area6_11_from4 ⟨3, by decide⟩
  · exact area6_11_from8 ⟨0, by decide⟩
  · exact area6_11_from8 ⟨1, by decide⟩
  · exact area6_11_from8 ⟨2, by decide⟩
  · exact area6_11_from8 ⟨3, by decide⟩
  · exact area6_11_from12 ⟨0, by decide⟩
  · exact area6_11_from12 ⟨1, by decide⟩
  · exact area6_11_from12 ⟨2, by decide⟩
  · exact area6_11_from12 ⟨3, by decide⟩
  · exact area6_11_from16 ⟨0, by decide⟩
  · exact area6_11_from16 ⟨1, by decide⟩
  · exact area6_11_from16 ⟨2, by decide⟩
  · exact area6_11_from16 ⟨3, by decide⟩
  · exact area6_11_from20 ⟨0, by decide⟩
  · exact area6_11_from20 ⟨1, by decide⟩
  · exact area6_11_from20 ⟨2, by decide⟩
  · exact area6_11_from20 ⟨3, by decide⟩
  · exact area6_11_from24 ⟨0, by decide⟩
  · exact area6_11_from24 ⟨1, by decide⟩
  · exact area6_11_from24 ⟨2, by decide⟩
  · exact area6_11_from24 ⟨3, by decide⟩
  · exact area6_11_from28 ⟨0, by decide⟩
  · exact area6_11_from28 ⟨1, by decide⟩
  · exact area6_11_from28 ⟨2, by decide⟩
  · exact area6_11_from28 ⟨3, by decide⟩
  · exact area6_11_from32 ⟨0, by decide⟩
  · exact area6_11_from32 ⟨1, by decide⟩
  · exact area6_11_from32 ⟨2, by decide⟩
  · exact area6_11_from32 ⟨3, by decide⟩
  · exact area6_11_from36 ⟨0, by decide⟩
  · exact area6_11_from36 ⟨1, by decide⟩
  · exact area6_11_from36 ⟨2, by decide⟩
  · exact area6_11_from36 ⟨3, by decide⟩
  · exact area6_11_from40 ⟨0, by decide⟩
  · exact area6_11_from40 ⟨1, by decide⟩
  · exact area6_11_from40 ⟨2, by decide⟩
  · exact area6_11_from40 ⟨3, by decide⟩
  · exact area6_11_from44 ⟨0, by decide⟩
  · exact area6_11_from44 ⟨1, by decide⟩
  · exact area6_11_from44 ⟨2, by decide⟩
  · exact area6_11_from44 ⟨3, by decide⟩
  · exact area6_11_from48 ⟨0, by decide⟩
  · exact area6_11_from48 ⟨1, by decide⟩
  · exact area6_11_from48 ⟨2, by decide⟩
  · exact area6_11_from48 ⟨3, by decide⟩
  · exact area6_11_from52 ⟨0, by decide⟩
  · exact area6_11_from52 ⟨1, by decide⟩
  · exact area6_11_from52 ⟨2, by decide⟩
  · exact area6_11_from52 ⟨3, by decide⟩
  · exact area6_11_from56 ⟨0, by decide⟩
  · exact area6_11_from56 ⟨1, by decide⟩
  · exact area6_11_from56 ⟨2, by decide⟩
  · exact area6_11_from56 ⟨3, by decide⟩
  · exact area6_11_from60 ⟨0, by decide⟩
  · exact area6_11_from60 ⟨1, by decide⟩
  · exact area6_11_from60 ⟨2, by decide⟩
  · exact area6_11_from60 ⟨3, by decide⟩
  · exact area6_11_from64 ⟨0, by decide⟩
  · exact area6_11_from64 ⟨1, by decide⟩
  · exact area6_11_from64 ⟨2, by decide⟩
  · exact area6_11_from64 ⟨3, by decide⟩
  · exact area6_11_from68 ⟨0, by decide⟩
  · exact area6_11_from68 ⟨1, by decide⟩
  · exact area6_11_from68 ⟨2, by decide⟩
  · exact area6_11_from68 ⟨3, by decide⟩
end EHP.Certificates.PairedFirstDerivative
end
