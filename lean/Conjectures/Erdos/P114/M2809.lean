import Conjectures.Erdos.P114.M2795
import Conjectures.Erdos.P114.M2781
section
namespace EHP.Certificates.PairedFirstDerivative
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_12_from0 : ∀ j : Fin 4, 10128 ≤ area7 12 (0+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_12_from4 : ∀ j : Fin 4, 10128 ≤ area7 12 (4+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_12_from8 : ∀ j : Fin 4, 10128 ≤ area7 12 (8+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_12_from12 : ∀ j : Fin 4, 10128 ≤ area7 12 (12+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_12_from16 : ∀ j : Fin 4, 10128 ≤ area7 12 (16+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_12_from20 : ∀ j : Fin 4, 10128 ≤ area7 12 (20+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_12_from24 : ∀ j : Fin 4, 10128 ≤ area7 12 (24+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_12_from28 : ∀ j : Fin 4, 10128 ≤ area7 12 (28+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_12_from32 : ∀ j : Fin 4, 10128 ≤ area7 12 (32+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_12_from36 : ∀ j : Fin 4, 10128 ≤ area7 12 (36+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_12_from40 : ∀ j : Fin 4, 10128 ≤ area7 12 (40+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_12_from44 : ∀ j : Fin 4, 10128 ≤ area7 12 (44+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_12_from48 : ∀ j : Fin 4, 10128 ≤ area7 12 (48+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_12_from52 : ∀ j : Fin 4, 10128 ≤ area7 12 (52+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_12_from56 : ∀ j : Fin 4, 10128 ≤ area7 12 (56+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_12_from60 : ∀ j : Fin 4, 10128 ≤ area7 12 (60+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_12_from64 : ∀ j : Fin 4, 10128 ≤ area7 12 (64+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_12_from68 : ∀ j : Fin 4, 10128 ≤ area7 12 (68+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_12_from72 : ∀ j : Fin 4, 10128 ≤ area7 12 (72+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_12_from76 : ∀ j : Fin 4, 10128 ≤ area7 12 (76+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_12_from80 : ∀ j : Fin 4, 10128 ≤ area7 12 (80+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase7_12 : ∀ k : Fin 84, 10128 ≤ area7 12 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_12_from0 ⟨0, by decide⟩
  · exact area7_12_from0 ⟨1, by decide⟩
  · exact area7_12_from0 ⟨2, by decide⟩
  · exact area7_12_from0 ⟨3, by decide⟩
  · exact area7_12_from4 ⟨0, by decide⟩
  · exact area7_12_from4 ⟨1, by decide⟩
  · exact area7_12_from4 ⟨2, by decide⟩
  · exact area7_12_from4 ⟨3, by decide⟩
  · exact area7_12_from8 ⟨0, by decide⟩
  · exact area7_12_from8 ⟨1, by decide⟩
  · exact area7_12_from8 ⟨2, by decide⟩
  · exact area7_12_from8 ⟨3, by decide⟩
  · exact area7_12_from12 ⟨0, by decide⟩
  · exact area7_12_from12 ⟨1, by decide⟩
  · exact area7_12_from12 ⟨2, by decide⟩
  · exact area7_12_from12 ⟨3, by decide⟩
  · exact area7_12_from16 ⟨0, by decide⟩
  · exact area7_12_from16 ⟨1, by decide⟩
  · exact area7_12_from16 ⟨2, by decide⟩
  · exact area7_12_from16 ⟨3, by decide⟩
  · exact area7_12_from20 ⟨0, by decide⟩
  · exact area7_12_from20 ⟨1, by decide⟩
  · exact area7_12_from20 ⟨2, by decide⟩
  · exact area7_12_from20 ⟨3, by decide⟩
  · exact area7_12_from24 ⟨0, by decide⟩
  · exact area7_12_from24 ⟨1, by decide⟩
  · exact area7_12_from24 ⟨2, by decide⟩
  · exact area7_12_from24 ⟨3, by decide⟩
  · exact area7_12_from28 ⟨0, by decide⟩
  · exact area7_12_from28 ⟨1, by decide⟩
  · exact area7_12_from28 ⟨2, by decide⟩
  · exact area7_12_from28 ⟨3, by decide⟩
  · exact area7_12_from32 ⟨0, by decide⟩
  · exact area7_12_from32 ⟨1, by decide⟩
  · exact area7_12_from32 ⟨2, by decide⟩
  · exact area7_12_from32 ⟨3, by decide⟩
  · exact area7_12_from36 ⟨0, by decide⟩
  · exact area7_12_from36 ⟨1, by decide⟩
  · exact area7_12_from36 ⟨2, by decide⟩
  · exact area7_12_from36 ⟨3, by decide⟩
  · exact area7_12_from40 ⟨0, by decide⟩
  · exact area7_12_from40 ⟨1, by decide⟩
  · exact area7_12_from40 ⟨2, by decide⟩
  · exact area7_12_from40 ⟨3, by decide⟩
  · exact area7_12_from44 ⟨0, by decide⟩
  · exact area7_12_from44 ⟨1, by decide⟩
  · exact area7_12_from44 ⟨2, by decide⟩
  · exact area7_12_from44 ⟨3, by decide⟩
  · exact area7_12_from48 ⟨0, by decide⟩
  · exact area7_12_from48 ⟨1, by decide⟩
  · exact area7_12_from48 ⟨2, by decide⟩
  · exact area7_12_from48 ⟨3, by decide⟩
  · exact area7_12_from52 ⟨0, by decide⟩
  · exact area7_12_from52 ⟨1, by decide⟩
  · exact area7_12_from52 ⟨2, by decide⟩
  · exact area7_12_from52 ⟨3, by decide⟩
  · exact area7_12_from56 ⟨0, by decide⟩
  · exact area7_12_from56 ⟨1, by decide⟩
  · exact area7_12_from56 ⟨2, by decide⟩
  · exact area7_12_from56 ⟨3, by decide⟩
  · exact area7_12_from60 ⟨0, by decide⟩
  · exact area7_12_from60 ⟨1, by decide⟩
  · exact area7_12_from60 ⟨2, by decide⟩
  · exact area7_12_from60 ⟨3, by decide⟩
  · exact area7_12_from64 ⟨0, by decide⟩
  · exact area7_12_from64 ⟨1, by decide⟩
  · exact area7_12_from64 ⟨2, by decide⟩
  · exact area7_12_from64 ⟨3, by decide⟩
  · exact area7_12_from68 ⟨0, by decide⟩
  · exact area7_12_from68 ⟨1, by decide⟩
  · exact area7_12_from68 ⟨2, by decide⟩
  · exact area7_12_from68 ⟨3, by decide⟩
  · exact area7_12_from72 ⟨0, by decide⟩
  · exact area7_12_from72 ⟨1, by decide⟩
  · exact area7_12_from72 ⟨2, by decide⟩
  · exact area7_12_from72 ⟨3, by decide⟩
  · exact area7_12_from76 ⟨0, by decide⟩
  · exact area7_12_from76 ⟨1, by decide⟩
  · exact area7_12_from76 ⟨2, by decide⟩
  · exact area7_12_from76 ⟨3, by decide⟩
  · exact area7_12_from80 ⟨0, by decide⟩
  · exact area7_12_from80 ⟨1, by decide⟩
  · exact area7_12_from80 ⟨2, by decide⟩
  · exact area7_12_from80 ⟨3, by decide⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_13_from0 : ∀ j : Fin 4, 10128 ≤ area7 13 (0+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_13_from4 : ∀ j : Fin 4, 10128 ≤ area7 13 (4+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_13_from8 : ∀ j : Fin 4, 10128 ≤ area7 13 (8+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_13_from12 : ∀ j : Fin 4, 10128 ≤ area7 13 (12+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_13_from16 : ∀ j : Fin 4, 10128 ≤ area7 13 (16+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_13_from20 : ∀ j : Fin 4, 10128 ≤ area7 13 (20+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_13_from24 : ∀ j : Fin 4, 10128 ≤ area7 13 (24+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_13_from28 : ∀ j : Fin 4, 10128 ≤ area7 13 (28+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_13_from32 : ∀ j : Fin 4, 10128 ≤ area7 13 (32+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_13_from36 : ∀ j : Fin 4, 10128 ≤ area7 13 (36+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_13_from40 : ∀ j : Fin 4, 10128 ≤ area7 13 (40+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_13_from44 : ∀ j : Fin 4, 10128 ≤ area7 13 (44+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_13_from48 : ∀ j : Fin 4, 10128 ≤ area7 13 (48+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_13_from52 : ∀ j : Fin 4, 10128 ≤ area7 13 (52+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_13_from56 : ∀ j : Fin 4, 10128 ≤ area7 13 (56+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_13_from60 : ∀ j : Fin 4, 10128 ≤ area7 13 (60+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_13_from64 : ∀ j : Fin 4, 10128 ≤ area7 13 (64+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_13_from68 : ∀ j : Fin 4, 10128 ≤ area7 13 (68+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_13_from72 : ∀ j : Fin 4, 10128 ≤ area7 13 (72+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_13_from76 : ∀ j : Fin 4, 10128 ≤ area7 13 (76+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_13_from80 : ∀ j : Fin 4, 10128 ≤ area7 13 (80+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase7_13 : ∀ k : Fin 84, 10128 ≤ area7 13 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_13_from0 ⟨0, by decide⟩
  · exact area7_13_from0 ⟨1, by decide⟩
  · exact area7_13_from0 ⟨2, by decide⟩
  · exact area7_13_from0 ⟨3, by decide⟩
  · exact area7_13_from4 ⟨0, by decide⟩
  · exact area7_13_from4 ⟨1, by decide⟩
  · exact area7_13_from4 ⟨2, by decide⟩
  · exact area7_13_from4 ⟨3, by decide⟩
  · exact area7_13_from8 ⟨0, by decide⟩
  · exact area7_13_from8 ⟨1, by decide⟩
  · exact area7_13_from8 ⟨2, by decide⟩
  · exact area7_13_from8 ⟨3, by decide⟩
  · exact area7_13_from12 ⟨0, by decide⟩
  · exact area7_13_from12 ⟨1, by decide⟩
  · exact area7_13_from12 ⟨2, by decide⟩
  · exact area7_13_from12 ⟨3, by decide⟩
  · exact area7_13_from16 ⟨0, by decide⟩
  · exact area7_13_from16 ⟨1, by decide⟩
  · exact area7_13_from16 ⟨2, by decide⟩
  · exact area7_13_from16 ⟨3, by decide⟩
  · exact area7_13_from20 ⟨0, by decide⟩
  · exact area7_13_from20 ⟨1, by decide⟩
  · exact area7_13_from20 ⟨2, by decide⟩
  · exact area7_13_from20 ⟨3, by decide⟩
  · exact area7_13_from24 ⟨0, by decide⟩
  · exact area7_13_from24 ⟨1, by decide⟩
  · exact area7_13_from24 ⟨2, by decide⟩
  · exact area7_13_from24 ⟨3, by decide⟩
  · exact area7_13_from28 ⟨0, by decide⟩
  · exact area7_13_from28 ⟨1, by decide⟩
  · exact area7_13_from28 ⟨2, by decide⟩
  · exact area7_13_from28 ⟨3, by decide⟩
  · exact area7_13_from32 ⟨0, by decide⟩
  · exact area7_13_from32 ⟨1, by decide⟩
  · exact area7_13_from32 ⟨2, by decide⟩
  · exact area7_13_from32 ⟨3, by decide⟩
  · exact area7_13_from36 ⟨0, by decide⟩
  · exact area7_13_from36 ⟨1, by decide⟩
  · exact area7_13_from36 ⟨2, by decide⟩
  · exact area7_13_from36 ⟨3, by decide⟩
  · exact area7_13_from40 ⟨0, by decide⟩
  · exact area7_13_from40 ⟨1, by decide⟩
  · exact area7_13_from40 ⟨2, by decide⟩
  · exact area7_13_from40 ⟨3, by decide⟩
  · exact area7_13_from44 ⟨0, by decide⟩
  · exact area7_13_from44 ⟨1, by decide⟩
  · exact area7_13_from44 ⟨2, by decide⟩
  · exact area7_13_from44 ⟨3, by decide⟩
  · exact area7_13_from48 ⟨0, by decide⟩
  · exact area7_13_from48 ⟨1, by decide⟩
  · exact area7_13_from48 ⟨2, by decide⟩
  · exact area7_13_from48 ⟨3, by decide⟩
  · exact area7_13_from52 ⟨0, by decide⟩
  · exact area7_13_from52 ⟨1, by decide⟩
  · exact area7_13_from52 ⟨2, by decide⟩
  · exact area7_13_from52 ⟨3, by decide⟩
  · exact area7_13_from56 ⟨0, by decide⟩
  · exact area7_13_from56 ⟨1, by decide⟩
  · exact area7_13_from56 ⟨2, by decide⟩
  · exact area7_13_from56 ⟨3, by decide⟩
  · exact area7_13_from60 ⟨0, by decide⟩
  · exact area7_13_from60 ⟨1, by decide⟩
  · exact area7_13_from60 ⟨2, by decide⟩
  · exact area7_13_from60 ⟨3, by decide⟩
  · exact area7_13_from64 ⟨0, by decide⟩
  · exact area7_13_from64 ⟨1, by decide⟩
  · exact area7_13_from64 ⟨2, by decide⟩
  · exact area7_13_from64 ⟨3, by decide⟩
  · exact area7_13_from68 ⟨0, by decide⟩
  · exact area7_13_from68 ⟨1, by decide⟩
  · exact area7_13_from68 ⟨2, by decide⟩
  · exact area7_13_from68 ⟨3, by decide⟩
  · exact area7_13_from72 ⟨0, by decide⟩
  · exact area7_13_from72 ⟨1, by decide⟩
  · exact area7_13_from72 ⟨2, by decide⟩
  · exact area7_13_from72 ⟨3, by decide⟩
  · exact area7_13_from76 ⟨0, by decide⟩
  · exact area7_13_from76 ⟨1, by decide⟩
  · exact area7_13_from76 ⟨2, by decide⟩
  · exact area7_13_from76 ⟨3, by decide⟩
  · exact area7_13_from80 ⟨0, by decide⟩
  · exact area7_13_from80 ⟨1, by decide⟩
  · exact area7_13_from80 ⟨2, by decide⟩
  · exact area7_13_from80 ⟨3, by decide⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_14_from0 : ∀ j : Fin 4, 10128 ≤ area7 14 (0+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_14_from4 : ∀ j : Fin 4, 10128 ≤ area7 14 (4+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_14_from8 : ∀ j : Fin 4, 10128 ≤ area7 14 (8+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_14_from12 : ∀ j : Fin 4, 10128 ≤ area7 14 (12+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_14_from16 : ∀ j : Fin 4, 10128 ≤ area7 14 (16+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_14_from20 : ∀ j : Fin 4, 10128 ≤ area7 14 (20+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_14_from24 : ∀ j : Fin 4, 10128 ≤ area7 14 (24+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_14_from28 : ∀ j : Fin 4, 10128 ≤ area7 14 (28+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_14_from32 : ∀ j : Fin 4, 10128 ≤ area7 14 (32+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_14_from36 : ∀ j : Fin 4, 10128 ≤ area7 14 (36+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_14_from40 : ∀ j : Fin 4, 10128 ≤ area7 14 (40+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_14_from44 : ∀ j : Fin 4, 10128 ≤ area7 14 (44+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_14_from48 : ∀ j : Fin 4, 10128 ≤ area7 14 (48+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_14_from52 : ∀ j : Fin 4, 10128 ≤ area7 14 (52+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_14_from56 : ∀ j : Fin 4, 10128 ≤ area7 14 (56+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_14_from60 : ∀ j : Fin 4, 10128 ≤ area7 14 (60+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_14_from64 : ∀ j : Fin 4, 10128 ≤ area7 14 (64+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_14_from68 : ∀ j : Fin 4, 10128 ≤ area7 14 (68+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_14_from72 : ∀ j : Fin 4, 10128 ≤ area7 14 (72+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_14_from76 : ∀ j : Fin 4, 10128 ≤ area7 14 (76+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_14_from80 : ∀ j : Fin 4, 10128 ≤ area7 14 (80+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase7_14 : ∀ k : Fin 84, 10128 ≤ area7 14 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_14_from0 ⟨0, by decide⟩
  · exact area7_14_from0 ⟨1, by decide⟩
  · exact area7_14_from0 ⟨2, by decide⟩
  · exact area7_14_from0 ⟨3, by decide⟩
  · exact area7_14_from4 ⟨0, by decide⟩
  · exact area7_14_from4 ⟨1, by decide⟩
  · exact area7_14_from4 ⟨2, by decide⟩
  · exact area7_14_from4 ⟨3, by decide⟩
  · exact area7_14_from8 ⟨0, by decide⟩
  · exact area7_14_from8 ⟨1, by decide⟩
  · exact area7_14_from8 ⟨2, by decide⟩
  · exact area7_14_from8 ⟨3, by decide⟩
  · exact area7_14_from12 ⟨0, by decide⟩
  · exact area7_14_from12 ⟨1, by decide⟩
  · exact area7_14_from12 ⟨2, by decide⟩
  · exact area7_14_from12 ⟨3, by decide⟩
  · exact area7_14_from16 ⟨0, by decide⟩
  · exact area7_14_from16 ⟨1, by decide⟩
  · exact area7_14_from16 ⟨2, by decide⟩
  · exact area7_14_from16 ⟨3, by decide⟩
  · exact area7_14_from20 ⟨0, by decide⟩
  · exact area7_14_from20 ⟨1, by decide⟩
  · exact area7_14_from20 ⟨2, by decide⟩
  · exact area7_14_from20 ⟨3, by decide⟩
  · exact area7_14_from24 ⟨0, by decide⟩
  · exact area7_14_from24 ⟨1, by decide⟩
  · exact area7_14_from24 ⟨2, by decide⟩
  · exact area7_14_from24 ⟨3, by decide⟩
  · exact area7_14_from28 ⟨0, by decide⟩
  · exact area7_14_from28 ⟨1, by decide⟩
  · exact area7_14_from28 ⟨2, by decide⟩
  · exact area7_14_from28 ⟨3, by decide⟩
  · exact area7_14_from32 ⟨0, by decide⟩
  · exact area7_14_from32 ⟨1, by decide⟩
  · exact area7_14_from32 ⟨2, by decide⟩
  · exact area7_14_from32 ⟨3, by decide⟩
  · exact area7_14_from36 ⟨0, by decide⟩
  · exact area7_14_from36 ⟨1, by decide⟩
  · exact area7_14_from36 ⟨2, by decide⟩
  · exact area7_14_from36 ⟨3, by decide⟩
  · exact area7_14_from40 ⟨0, by decide⟩
  · exact area7_14_from40 ⟨1, by decide⟩
  · exact area7_14_from40 ⟨2, by decide⟩
  · exact area7_14_from40 ⟨3, by decide⟩
  · exact area7_14_from44 ⟨0, by decide⟩
  · exact area7_14_from44 ⟨1, by decide⟩
  · exact area7_14_from44 ⟨2, by decide⟩
  · exact area7_14_from44 ⟨3, by decide⟩
  · exact area7_14_from48 ⟨0, by decide⟩
  · exact area7_14_from48 ⟨1, by decide⟩
  · exact area7_14_from48 ⟨2, by decide⟩
  · exact area7_14_from48 ⟨3, by decide⟩
  · exact area7_14_from52 ⟨0, by decide⟩
  · exact area7_14_from52 ⟨1, by decide⟩
  · exact area7_14_from52 ⟨2, by decide⟩
  · exact area7_14_from52 ⟨3, by decide⟩
  · exact area7_14_from56 ⟨0, by decide⟩
  · exact area7_14_from56 ⟨1, by decide⟩
  · exact area7_14_from56 ⟨2, by decide⟩
  · exact area7_14_from56 ⟨3, by decide⟩
  · exact area7_14_from60 ⟨0, by decide⟩
  · exact area7_14_from60 ⟨1, by decide⟩
  · exact area7_14_from60 ⟨2, by decide⟩
  · exact area7_14_from60 ⟨3, by decide⟩
  · exact area7_14_from64 ⟨0, by decide⟩
  · exact area7_14_from64 ⟨1, by decide⟩
  · exact area7_14_from64 ⟨2, by decide⟩
  · exact area7_14_from64 ⟨3, by decide⟩
  · exact area7_14_from68 ⟨0, by decide⟩
  · exact area7_14_from68 ⟨1, by decide⟩
  · exact area7_14_from68 ⟨2, by decide⟩
  · exact area7_14_from68 ⟨3, by decide⟩
  · exact area7_14_from72 ⟨0, by decide⟩
  · exact area7_14_from72 ⟨1, by decide⟩
  · exact area7_14_from72 ⟨2, by decide⟩
  · exact area7_14_from72 ⟨3, by decide⟩
  · exact area7_14_from76 ⟨0, by decide⟩
  · exact area7_14_from76 ⟨1, by decide⟩
  · exact area7_14_from76 ⟨2, by decide⟩
  · exact area7_14_from76 ⟨3, by decide⟩
  · exact area7_14_from80 ⟨0, by decide⟩
  · exact area7_14_from80 ⟨1, by decide⟩
  · exact area7_14_from80 ⟨2, by decide⟩
  · exact area7_14_from80 ⟨3, by decide⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_15_from0 : ∀ j : Fin 4, 10128 ≤ area7 15 (0+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_15_from4 : ∀ j : Fin 4, 10128 ≤ area7 15 (4+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_15_from8 : ∀ j : Fin 4, 10128 ≤ area7 15 (8+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_15_from12 : ∀ j : Fin 4, 10128 ≤ area7 15 (12+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_15_from16 : ∀ j : Fin 4, 10128 ≤ area7 15 (16+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_15_from20 : ∀ j : Fin 4, 10128 ≤ area7 15 (20+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_15_from24 : ∀ j : Fin 4, 10128 ≤ area7 15 (24+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_15_from28 : ∀ j : Fin 4, 10128 ≤ area7 15 (28+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_15_from32 : ∀ j : Fin 4, 10128 ≤ area7 15 (32+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_15_from36 : ∀ j : Fin 4, 10128 ≤ area7 15 (36+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_15_from40 : ∀ j : Fin 4, 10128 ≤ area7 15 (40+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_15_from44 : ∀ j : Fin 4, 10128 ≤ area7 15 (44+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_15_from48 : ∀ j : Fin 4, 10128 ≤ area7 15 (48+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_15_from52 : ∀ j : Fin 4, 10128 ≤ area7 15 (52+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_15_from56 : ∀ j : Fin 4, 10128 ≤ area7 15 (56+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_15_from60 : ∀ j : Fin 4, 10128 ≤ area7 15 (60+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_15_from64 : ∀ j : Fin 4, 10128 ≤ area7 15 (64+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_15_from68 : ∀ j : Fin 4, 10128 ≤ area7 15 (68+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_15_from72 : ∀ j : Fin 4, 10128 ≤ area7 15 (72+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_15_from76 : ∀ j : Fin 4, 10128 ≤ area7 15 (76+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_15_from80 : ∀ j : Fin 4, 10128 ≤ area7 15 (80+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase7_15 : ∀ k : Fin 84, 10128 ≤ area7 15 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_15_from0 ⟨0, by decide⟩
  · exact area7_15_from0 ⟨1, by decide⟩
  · exact area7_15_from0 ⟨2, by decide⟩
  · exact area7_15_from0 ⟨3, by decide⟩
  · exact area7_15_from4 ⟨0, by decide⟩
  · exact area7_15_from4 ⟨1, by decide⟩
  · exact area7_15_from4 ⟨2, by decide⟩
  · exact area7_15_from4 ⟨3, by decide⟩
  · exact area7_15_from8 ⟨0, by decide⟩
  · exact area7_15_from8 ⟨1, by decide⟩
  · exact area7_15_from8 ⟨2, by decide⟩
  · exact area7_15_from8 ⟨3, by decide⟩
  · exact area7_15_from12 ⟨0, by decide⟩
  · exact area7_15_from12 ⟨1, by decide⟩
  · exact area7_15_from12 ⟨2, by decide⟩
  · exact area7_15_from12 ⟨3, by decide⟩
  · exact area7_15_from16 ⟨0, by decide⟩
  · exact area7_15_from16 ⟨1, by decide⟩
  · exact area7_15_from16 ⟨2, by decide⟩
  · exact area7_15_from16 ⟨3, by decide⟩
  · exact area7_15_from20 ⟨0, by decide⟩
  · exact area7_15_from20 ⟨1, by decide⟩
  · exact area7_15_from20 ⟨2, by decide⟩
  · exact area7_15_from20 ⟨3, by decide⟩
  · exact area7_15_from24 ⟨0, by decide⟩
  · exact area7_15_from24 ⟨1, by decide⟩
  · exact area7_15_from24 ⟨2, by decide⟩
  · exact area7_15_from24 ⟨3, by decide⟩
  · exact area7_15_from28 ⟨0, by decide⟩
  · exact area7_15_from28 ⟨1, by decide⟩
  · exact area7_15_from28 ⟨2, by decide⟩
  · exact area7_15_from28 ⟨3, by decide⟩
  · exact area7_15_from32 ⟨0, by decide⟩
  · exact area7_15_from32 ⟨1, by decide⟩
  · exact area7_15_from32 ⟨2, by decide⟩
  · exact area7_15_from32 ⟨3, by decide⟩
  · exact area7_15_from36 ⟨0, by decide⟩
  · exact area7_15_from36 ⟨1, by decide⟩
  · exact area7_15_from36 ⟨2, by decide⟩
  · exact area7_15_from36 ⟨3, by decide⟩
  · exact area7_15_from40 ⟨0, by decide⟩
  · exact area7_15_from40 ⟨1, by decide⟩
  · exact area7_15_from40 ⟨2, by decide⟩
  · exact area7_15_from40 ⟨3, by decide⟩
  · exact area7_15_from44 ⟨0, by decide⟩
  · exact area7_15_from44 ⟨1, by decide⟩
  · exact area7_15_from44 ⟨2, by decide⟩
  · exact area7_15_from44 ⟨3, by decide⟩
  · exact area7_15_from48 ⟨0, by decide⟩
  · exact area7_15_from48 ⟨1, by decide⟩
  · exact area7_15_from48 ⟨2, by decide⟩
  · exact area7_15_from48 ⟨3, by decide⟩
  · exact area7_15_from52 ⟨0, by decide⟩
  · exact area7_15_from52 ⟨1, by decide⟩
  · exact area7_15_from52 ⟨2, by decide⟩
  · exact area7_15_from52 ⟨3, by decide⟩
  · exact area7_15_from56 ⟨0, by decide⟩
  · exact area7_15_from56 ⟨1, by decide⟩
  · exact area7_15_from56 ⟨2, by decide⟩
  · exact area7_15_from56 ⟨3, by decide⟩
  · exact area7_15_from60 ⟨0, by decide⟩
  · exact area7_15_from60 ⟨1, by decide⟩
  · exact area7_15_from60 ⟨2, by decide⟩
  · exact area7_15_from60 ⟨3, by decide⟩
  · exact area7_15_from64 ⟨0, by decide⟩
  · exact area7_15_from64 ⟨1, by decide⟩
  · exact area7_15_from64 ⟨2, by decide⟩
  · exact area7_15_from64 ⟨3, by decide⟩
  · exact area7_15_from68 ⟨0, by decide⟩
  · exact area7_15_from68 ⟨1, by decide⟩
  · exact area7_15_from68 ⟨2, by decide⟩
  · exact area7_15_from68 ⟨3, by decide⟩
  · exact area7_15_from72 ⟨0, by decide⟩
  · exact area7_15_from72 ⟨1, by decide⟩
  · exact area7_15_from72 ⟨2, by decide⟩
  · exact area7_15_from72 ⟨3, by decide⟩
  · exact area7_15_from76 ⟨0, by decide⟩
  · exact area7_15_from76 ⟨1, by decide⟩
  · exact area7_15_from76 ⟨2, by decide⟩
  · exact area7_15_from76 ⟨3, by decide⟩
  · exact area7_15_from80 ⟨0, by decide⟩
  · exact area7_15_from80 ⟨1, by decide⟩
  · exact area7_15_from80 ⟨2, by decide⟩
  · exact area7_15_from80 ⟨3, by decide⟩
end EHP.Certificates.PairedFirstDerivative
end
section
namespace EHP.Certificates.PairedFirstDerivative
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from0 : ∀ j : Fin 4, 10128 ≤ area7 16 (0+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from4 : ∀ j : Fin 4, 10128 ≤ area7 16 (4+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from8 : ∀ j : Fin 4, 10128 ≤ area7 16 (8+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from12 : ∀ j : Fin 4, 10128 ≤ area7 16 (12+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from16 : ∀ j : Fin 4, 10128 ≤ area7 16 (16+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from20 : ∀ j : Fin 4, 10128 ≤ area7 16 (20+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from24 : ∀ j : Fin 4, 10128 ≤ area7 16 (24+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from28 : ∀ j : Fin 4, 10128 ≤ area7 16 (28+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from32 : ∀ j : Fin 4, 10128 ≤ area7 16 (32+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from36 : ∀ j : Fin 4, 10128 ≤ area7 16 (36+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from40 : ∀ j : Fin 4, 10128 ≤ area7 16 (40+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from44 : ∀ j : Fin 4, 10128 ≤ area7 16 (44+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from48 : ∀ j : Fin 4, 10128 ≤ area7 16 (48+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from52 : ∀ j : Fin 4, 10128 ≤ area7 16 (52+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from56 : ∀ j : Fin 4, 10128 ≤ area7 16 (56+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from60 : ∀ j : Fin 4, 10128 ≤ area7 16 (60+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from64 : ∀ j : Fin 4, 10128 ≤ area7 16 (64+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from68 : ∀ j : Fin 4, 10128 ≤ area7 16 (68+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from72 : ∀ j : Fin 4, 10128 ≤ area7 16 (72+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from76 : ∀ j : Fin 4, 10128 ≤ area7 16 (76+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from80 : ∀ j : Fin 4, 10128 ≤ area7 16 (80+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase7_16 : ∀ k : Fin 84, 10128 ≤ area7 16 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_16_from0 ⟨0, by decide⟩
  · exact area7_16_from0 ⟨1, by decide⟩
  · exact area7_16_from0 ⟨2, by decide⟩
  · exact area7_16_from0 ⟨3, by decide⟩
  · exact area7_16_from4 ⟨0, by decide⟩
  · exact area7_16_from4 ⟨1, by decide⟩
  · exact area7_16_from4 ⟨2, by decide⟩
  · exact area7_16_from4 ⟨3, by decide⟩
  · exact area7_16_from8 ⟨0, by decide⟩
  · exact area7_16_from8 ⟨1, by decide⟩
  · exact area7_16_from8 ⟨2, by decide⟩
  · exact area7_16_from8 ⟨3, by decide⟩
  · exact area7_16_from12 ⟨0, by decide⟩
  · exact area7_16_from12 ⟨1, by decide⟩
  · exact area7_16_from12 ⟨2, by decide⟩
  · exact area7_16_from12 ⟨3, by decide⟩
  · exact area7_16_from16 ⟨0, by decide⟩
  · exact area7_16_from16 ⟨1, by decide⟩
  · exact area7_16_from16 ⟨2, by decide⟩
  · exact area7_16_from16 ⟨3, by decide⟩
  · exact area7_16_from20 ⟨0, by decide⟩
  · exact area7_16_from20 ⟨1, by decide⟩
  · exact area7_16_from20 ⟨2, by decide⟩
  · exact area7_16_from20 ⟨3, by decide⟩
  · exact area7_16_from24 ⟨0, by decide⟩
  · exact area7_16_from24 ⟨1, by decide⟩
  · exact area7_16_from24 ⟨2, by decide⟩
  · exact area7_16_from24 ⟨3, by decide⟩
  · exact area7_16_from28 ⟨0, by decide⟩
  · exact area7_16_from28 ⟨1, by decide⟩
  · exact area7_16_from28 ⟨2, by decide⟩
  · exact area7_16_from28 ⟨3, by decide⟩
  · exact area7_16_from32 ⟨0, by decide⟩
  · exact area7_16_from32 ⟨1, by decide⟩
  · exact area7_16_from32 ⟨2, by decide⟩
  · exact area7_16_from32 ⟨3, by decide⟩
  · exact area7_16_from36 ⟨0, by decide⟩
  · exact area7_16_from36 ⟨1, by decide⟩
  · exact area7_16_from36 ⟨2, by decide⟩
  · exact area7_16_from36 ⟨3, by decide⟩
  · exact area7_16_from40 ⟨0, by decide⟩
  · exact area7_16_from40 ⟨1, by decide⟩
  · exact area7_16_from40 ⟨2, by decide⟩
  · exact area7_16_from40 ⟨3, by decide⟩
  · exact area7_16_from44 ⟨0, by decide⟩
  · exact area7_16_from44 ⟨1, by decide⟩
  · exact area7_16_from44 ⟨2, by decide⟩
  · exact area7_16_from44 ⟨3, by decide⟩
  · exact area7_16_from48 ⟨0, by decide⟩
  · exact area7_16_from48 ⟨1, by decide⟩
  · exact area7_16_from48 ⟨2, by decide⟩
  · exact area7_16_from48 ⟨3, by decide⟩
  · exact area7_16_from52 ⟨0, by decide⟩
  · exact area7_16_from52 ⟨1, by decide⟩
  · exact area7_16_from52 ⟨2, by decide⟩
  · exact area7_16_from52 ⟨3, by decide⟩
  · exact area7_16_from56 ⟨0, by decide⟩
  · exact area7_16_from56 ⟨1, by decide⟩
  · exact area7_16_from56 ⟨2, by decide⟩
  · exact area7_16_from56 ⟨3, by decide⟩
  · exact area7_16_from60 ⟨0, by decide⟩
  · exact area7_16_from60 ⟨1, by decide⟩
  · exact area7_16_from60 ⟨2, by decide⟩
  · exact area7_16_from60 ⟨3, by decide⟩
  · exact area7_16_from64 ⟨0, by decide⟩
  · exact area7_16_from64 ⟨1, by decide⟩
  · exact area7_16_from64 ⟨2, by decide⟩
  · exact area7_16_from64 ⟨3, by decide⟩
  · exact area7_16_from68 ⟨0, by decide⟩
  · exact area7_16_from68 ⟨1, by decide⟩
  · exact area7_16_from68 ⟨2, by decide⟩
  · exact area7_16_from68 ⟨3, by decide⟩
  · exact area7_16_from72 ⟨0, by decide⟩
  · exact area7_16_from72 ⟨1, by decide⟩
  · exact area7_16_from72 ⟨2, by decide⟩
  · exact area7_16_from72 ⟨3, by decide⟩
  · exact area7_16_from76 ⟨0, by decide⟩
  · exact area7_16_from76 ⟨1, by decide⟩
  · exact area7_16_from76 ⟨2, by decide⟩
  · exact area7_16_from76 ⟨3, by decide⟩
  · exact area7_16_from80 ⟨0, by decide⟩
  · exact area7_16_from80 ⟨1, by decide⟩
  · exact area7_16_from80 ⟨2, by decide⟩
  · exact area7_16_from80 ⟨3, by decide⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from0 : ∀ j : Fin 4, 10128 ≤ area7 17 (0+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from4 : ∀ j : Fin 4, 10128 ≤ area7 17 (4+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from8 : ∀ j : Fin 4, 10128 ≤ area7 17 (8+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from12 : ∀ j : Fin 4, 10128 ≤ area7 17 (12+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from16 : ∀ j : Fin 4, 10128 ≤ area7 17 (16+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from20 : ∀ j : Fin 4, 10128 ≤ area7 17 (20+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from24 : ∀ j : Fin 4, 10128 ≤ area7 17 (24+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from28 : ∀ j : Fin 4, 10128 ≤ area7 17 (28+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from32 : ∀ j : Fin 4, 10128 ≤ area7 17 (32+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from36 : ∀ j : Fin 4, 10128 ≤ area7 17 (36+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from40 : ∀ j : Fin 4, 10128 ≤ area7 17 (40+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from44 : ∀ j : Fin 4, 10128 ≤ area7 17 (44+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from48 : ∀ j : Fin 4, 10128 ≤ area7 17 (48+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from52 : ∀ j : Fin 4, 10128 ≤ area7 17 (52+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from56 : ∀ j : Fin 4, 10128 ≤ area7 17 (56+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from60 : ∀ j : Fin 4, 10128 ≤ area7 17 (60+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from64 : ∀ j : Fin 4, 10128 ≤ area7 17 (64+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from68 : ∀ j : Fin 4, 10128 ≤ area7 17 (68+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from72 : ∀ j : Fin 4, 10128 ≤ area7 17 (72+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from76 : ∀ j : Fin 4, 10128 ≤ area7 17 (76+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from80 : ∀ j : Fin 4, 10128 ≤ area7 17 (80+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase7_17 : ∀ k : Fin 84, 10128 ≤ area7 17 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_17_from0 ⟨0, by decide⟩
  · exact area7_17_from0 ⟨1, by decide⟩
  · exact area7_17_from0 ⟨2, by decide⟩
  · exact area7_17_from0 ⟨3, by decide⟩
  · exact area7_17_from4 ⟨0, by decide⟩
  · exact area7_17_from4 ⟨1, by decide⟩
  · exact area7_17_from4 ⟨2, by decide⟩
  · exact area7_17_from4 ⟨3, by decide⟩
  · exact area7_17_from8 ⟨0, by decide⟩
  · exact area7_17_from8 ⟨1, by decide⟩
  · exact area7_17_from8 ⟨2, by decide⟩
  · exact area7_17_from8 ⟨3, by decide⟩
  · exact area7_17_from12 ⟨0, by decide⟩
  · exact area7_17_from12 ⟨1, by decide⟩
  · exact area7_17_from12 ⟨2, by decide⟩
  · exact area7_17_from12 ⟨3, by decide⟩
  · exact area7_17_from16 ⟨0, by decide⟩
  · exact area7_17_from16 ⟨1, by decide⟩
  · exact area7_17_from16 ⟨2, by decide⟩
  · exact area7_17_from16 ⟨3, by decide⟩
  · exact area7_17_from20 ⟨0, by decide⟩
  · exact area7_17_from20 ⟨1, by decide⟩
  · exact area7_17_from20 ⟨2, by decide⟩
  · exact area7_17_from20 ⟨3, by decide⟩
  · exact area7_17_from24 ⟨0, by decide⟩
  · exact area7_17_from24 ⟨1, by decide⟩
  · exact area7_17_from24 ⟨2, by decide⟩
  · exact area7_17_from24 ⟨3, by decide⟩
  · exact area7_17_from28 ⟨0, by decide⟩
  · exact area7_17_from28 ⟨1, by decide⟩
  · exact area7_17_from28 ⟨2, by decide⟩
  · exact area7_17_from28 ⟨3, by decide⟩
  · exact area7_17_from32 ⟨0, by decide⟩
  · exact area7_17_from32 ⟨1, by decide⟩
  · exact area7_17_from32 ⟨2, by decide⟩
  · exact area7_17_from32 ⟨3, by decide⟩
  · exact area7_17_from36 ⟨0, by decide⟩
  · exact area7_17_from36 ⟨1, by decide⟩
  · exact area7_17_from36 ⟨2, by decide⟩
  · exact area7_17_from36 ⟨3, by decide⟩
  · exact area7_17_from40 ⟨0, by decide⟩
  · exact area7_17_from40 ⟨1, by decide⟩
  · exact area7_17_from40 ⟨2, by decide⟩
  · exact area7_17_from40 ⟨3, by decide⟩
  · exact area7_17_from44 ⟨0, by decide⟩
  · exact area7_17_from44 ⟨1, by decide⟩
  · exact area7_17_from44 ⟨2, by decide⟩
  · exact area7_17_from44 ⟨3, by decide⟩
  · exact area7_17_from48 ⟨0, by decide⟩
  · exact area7_17_from48 ⟨1, by decide⟩
  · exact area7_17_from48 ⟨2, by decide⟩
  · exact area7_17_from48 ⟨3, by decide⟩
  · exact area7_17_from52 ⟨0, by decide⟩
  · exact area7_17_from52 ⟨1, by decide⟩
  · exact area7_17_from52 ⟨2, by decide⟩
  · exact area7_17_from52 ⟨3, by decide⟩
  · exact area7_17_from56 ⟨0, by decide⟩
  · exact area7_17_from56 ⟨1, by decide⟩
  · exact area7_17_from56 ⟨2, by decide⟩
  · exact area7_17_from56 ⟨3, by decide⟩
  · exact area7_17_from60 ⟨0, by decide⟩
  · exact area7_17_from60 ⟨1, by decide⟩
  · exact area7_17_from60 ⟨2, by decide⟩
  · exact area7_17_from60 ⟨3, by decide⟩
  · exact area7_17_from64 ⟨0, by decide⟩
  · exact area7_17_from64 ⟨1, by decide⟩
  · exact area7_17_from64 ⟨2, by decide⟩
  · exact area7_17_from64 ⟨3, by decide⟩
  · exact area7_17_from68 ⟨0, by decide⟩
  · exact area7_17_from68 ⟨1, by decide⟩
  · exact area7_17_from68 ⟨2, by decide⟩
  · exact area7_17_from68 ⟨3, by decide⟩
  · exact area7_17_from72 ⟨0, by decide⟩
  · exact area7_17_from72 ⟨1, by decide⟩
  · exact area7_17_from72 ⟨2, by decide⟩
  · exact area7_17_from72 ⟨3, by decide⟩
  · exact area7_17_from76 ⟨0, by decide⟩
  · exact area7_17_from76 ⟨1, by decide⟩
  · exact area7_17_from76 ⟨2, by decide⟩
  · exact area7_17_from76 ⟨3, by decide⟩
  · exact area7_17_from80 ⟨0, by decide⟩
  · exact area7_17_from80 ⟨1, by decide⟩
  · exact area7_17_from80 ⟨2, by decide⟩
  · exact area7_17_from80 ⟨3, by decide⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from0 : ∀ j : Fin 4, 10128 ≤ area7 18 (0+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from4 : ∀ j : Fin 4, 10128 ≤ area7 18 (4+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from8 : ∀ j : Fin 4, 10128 ≤ area7 18 (8+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from12 : ∀ j : Fin 4, 10128 ≤ area7 18 (12+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from16 : ∀ j : Fin 4, 10128 ≤ area7 18 (16+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from20 : ∀ j : Fin 4, 10128 ≤ area7 18 (20+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from24 : ∀ j : Fin 4, 10128 ≤ area7 18 (24+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from28 : ∀ j : Fin 4, 10128 ≤ area7 18 (28+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from32 : ∀ j : Fin 4, 10128 ≤ area7 18 (32+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from36 : ∀ j : Fin 4, 10128 ≤ area7 18 (36+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from40 : ∀ j : Fin 4, 10128 ≤ area7 18 (40+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from44 : ∀ j : Fin 4, 10128 ≤ area7 18 (44+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from48 : ∀ j : Fin 4, 10128 ≤ area7 18 (48+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from52 : ∀ j : Fin 4, 10128 ≤ area7 18 (52+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from56 : ∀ j : Fin 4, 10128 ≤ area7 18 (56+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from60 : ∀ j : Fin 4, 10128 ≤ area7 18 (60+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from64 : ∀ j : Fin 4, 10128 ≤ area7 18 (64+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from68 : ∀ j : Fin 4, 10128 ≤ area7 18 (68+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from72 : ∀ j : Fin 4, 10128 ≤ area7 18 (72+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from76 : ∀ j : Fin 4, 10128 ≤ area7 18 (76+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from80 : ∀ j : Fin 4, 10128 ≤ area7 18 (80+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase7_18 : ∀ k : Fin 84, 10128 ≤ area7 18 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_18_from0 ⟨0, by decide⟩
  · exact area7_18_from0 ⟨1, by decide⟩
  · exact area7_18_from0 ⟨2, by decide⟩
  · exact area7_18_from0 ⟨3, by decide⟩
  · exact area7_18_from4 ⟨0, by decide⟩
  · exact area7_18_from4 ⟨1, by decide⟩
  · exact area7_18_from4 ⟨2, by decide⟩
  · exact area7_18_from4 ⟨3, by decide⟩
  · exact area7_18_from8 ⟨0, by decide⟩
  · exact area7_18_from8 ⟨1, by decide⟩
  · exact area7_18_from8 ⟨2, by decide⟩
  · exact area7_18_from8 ⟨3, by decide⟩
  · exact area7_18_from12 ⟨0, by decide⟩
  · exact area7_18_from12 ⟨1, by decide⟩
  · exact area7_18_from12 ⟨2, by decide⟩
  · exact area7_18_from12 ⟨3, by decide⟩
  · exact area7_18_from16 ⟨0, by decide⟩
  · exact area7_18_from16 ⟨1, by decide⟩
  · exact area7_18_from16 ⟨2, by decide⟩
  · exact area7_18_from16 ⟨3, by decide⟩
  · exact area7_18_from20 ⟨0, by decide⟩
  · exact area7_18_from20 ⟨1, by decide⟩
  · exact area7_18_from20 ⟨2, by decide⟩
  · exact area7_18_from20 ⟨3, by decide⟩
  · exact area7_18_from24 ⟨0, by decide⟩
  · exact area7_18_from24 ⟨1, by decide⟩
  · exact area7_18_from24 ⟨2, by decide⟩
  · exact area7_18_from24 ⟨3, by decide⟩
  · exact area7_18_from28 ⟨0, by decide⟩
  · exact area7_18_from28 ⟨1, by decide⟩
  · exact area7_18_from28 ⟨2, by decide⟩
  · exact area7_18_from28 ⟨3, by decide⟩
  · exact area7_18_from32 ⟨0, by decide⟩
  · exact area7_18_from32 ⟨1, by decide⟩
  · exact area7_18_from32 ⟨2, by decide⟩
  · exact area7_18_from32 ⟨3, by decide⟩
  · exact area7_18_from36 ⟨0, by decide⟩
  · exact area7_18_from36 ⟨1, by decide⟩
  · exact area7_18_from36 ⟨2, by decide⟩
  · exact area7_18_from36 ⟨3, by decide⟩
  · exact area7_18_from40 ⟨0, by decide⟩
  · exact area7_18_from40 ⟨1, by decide⟩
  · exact area7_18_from40 ⟨2, by decide⟩
  · exact area7_18_from40 ⟨3, by decide⟩
  · exact area7_18_from44 ⟨0, by decide⟩
  · exact area7_18_from44 ⟨1, by decide⟩
  · exact area7_18_from44 ⟨2, by decide⟩
  · exact area7_18_from44 ⟨3, by decide⟩
  · exact area7_18_from48 ⟨0, by decide⟩
  · exact area7_18_from48 ⟨1, by decide⟩
  · exact area7_18_from48 ⟨2, by decide⟩
  · exact area7_18_from48 ⟨3, by decide⟩
  · exact area7_18_from52 ⟨0, by decide⟩
  · exact area7_18_from52 ⟨1, by decide⟩
  · exact area7_18_from52 ⟨2, by decide⟩
  · exact area7_18_from52 ⟨3, by decide⟩
  · exact area7_18_from56 ⟨0, by decide⟩
  · exact area7_18_from56 ⟨1, by decide⟩
  · exact area7_18_from56 ⟨2, by decide⟩
  · exact area7_18_from56 ⟨3, by decide⟩
  · exact area7_18_from60 ⟨0, by decide⟩
  · exact area7_18_from60 ⟨1, by decide⟩
  · exact area7_18_from60 ⟨2, by decide⟩
  · exact area7_18_from60 ⟨3, by decide⟩
  · exact area7_18_from64 ⟨0, by decide⟩
  · exact area7_18_from64 ⟨1, by decide⟩
  · exact area7_18_from64 ⟨2, by decide⟩
  · exact area7_18_from64 ⟨3, by decide⟩
  · exact area7_18_from68 ⟨0, by decide⟩
  · exact area7_18_from68 ⟨1, by decide⟩
  · exact area7_18_from68 ⟨2, by decide⟩
  · exact area7_18_from68 ⟨3, by decide⟩
  · exact area7_18_from72 ⟨0, by decide⟩
  · exact area7_18_from72 ⟨1, by decide⟩
  · exact area7_18_from72 ⟨2, by decide⟩
  · exact area7_18_from72 ⟨3, by decide⟩
  · exact area7_18_from76 ⟨0, by decide⟩
  · exact area7_18_from76 ⟨1, by decide⟩
  · exact area7_18_from76 ⟨2, by decide⟩
  · exact area7_18_from76 ⟨3, by decide⟩
  · exact area7_18_from80 ⟨0, by decide⟩
  · exact area7_18_from80 ⟨1, by decide⟩
  · exact area7_18_from80 ⟨2, by decide⟩
  · exact area7_18_from80 ⟨3, by decide⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from0 : ∀ j : Fin 4, 10128 ≤ area7 19 (0+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from4 : ∀ j : Fin 4, 10128 ≤ area7 19 (4+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from8 : ∀ j : Fin 4, 10128 ≤ area7 19 (8+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from12 : ∀ j : Fin 4, 10128 ≤ area7 19 (12+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from16 : ∀ j : Fin 4, 10128 ≤ area7 19 (16+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from20 : ∀ j : Fin 4, 10128 ≤ area7 19 (20+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from24 : ∀ j : Fin 4, 10128 ≤ area7 19 (24+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from28 : ∀ j : Fin 4, 10128 ≤ area7 19 (28+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from32 : ∀ j : Fin 4, 10128 ≤ area7 19 (32+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from36 : ∀ j : Fin 4, 10128 ≤ area7 19 (36+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from40 : ∀ j : Fin 4, 10128 ≤ area7 19 (40+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from44 : ∀ j : Fin 4, 10128 ≤ area7 19 (44+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from48 : ∀ j : Fin 4, 10128 ≤ area7 19 (48+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from52 : ∀ j : Fin 4, 10128 ≤ area7 19 (52+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from56 : ∀ j : Fin 4, 10128 ≤ area7 19 (56+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from60 : ∀ j : Fin 4, 10128 ≤ area7 19 (60+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from64 : ∀ j : Fin 4, 10128 ≤ area7 19 (64+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from68 : ∀ j : Fin 4, 10128 ≤ area7 19 (68+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from72 : ∀ j : Fin 4, 10128 ≤ area7 19 (72+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from76 : ∀ j : Fin 4, 10128 ≤ area7 19 (76+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from80 : ∀ j : Fin 4, 10128 ≤ area7 19 (80+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase7_19 : ∀ k : Fin 84, 10128 ≤ area7 19 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_19_from0 ⟨0, by decide⟩
  · exact area7_19_from0 ⟨1, by decide⟩
  · exact area7_19_from0 ⟨2, by decide⟩
  · exact area7_19_from0 ⟨3, by decide⟩
  · exact area7_19_from4 ⟨0, by decide⟩
  · exact area7_19_from4 ⟨1, by decide⟩
  · exact area7_19_from4 ⟨2, by decide⟩
  · exact area7_19_from4 ⟨3, by decide⟩
  · exact area7_19_from8 ⟨0, by decide⟩
  · exact area7_19_from8 ⟨1, by decide⟩
  · exact area7_19_from8 ⟨2, by decide⟩
  · exact area7_19_from8 ⟨3, by decide⟩
  · exact area7_19_from12 ⟨0, by decide⟩
  · exact area7_19_from12 ⟨1, by decide⟩
  · exact area7_19_from12 ⟨2, by decide⟩
  · exact area7_19_from12 ⟨3, by decide⟩
  · exact area7_19_from16 ⟨0, by decide⟩
  · exact area7_19_from16 ⟨1, by decide⟩
  · exact area7_19_from16 ⟨2, by decide⟩
  · exact area7_19_from16 ⟨3, by decide⟩
  · exact area7_19_from20 ⟨0, by decide⟩
  · exact area7_19_from20 ⟨1, by decide⟩
  · exact area7_19_from20 ⟨2, by decide⟩
  · exact area7_19_from20 ⟨3, by decide⟩
  · exact area7_19_from24 ⟨0, by decide⟩
  · exact area7_19_from24 ⟨1, by decide⟩
  · exact area7_19_from24 ⟨2, by decide⟩
  · exact area7_19_from24 ⟨3, by decide⟩
  · exact area7_19_from28 ⟨0, by decide⟩
  · exact area7_19_from28 ⟨1, by decide⟩
  · exact area7_19_from28 ⟨2, by decide⟩
  · exact area7_19_from28 ⟨3, by decide⟩
  · exact area7_19_from32 ⟨0, by decide⟩
  · exact area7_19_from32 ⟨1, by decide⟩
  · exact area7_19_from32 ⟨2, by decide⟩
  · exact area7_19_from32 ⟨3, by decide⟩
  · exact area7_19_from36 ⟨0, by decide⟩
  · exact area7_19_from36 ⟨1, by decide⟩
  · exact area7_19_from36 ⟨2, by decide⟩
  · exact area7_19_from36 ⟨3, by decide⟩
  · exact area7_19_from40 ⟨0, by decide⟩
  · exact area7_19_from40 ⟨1, by decide⟩
  · exact area7_19_from40 ⟨2, by decide⟩
  · exact area7_19_from40 ⟨3, by decide⟩
  · exact area7_19_from44 ⟨0, by decide⟩
  · exact area7_19_from44 ⟨1, by decide⟩
  · exact area7_19_from44 ⟨2, by decide⟩
  · exact area7_19_from44 ⟨3, by decide⟩
  · exact area7_19_from48 ⟨0, by decide⟩
  · exact area7_19_from48 ⟨1, by decide⟩
  · exact area7_19_from48 ⟨2, by decide⟩
  · exact area7_19_from48 ⟨3, by decide⟩
  · exact area7_19_from52 ⟨0, by decide⟩
  · exact area7_19_from52 ⟨1, by decide⟩
  · exact area7_19_from52 ⟨2, by decide⟩
  · exact area7_19_from52 ⟨3, by decide⟩
  · exact area7_19_from56 ⟨0, by decide⟩
  · exact area7_19_from56 ⟨1, by decide⟩
  · exact area7_19_from56 ⟨2, by decide⟩
  · exact area7_19_from56 ⟨3, by decide⟩
  · exact area7_19_from60 ⟨0, by decide⟩
  · exact area7_19_from60 ⟨1, by decide⟩
  · exact area7_19_from60 ⟨2, by decide⟩
  · exact area7_19_from60 ⟨3, by decide⟩
  · exact area7_19_from64 ⟨0, by decide⟩
  · exact area7_19_from64 ⟨1, by decide⟩
  · exact area7_19_from64 ⟨2, by decide⟩
  · exact area7_19_from64 ⟨3, by decide⟩
  · exact area7_19_from68 ⟨0, by decide⟩
  · exact area7_19_from68 ⟨1, by decide⟩
  · exact area7_19_from68 ⟨2, by decide⟩
  · exact area7_19_from68 ⟨3, by decide⟩
  · exact area7_19_from72 ⟨0, by decide⟩
  · exact area7_19_from72 ⟨1, by decide⟩
  · exact area7_19_from72 ⟨2, by decide⟩
  · exact area7_19_from72 ⟨3, by decide⟩
  · exact area7_19_from76 ⟨0, by decide⟩
  · exact area7_19_from76 ⟨1, by decide⟩
  · exact area7_19_from76 ⟨2, by decide⟩
  · exact area7_19_from76 ⟨3, by decide⟩
  · exact area7_19_from80 ⟨0, by decide⟩
  · exact area7_19_from80 ⟨1, by decide⟩
  · exact area7_19_from80 ⟨2, by decide⟩
  · exact area7_19_from80 ⟨3, by decide⟩
end EHP.Certificates.PairedFirstDerivative
end
section
namespace EHP.Certificates.PairedFirstDerivative
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from0 : ∀ j : Fin 4, 10128 ≤ area7 20 (0+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from4 : ∀ j : Fin 4, 10128 ≤ area7 20 (4+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from8 : ∀ j : Fin 4, 10128 ≤ area7 20 (8+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from12 : ∀ j : Fin 4, 10128 ≤ area7 20 (12+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from16 : ∀ j : Fin 4, 10128 ≤ area7 20 (16+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from20 : ∀ j : Fin 4, 10128 ≤ area7 20 (20+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from24 : ∀ j : Fin 4, 10128 ≤ area7 20 (24+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from28 : ∀ j : Fin 4, 10128 ≤ area7 20 (28+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from32 : ∀ j : Fin 4, 10128 ≤ area7 20 (32+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from36 : ∀ j : Fin 4, 10128 ≤ area7 20 (36+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from40 : ∀ j : Fin 4, 10128 ≤ area7 20 (40+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from44 : ∀ j : Fin 4, 10128 ≤ area7 20 (44+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from48 : ∀ j : Fin 4, 10128 ≤ area7 20 (48+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from52 : ∀ j : Fin 4, 10128 ≤ area7 20 (52+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from56 : ∀ j : Fin 4, 10128 ≤ area7 20 (56+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from60 : ∀ j : Fin 4, 10128 ≤ area7 20 (60+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from64 : ∀ j : Fin 4, 10128 ≤ area7 20 (64+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from68 : ∀ j : Fin 4, 10128 ≤ area7 20 (68+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from72 : ∀ j : Fin 4, 10128 ≤ area7 20 (72+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from76 : ∀ j : Fin 4, 10128 ≤ area7 20 (76+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from80 : ∀ j : Fin 4, 10128 ≤ area7 20 (80+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase7_20 : ∀ k : Fin 84, 10128 ≤ area7 20 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_20_from0 ⟨0, by decide⟩
  · exact area7_20_from0 ⟨1, by decide⟩
  · exact area7_20_from0 ⟨2, by decide⟩
  · exact area7_20_from0 ⟨3, by decide⟩
  · exact area7_20_from4 ⟨0, by decide⟩
  · exact area7_20_from4 ⟨1, by decide⟩
  · exact area7_20_from4 ⟨2, by decide⟩
  · exact area7_20_from4 ⟨3, by decide⟩
  · exact area7_20_from8 ⟨0, by decide⟩
  · exact area7_20_from8 ⟨1, by decide⟩
  · exact area7_20_from8 ⟨2, by decide⟩
  · exact area7_20_from8 ⟨3, by decide⟩
  · exact area7_20_from12 ⟨0, by decide⟩
  · exact area7_20_from12 ⟨1, by decide⟩
  · exact area7_20_from12 ⟨2, by decide⟩
  · exact area7_20_from12 ⟨3, by decide⟩
  · exact area7_20_from16 ⟨0, by decide⟩
  · exact area7_20_from16 ⟨1, by decide⟩
  · exact area7_20_from16 ⟨2, by decide⟩
  · exact area7_20_from16 ⟨3, by decide⟩
  · exact area7_20_from20 ⟨0, by decide⟩
  · exact area7_20_from20 ⟨1, by decide⟩
  · exact area7_20_from20 ⟨2, by decide⟩
  · exact area7_20_from20 ⟨3, by decide⟩
  · exact area7_20_from24 ⟨0, by decide⟩
  · exact area7_20_from24 ⟨1, by decide⟩
  · exact area7_20_from24 ⟨2, by decide⟩
  · exact area7_20_from24 ⟨3, by decide⟩
  · exact area7_20_from28 ⟨0, by decide⟩
  · exact area7_20_from28 ⟨1, by decide⟩
  · exact area7_20_from28 ⟨2, by decide⟩
  · exact area7_20_from28 ⟨3, by decide⟩
  · exact area7_20_from32 ⟨0, by decide⟩
  · exact area7_20_from32 ⟨1, by decide⟩
  · exact area7_20_from32 ⟨2, by decide⟩
  · exact area7_20_from32 ⟨3, by decide⟩
  · exact area7_20_from36 ⟨0, by decide⟩
  · exact area7_20_from36 ⟨1, by decide⟩
  · exact area7_20_from36 ⟨2, by decide⟩
  · exact area7_20_from36 ⟨3, by decide⟩
  · exact area7_20_from40 ⟨0, by decide⟩
  · exact area7_20_from40 ⟨1, by decide⟩
  · exact area7_20_from40 ⟨2, by decide⟩
  · exact area7_20_from40 ⟨3, by decide⟩
  · exact area7_20_from44 ⟨0, by decide⟩
  · exact area7_20_from44 ⟨1, by decide⟩
  · exact area7_20_from44 ⟨2, by decide⟩
  · exact area7_20_from44 ⟨3, by decide⟩
  · exact area7_20_from48 ⟨0, by decide⟩
  · exact area7_20_from48 ⟨1, by decide⟩
  · exact area7_20_from48 ⟨2, by decide⟩
  · exact area7_20_from48 ⟨3, by decide⟩
  · exact area7_20_from52 ⟨0, by decide⟩
  · exact area7_20_from52 ⟨1, by decide⟩
  · exact area7_20_from52 ⟨2, by decide⟩
  · exact area7_20_from52 ⟨3, by decide⟩
  · exact area7_20_from56 ⟨0, by decide⟩
  · exact area7_20_from56 ⟨1, by decide⟩
  · exact area7_20_from56 ⟨2, by decide⟩
  · exact area7_20_from56 ⟨3, by decide⟩
  · exact area7_20_from60 ⟨0, by decide⟩
  · exact area7_20_from60 ⟨1, by decide⟩
  · exact area7_20_from60 ⟨2, by decide⟩
  · exact area7_20_from60 ⟨3, by decide⟩
  · exact area7_20_from64 ⟨0, by decide⟩
  · exact area7_20_from64 ⟨1, by decide⟩
  · exact area7_20_from64 ⟨2, by decide⟩
  · exact area7_20_from64 ⟨3, by decide⟩
  · exact area7_20_from68 ⟨0, by decide⟩
  · exact area7_20_from68 ⟨1, by decide⟩
  · exact area7_20_from68 ⟨2, by decide⟩
  · exact area7_20_from68 ⟨3, by decide⟩
  · exact area7_20_from72 ⟨0, by decide⟩
  · exact area7_20_from72 ⟨1, by decide⟩
  · exact area7_20_from72 ⟨2, by decide⟩
  · exact area7_20_from72 ⟨3, by decide⟩
  · exact area7_20_from76 ⟨0, by decide⟩
  · exact area7_20_from76 ⟨1, by decide⟩
  · exact area7_20_from76 ⟨2, by decide⟩
  · exact area7_20_from76 ⟨3, by decide⟩
  · exact area7_20_from80 ⟨0, by decide⟩
  · exact area7_20_from80 ⟨1, by decide⟩
  · exact area7_20_from80 ⟨2, by decide⟩
  · exact area7_20_from80 ⟨3, by decide⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from0 : ∀ j : Fin 4, 10128 ≤ area7 21 (0+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from4 : ∀ j : Fin 4, 10128 ≤ area7 21 (4+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from8 : ∀ j : Fin 4, 10128 ≤ area7 21 (8+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from12 : ∀ j : Fin 4, 10128 ≤ area7 21 (12+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from16 : ∀ j : Fin 4, 10128 ≤ area7 21 (16+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from20 : ∀ j : Fin 4, 10128 ≤ area7 21 (20+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from24 : ∀ j : Fin 4, 10128 ≤ area7 21 (24+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from28 : ∀ j : Fin 4, 10128 ≤ area7 21 (28+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from32 : ∀ j : Fin 4, 10128 ≤ area7 21 (32+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from36 : ∀ j : Fin 4, 10128 ≤ area7 21 (36+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from40 : ∀ j : Fin 4, 10128 ≤ area7 21 (40+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from44 : ∀ j : Fin 4, 10128 ≤ area7 21 (44+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from48 : ∀ j : Fin 4, 10128 ≤ area7 21 (48+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from52 : ∀ j : Fin 4, 10128 ≤ area7 21 (52+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from56 : ∀ j : Fin 4, 10128 ≤ area7 21 (56+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from60 : ∀ j : Fin 4, 10128 ≤ area7 21 (60+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from64 : ∀ j : Fin 4, 10128 ≤ area7 21 (64+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from68 : ∀ j : Fin 4, 10128 ≤ area7 21 (68+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from72 : ∀ j : Fin 4, 10128 ≤ area7 21 (72+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from76 : ∀ j : Fin 4, 10128 ≤ area7 21 (76+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from80 : ∀ j : Fin 4, 10128 ≤ area7 21 (80+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase7_21 : ∀ k : Fin 84, 10128 ≤ area7 21 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_21_from0 ⟨0, by decide⟩
  · exact area7_21_from0 ⟨1, by decide⟩
  · exact area7_21_from0 ⟨2, by decide⟩
  · exact area7_21_from0 ⟨3, by decide⟩
  · exact area7_21_from4 ⟨0, by decide⟩
  · exact area7_21_from4 ⟨1, by decide⟩
  · exact area7_21_from4 ⟨2, by decide⟩
  · exact area7_21_from4 ⟨3, by decide⟩
  · exact area7_21_from8 ⟨0, by decide⟩
  · exact area7_21_from8 ⟨1, by decide⟩
  · exact area7_21_from8 ⟨2, by decide⟩
  · exact area7_21_from8 ⟨3, by decide⟩
  · exact area7_21_from12 ⟨0, by decide⟩
  · exact area7_21_from12 ⟨1, by decide⟩
  · exact area7_21_from12 ⟨2, by decide⟩
  · exact area7_21_from12 ⟨3, by decide⟩
  · exact area7_21_from16 ⟨0, by decide⟩
  · exact area7_21_from16 ⟨1, by decide⟩
  · exact area7_21_from16 ⟨2, by decide⟩
  · exact area7_21_from16 ⟨3, by decide⟩
  · exact area7_21_from20 ⟨0, by decide⟩
  · exact area7_21_from20 ⟨1, by decide⟩
  · exact area7_21_from20 ⟨2, by decide⟩
  · exact area7_21_from20 ⟨3, by decide⟩
  · exact area7_21_from24 ⟨0, by decide⟩
  · exact area7_21_from24 ⟨1, by decide⟩
  · exact area7_21_from24 ⟨2, by decide⟩
  · exact area7_21_from24 ⟨3, by decide⟩
  · exact area7_21_from28 ⟨0, by decide⟩
  · exact area7_21_from28 ⟨1, by decide⟩
  · exact area7_21_from28 ⟨2, by decide⟩
  · exact area7_21_from28 ⟨3, by decide⟩
  · exact area7_21_from32 ⟨0, by decide⟩
  · exact area7_21_from32 ⟨1, by decide⟩
  · exact area7_21_from32 ⟨2, by decide⟩
  · exact area7_21_from32 ⟨3, by decide⟩
  · exact area7_21_from36 ⟨0, by decide⟩
  · exact area7_21_from36 ⟨1, by decide⟩
  · exact area7_21_from36 ⟨2, by decide⟩
  · exact area7_21_from36 ⟨3, by decide⟩
  · exact area7_21_from40 ⟨0, by decide⟩
  · exact area7_21_from40 ⟨1, by decide⟩
  · exact area7_21_from40 ⟨2, by decide⟩
  · exact area7_21_from40 ⟨3, by decide⟩
  · exact area7_21_from44 ⟨0, by decide⟩
  · exact area7_21_from44 ⟨1, by decide⟩
  · exact area7_21_from44 ⟨2, by decide⟩
  · exact area7_21_from44 ⟨3, by decide⟩
  · exact area7_21_from48 ⟨0, by decide⟩
  · exact area7_21_from48 ⟨1, by decide⟩
  · exact area7_21_from48 ⟨2, by decide⟩
  · exact area7_21_from48 ⟨3, by decide⟩
  · exact area7_21_from52 ⟨0, by decide⟩
  · exact area7_21_from52 ⟨1, by decide⟩
  · exact area7_21_from52 ⟨2, by decide⟩
  · exact area7_21_from52 ⟨3, by decide⟩
  · exact area7_21_from56 ⟨0, by decide⟩
  · exact area7_21_from56 ⟨1, by decide⟩
  · exact area7_21_from56 ⟨2, by decide⟩
  · exact area7_21_from56 ⟨3, by decide⟩
  · exact area7_21_from60 ⟨0, by decide⟩
  · exact area7_21_from60 ⟨1, by decide⟩
  · exact area7_21_from60 ⟨2, by decide⟩
  · exact area7_21_from60 ⟨3, by decide⟩
  · exact area7_21_from64 ⟨0, by decide⟩
  · exact area7_21_from64 ⟨1, by decide⟩
  · exact area7_21_from64 ⟨2, by decide⟩
  · exact area7_21_from64 ⟨3, by decide⟩
  · exact area7_21_from68 ⟨0, by decide⟩
  · exact area7_21_from68 ⟨1, by decide⟩
  · exact area7_21_from68 ⟨2, by decide⟩
  · exact area7_21_from68 ⟨3, by decide⟩
  · exact area7_21_from72 ⟨0, by decide⟩
  · exact area7_21_from72 ⟨1, by decide⟩
  · exact area7_21_from72 ⟨2, by decide⟩
  · exact area7_21_from72 ⟨3, by decide⟩
  · exact area7_21_from76 ⟨0, by decide⟩
  · exact area7_21_from76 ⟨1, by decide⟩
  · exact area7_21_from76 ⟨2, by decide⟩
  · exact area7_21_from76 ⟨3, by decide⟩
  · exact area7_21_from80 ⟨0, by decide⟩
  · exact area7_21_from80 ⟨1, by decide⟩
  · exact area7_21_from80 ⟨2, by decide⟩
  · exact area7_21_from80 ⟨3, by decide⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from0 : ∀ j : Fin 4, 10128 ≤ area7 22 (0+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from4 : ∀ j : Fin 4, 10128 ≤ area7 22 (4+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from8 : ∀ j : Fin 4, 10128 ≤ area7 22 (8+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from12 : ∀ j : Fin 4, 10128 ≤ area7 22 (12+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from16 : ∀ j : Fin 4, 10128 ≤ area7 22 (16+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from20 : ∀ j : Fin 4, 10128 ≤ area7 22 (20+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from24 : ∀ j : Fin 4, 10128 ≤ area7 22 (24+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from28 : ∀ j : Fin 4, 10128 ≤ area7 22 (28+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from32 : ∀ j : Fin 4, 10128 ≤ area7 22 (32+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from36 : ∀ j : Fin 4, 10128 ≤ area7 22 (36+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from40 : ∀ j : Fin 4, 10128 ≤ area7 22 (40+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from44 : ∀ j : Fin 4, 10128 ≤ area7 22 (44+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from48 : ∀ j : Fin 4, 10128 ≤ area7 22 (48+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from52 : ∀ j : Fin 4, 10128 ≤ area7 22 (52+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from56 : ∀ j : Fin 4, 10128 ≤ area7 22 (56+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from60 : ∀ j : Fin 4, 10128 ≤ area7 22 (60+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from64 : ∀ j : Fin 4, 10128 ≤ area7 22 (64+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from68 : ∀ j : Fin 4, 10128 ≤ area7 22 (68+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from72 : ∀ j : Fin 4, 10128 ≤ area7 22 (72+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from76 : ∀ j : Fin 4, 10128 ≤ area7 22 (76+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from80 : ∀ j : Fin 4, 10128 ≤ area7 22 (80+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase7_22 : ∀ k : Fin 84, 10128 ≤ area7 22 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_22_from0 ⟨0, by decide⟩
  · exact area7_22_from0 ⟨1, by decide⟩
  · exact area7_22_from0 ⟨2, by decide⟩
  · exact area7_22_from0 ⟨3, by decide⟩
  · exact area7_22_from4 ⟨0, by decide⟩
  · exact area7_22_from4 ⟨1, by decide⟩
  · exact area7_22_from4 ⟨2, by decide⟩
  · exact area7_22_from4 ⟨3, by decide⟩
  · exact area7_22_from8 ⟨0, by decide⟩
  · exact area7_22_from8 ⟨1, by decide⟩
  · exact area7_22_from8 ⟨2, by decide⟩
  · exact area7_22_from8 ⟨3, by decide⟩
  · exact area7_22_from12 ⟨0, by decide⟩
  · exact area7_22_from12 ⟨1, by decide⟩
  · exact area7_22_from12 ⟨2, by decide⟩
  · exact area7_22_from12 ⟨3, by decide⟩
  · exact area7_22_from16 ⟨0, by decide⟩
  · exact area7_22_from16 ⟨1, by decide⟩
  · exact area7_22_from16 ⟨2, by decide⟩
  · exact area7_22_from16 ⟨3, by decide⟩
  · exact area7_22_from20 ⟨0, by decide⟩
  · exact area7_22_from20 ⟨1, by decide⟩
  · exact area7_22_from20 ⟨2, by decide⟩
  · exact area7_22_from20 ⟨3, by decide⟩
  · exact area7_22_from24 ⟨0, by decide⟩
  · exact area7_22_from24 ⟨1, by decide⟩
  · exact area7_22_from24 ⟨2, by decide⟩
  · exact area7_22_from24 ⟨3, by decide⟩
  · exact area7_22_from28 ⟨0, by decide⟩
  · exact area7_22_from28 ⟨1, by decide⟩
  · exact area7_22_from28 ⟨2, by decide⟩
  · exact area7_22_from28 ⟨3, by decide⟩
  · exact area7_22_from32 ⟨0, by decide⟩
  · exact area7_22_from32 ⟨1, by decide⟩
  · exact area7_22_from32 ⟨2, by decide⟩
  · exact area7_22_from32 ⟨3, by decide⟩
  · exact area7_22_from36 ⟨0, by decide⟩
  · exact area7_22_from36 ⟨1, by decide⟩
  · exact area7_22_from36 ⟨2, by decide⟩
  · exact area7_22_from36 ⟨3, by decide⟩
  · exact area7_22_from40 ⟨0, by decide⟩
  · exact area7_22_from40 ⟨1, by decide⟩
  · exact area7_22_from40 ⟨2, by decide⟩
  · exact area7_22_from40 ⟨3, by decide⟩
  · exact area7_22_from44 ⟨0, by decide⟩
  · exact area7_22_from44 ⟨1, by decide⟩
  · exact area7_22_from44 ⟨2, by decide⟩
  · exact area7_22_from44 ⟨3, by decide⟩
  · exact area7_22_from48 ⟨0, by decide⟩
  · exact area7_22_from48 ⟨1, by decide⟩
  · exact area7_22_from48 ⟨2, by decide⟩
  · exact area7_22_from48 ⟨3, by decide⟩
  · exact area7_22_from52 ⟨0, by decide⟩
  · exact area7_22_from52 ⟨1, by decide⟩
  · exact area7_22_from52 ⟨2, by decide⟩
  · exact area7_22_from52 ⟨3, by decide⟩
  · exact area7_22_from56 ⟨0, by decide⟩
  · exact area7_22_from56 ⟨1, by decide⟩
  · exact area7_22_from56 ⟨2, by decide⟩
  · exact area7_22_from56 ⟨3, by decide⟩
  · exact area7_22_from60 ⟨0, by decide⟩
  · exact area7_22_from60 ⟨1, by decide⟩
  · exact area7_22_from60 ⟨2, by decide⟩
  · exact area7_22_from60 ⟨3, by decide⟩
  · exact area7_22_from64 ⟨0, by decide⟩
  · exact area7_22_from64 ⟨1, by decide⟩
  · exact area7_22_from64 ⟨2, by decide⟩
  · exact area7_22_from64 ⟨3, by decide⟩
  · exact area7_22_from68 ⟨0, by decide⟩
  · exact area7_22_from68 ⟨1, by decide⟩
  · exact area7_22_from68 ⟨2, by decide⟩
  · exact area7_22_from68 ⟨3, by decide⟩
  · exact area7_22_from72 ⟨0, by decide⟩
  · exact area7_22_from72 ⟨1, by decide⟩
  · exact area7_22_from72 ⟨2, by decide⟩
  · exact area7_22_from72 ⟨3, by decide⟩
  · exact area7_22_from76 ⟨0, by decide⟩
  · exact area7_22_from76 ⟨1, by decide⟩
  · exact area7_22_from76 ⟨2, by decide⟩
  · exact area7_22_from76 ⟨3, by decide⟩
  · exact area7_22_from80 ⟨0, by decide⟩
  · exact area7_22_from80 ⟨1, by decide⟩
  · exact area7_22_from80 ⟨2, by decide⟩
  · exact area7_22_from80 ⟨3, by decide⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from0 : ∀ j : Fin 4, 10128 ≤ area7 23 (0+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from4 : ∀ j : Fin 4, 10128 ≤ area7 23 (4+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from8 : ∀ j : Fin 4, 10128 ≤ area7 23 (8+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from12 : ∀ j : Fin 4, 10128 ≤ area7 23 (12+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from16 : ∀ j : Fin 4, 10128 ≤ area7 23 (16+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from20 : ∀ j : Fin 4, 10128 ≤ area7 23 (20+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from24 : ∀ j : Fin 4, 10128 ≤ area7 23 (24+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from28 : ∀ j : Fin 4, 10128 ≤ area7 23 (28+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from32 : ∀ j : Fin 4, 10128 ≤ area7 23 (32+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from36 : ∀ j : Fin 4, 10128 ≤ area7 23 (36+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from40 : ∀ j : Fin 4, 10128 ≤ area7 23 (40+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from44 : ∀ j : Fin 4, 10128 ≤ area7 23 (44+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from48 : ∀ j : Fin 4, 10128 ≤ area7 23 (48+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from52 : ∀ j : Fin 4, 10128 ≤ area7 23 (52+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from56 : ∀ j : Fin 4, 10128 ≤ area7 23 (56+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from60 : ∀ j : Fin 4, 10128 ≤ area7 23 (60+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from64 : ∀ j : Fin 4, 10128 ≤ area7 23 (64+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from68 : ∀ j : Fin 4, 10128 ≤ area7 23 (68+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from72 : ∀ j : Fin 4, 10128 ≤ area7 23 (72+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from76 : ∀ j : Fin 4, 10128 ≤ area7 23 (76+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from80 : ∀ j : Fin 4, 10128 ≤ area7 23 (80+j.val) := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase7_23 : ∀ k : Fin 84, 10128 ≤ area7 23 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_23_from0 ⟨0, by decide⟩
  · exact area7_23_from0 ⟨1, by decide⟩
  · exact area7_23_from0 ⟨2, by decide⟩
  · exact area7_23_from0 ⟨3, by decide⟩
  · exact area7_23_from4 ⟨0, by decide⟩
  · exact area7_23_from4 ⟨1, by decide⟩
  · exact area7_23_from4 ⟨2, by decide⟩
  · exact area7_23_from4 ⟨3, by decide⟩
  · exact area7_23_from8 ⟨0, by decide⟩
  · exact area7_23_from8 ⟨1, by decide⟩
  · exact area7_23_from8 ⟨2, by decide⟩
  · exact area7_23_from8 ⟨3, by decide⟩
  · exact area7_23_from12 ⟨0, by decide⟩
  · exact area7_23_from12 ⟨1, by decide⟩
  · exact area7_23_from12 ⟨2, by decide⟩
  · exact area7_23_from12 ⟨3, by decide⟩
  · exact area7_23_from16 ⟨0, by decide⟩
  · exact area7_23_from16 ⟨1, by decide⟩
  · exact area7_23_from16 ⟨2, by decide⟩
  · exact area7_23_from16 ⟨3, by decide⟩
  · exact area7_23_from20 ⟨0, by decide⟩
  · exact area7_23_from20 ⟨1, by decide⟩
  · exact area7_23_from20 ⟨2, by decide⟩
  · exact area7_23_from20 ⟨3, by decide⟩
  · exact area7_23_from24 ⟨0, by decide⟩
  · exact area7_23_from24 ⟨1, by decide⟩
  · exact area7_23_from24 ⟨2, by decide⟩
  · exact area7_23_from24 ⟨3, by decide⟩
  · exact area7_23_from28 ⟨0, by decide⟩
  · exact area7_23_from28 ⟨1, by decide⟩
  · exact area7_23_from28 ⟨2, by decide⟩
  · exact area7_23_from28 ⟨3, by decide⟩
  · exact area7_23_from32 ⟨0, by decide⟩
  · exact area7_23_from32 ⟨1, by decide⟩
  · exact area7_23_from32 ⟨2, by decide⟩
  · exact area7_23_from32 ⟨3, by decide⟩
  · exact area7_23_from36 ⟨0, by decide⟩
  · exact area7_23_from36 ⟨1, by decide⟩
  · exact area7_23_from36 ⟨2, by decide⟩
  · exact area7_23_from36 ⟨3, by decide⟩
  · exact area7_23_from40 ⟨0, by decide⟩
  · exact area7_23_from40 ⟨1, by decide⟩
  · exact area7_23_from40 ⟨2, by decide⟩
  · exact area7_23_from40 ⟨3, by decide⟩
  · exact area7_23_from44 ⟨0, by decide⟩
  · exact area7_23_from44 ⟨1, by decide⟩
  · exact area7_23_from44 ⟨2, by decide⟩
  · exact area7_23_from44 ⟨3, by decide⟩
  · exact area7_23_from48 ⟨0, by decide⟩
  · exact area7_23_from48 ⟨1, by decide⟩
  · exact area7_23_from48 ⟨2, by decide⟩
  · exact area7_23_from48 ⟨3, by decide⟩
  · exact area7_23_from52 ⟨0, by decide⟩
  · exact area7_23_from52 ⟨1, by decide⟩
  · exact area7_23_from52 ⟨2, by decide⟩
  · exact area7_23_from52 ⟨3, by decide⟩
  · exact area7_23_from56 ⟨0, by decide⟩
  · exact area7_23_from56 ⟨1, by decide⟩
  · exact area7_23_from56 ⟨2, by decide⟩
  · exact area7_23_from56 ⟨3, by decide⟩
  · exact area7_23_from60 ⟨0, by decide⟩
  · exact area7_23_from60 ⟨1, by decide⟩
  · exact area7_23_from60 ⟨2, by decide⟩
  · exact area7_23_from60 ⟨3, by decide⟩
  · exact area7_23_from64 ⟨0, by decide⟩
  · exact area7_23_from64 ⟨1, by decide⟩
  · exact area7_23_from64 ⟨2, by decide⟩
  · exact area7_23_from64 ⟨3, by decide⟩
  · exact area7_23_from68 ⟨0, by decide⟩
  · exact area7_23_from68 ⟨1, by decide⟩
  · exact area7_23_from68 ⟨2, by decide⟩
  · exact area7_23_from68 ⟨3, by decide⟩
  · exact area7_23_from72 ⟨0, by decide⟩
  · exact area7_23_from72 ⟨1, by decide⟩
  · exact area7_23_from72 ⟨2, by decide⟩
  · exact area7_23_from72 ⟨3, by decide⟩
  · exact area7_23_from76 ⟨0, by decide⟩
  · exact area7_23_from76 ⟨1, by decide⟩
  · exact area7_23_from76 ⟨2, by decide⟩
  · exact area7_23_from76 ⟨3, by decide⟩
  · exact area7_23_from80 ⟨0, by decide⟩
  · exact area7_23_from80 ⟨1, by decide⟩
  · exact area7_23_from80 ⟨2, by decide⟩
  · exact area7_23_from80 ⟨3, by decide⟩
end EHP.Certificates.PairedFirstDerivative
end
section
namespace EHP.Certificates.PairedFirstDerivative
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_0_0 : ∀ y : Fin 42, valid7 0 y.val 0 := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_0_1 : ∀ y : Fin 42, valid7 0 y.val 1 := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_1_0 : ∀ y : Fin 42, valid7 1 y.val 0 := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_1_1 : ∀ y : Fin 42, valid7 1 y.val 1 := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_2_0 : ∀ y : Fin 42, valid7 2 y.val 0 := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_2_1 : ∀ y : Fin 42, valid7 2 y.val 1 := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_3_0 : ∀ y : Fin 42, valid7 3 y.val 0 := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_3_1 : ∀ y : Fin 42, valid7 3 y.val 1 := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_4_0 : ∀ y : Fin 42, valid7 4 y.val 0 := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_4_1 : ∀ y : Fin 42, valid7 4 y.val 1 := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_5_0 : ∀ y : Fin 42, valid7 5 y.val 0 := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_5_1 : ∀ y : Fin 42, valid7 5 y.val 1 := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_6_0 : ∀ y : Fin 42, valid7 6 y.val 0 := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_6_1 : ∀ y : Fin 42, valid7 6 y.val 1 := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_7_0 : ∀ y : Fin 42, valid7 7 y.val 0 := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_7_1 : ∀ y : Fin 42, valid7 7 y.val 1 := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_8_0 : ∀ y : Fin 42, valid7 8 y.val 0 := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_8_1 : ∀ y : Fin 42, valid7 8 y.val 1 := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_9_0 : ∀ y : Fin 42, valid7 9 y.val 0 := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_9_1 : ∀ y : Fin 42, valid7 9 y.val 1 := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_10_0 : ∀ y : Fin 42, valid7 10 y.val 0 := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_10_1 : ∀ y : Fin 42, valid7 10 y.val 1 := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_11_0 : ∀ y : Fin 42, valid7 11 y.val 0 := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_11_1 : ∀ y : Fin 42, valid7 11 y.val 1 := by
  decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem heightsChecked7 (x y j : ℕ) : valid7 x y j := by
  apply PairedHeightTable.valid_of_cells
  change ∀ x : Fin 12, ∀ j : Fin 2, ∀ y : Fin 42, valid7 x.val y.val j.val
  rintro ⟨x,hx⟩ ⟨j,hj⟩ y
  interval_cases x <;> interval_cases j
  · exact valid7_0_0 y
  · exact valid7_0_1 y
  · exact valid7_1_0 y
  · exact valid7_1_1 y
  · exact valid7_2_0 y
  · exact valid7_2_1 y
  · exact valid7_3_0 y
  · exact valid7_3_1 y
  · exact valid7_4_0 y
  · exact valid7_4_1 y
  · exact valid7_5_0 y
  · exact valid7_5_1 y
  · exact valid7_6_0 y
  · exact valid7_6_1 y
  · exact valid7_7_0 y
  · exact valid7_7_1 y
  · exact valid7_8_0 y
  · exact valid7_8_1 y
  · exact valid7_9_0 y
  · exact valid7_9_1 y
  · exact valid7_10_0 y
  · exact valid7_10_1 y
  · exact valid7_11_0 y
  · exact valid7_11_1 y
end EHP.Certificates.PairedFirstDerivative
end
section
namespace EHP.Certificates.PairedFirstDerivative
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem areaChecked7 : ∀ f : Fin 24, ∀ k : Fin 84, 10128 ≤ (grid7).area 7 1 (table7).heights f.val k.val := by
  rintro ⟨f,hf⟩ k
  rw [← PairedStripGrid.areaSum_eq]
  interval_cases f
  · exact phase7_0 k
  · exact phase7_1 k
  · exact phase7_2 k
  · exact phase7_3 k
  · exact phase7_4 k
  · exact phase7_5 k
  · exact phase7_6 k
  · exact phase7_7 k
  · exact phase7_8 k
  · exact phase7_9 k
  · exact phase7_10 k
  · exact phase7_11 k
  · exact phase7_12 k
  · exact phase7_13 k
  · exact phase7_14 k
  · exact phase7_15 k
  · exact phase7_16 k
  · exact phase7_17 k
  · exact phase7_18 k
  · exact phase7_19 k
  · exact phase7_20 k
  · exact phase7_21 k
  · exact phase7_22 k
  · exact phase7_23 k
end EHP.Certificates.PairedFirstDerivative
end
