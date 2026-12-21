import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedDisjointness.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwGroupDisjointCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk10
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk11
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk12
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk13
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk14
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk15
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk16
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk17
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk18

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem gd_10_0 : ((chunk10.certs.drop 0).take 12).all (checkCellDisjointAndBnd 10) = true := by decide +kernel
private theorem gd_10_1 : ((chunk10.certs.drop 12).take 12).all (checkCellDisjointAndBnd 10) = true := by decide +kernel
private theorem gd_10_2 : ((chunk10.certs.drop 24).take 12).all (checkCellDisjointAndBnd 10) = true := by decide +kernel
private theorem gd_10_3 : ((chunk10.certs.drop 36).take 12).all (checkCellDisjointAndBnd 10) = true := by decide +kernel
private theorem gd_10_4 : ((chunk10.certs.drop 48).take 12).all (checkCellDisjointAndBnd 10) = true := by decide +kernel
private theorem gd_10_5 : ((chunk10.certs.drop 60).take 12).all (checkCellDisjointAndBnd 10) = true := by decide +kernel
private theorem gd_10_6 : ((chunk10.certs.drop 72).take 12).all (checkCellDisjointAndBnd 10) = true := by decide +kernel
private theorem gd_10_7 : ((chunk10.certs.drop 84).take 12).all (checkCellDisjointAndBnd 10) = true := by decide +kernel
private theorem gd_10_8 : ((chunk10.certs.drop 96).take 12).all (checkCellDisjointAndBnd 10) = true := by decide +kernel
private theorem gd_10_9 : ((chunk10.certs.drop 108).take 9).all (checkCellDisjointAndBnd 10) = true := by decide +kernel

theorem groupDisjoint_10_ok : ∀ c ∈ chunk10.certs, checkCellDisjointAndBnd 10 c = true := by
  have h0 : ∀ c ∈ chunk10.certs.drop 0, checkCellDisjointAndBnd 10 c = true :=
    (list_drop_mem_split 0 12 (List.all_eq_true.mp gd_10_0) (list_drop_mem_split 12 12 (List.all_eq_true.mp gd_10_1) (list_drop_mem_split 24 12 (List.all_eq_true.mp gd_10_2) (list_drop_mem_split 36 12 (List.all_eq_true.mp gd_10_3) (list_drop_mem_split 48 12 (List.all_eq_true.mp gd_10_4) (list_drop_mem_split 60 12 (List.all_eq_true.mp gd_10_5) (list_drop_mem_split 72 12 (List.all_eq_true.mp gd_10_6) (list_drop_mem_split 84 12 (List.all_eq_true.mp gd_10_7) (list_drop_mem_split 96 12 (List.all_eq_true.mp gd_10_8) (list_drop_mem_split 108 9 (List.all_eq_true.mp gd_10_9) (fun _ hc => by rw [show chunk10.certs.drop 117 = [] from rfl] at hc; cases hc)))))))))))
  simpa only [List.drop_zero] using h0

private theorem gd_11_0 : ((chunk11.certs.drop 0).take 12).all (checkCellDisjointAndBnd 11) = true := by decide +kernel
private theorem gd_11_1 : ((chunk11.certs.drop 12).take 12).all (checkCellDisjointAndBnd 11) = true := by decide +kernel
private theorem gd_11_2 : ((chunk11.certs.drop 24).take 12).all (checkCellDisjointAndBnd 11) = true := by decide +kernel
private theorem gd_11_3 : ((chunk11.certs.drop 36).take 12).all (checkCellDisjointAndBnd 11) = true := by decide +kernel
private theorem gd_11_4 : ((chunk11.certs.drop 48).take 12).all (checkCellDisjointAndBnd 11) = true := by decide +kernel
private theorem gd_11_5 : ((chunk11.certs.drop 60).take 12).all (checkCellDisjointAndBnd 11) = true := by decide +kernel
private theorem gd_11_6 : ((chunk11.certs.drop 72).take 12).all (checkCellDisjointAndBnd 11) = true := by decide +kernel
private theorem gd_11_7 : ((chunk11.certs.drop 84).take 12).all (checkCellDisjointAndBnd 11) = true := by decide +kernel
private theorem gd_11_8 : ((chunk11.certs.drop 96).take 12).all (checkCellDisjointAndBnd 11) = true := by decide +kernel

theorem groupDisjoint_11_ok : ∀ c ∈ chunk11.certs, checkCellDisjointAndBnd 11 c = true := by
  have h0 : ∀ c ∈ chunk11.certs.drop 0, checkCellDisjointAndBnd 11 c = true :=
    (list_drop_mem_split 0 12 (List.all_eq_true.mp gd_11_0) (list_drop_mem_split 12 12 (List.all_eq_true.mp gd_11_1) (list_drop_mem_split 24 12 (List.all_eq_true.mp gd_11_2) (list_drop_mem_split 36 12 (List.all_eq_true.mp gd_11_3) (list_drop_mem_split 48 12 (List.all_eq_true.mp gd_11_4) (list_drop_mem_split 60 12 (List.all_eq_true.mp gd_11_5) (list_drop_mem_split 72 12 (List.all_eq_true.mp gd_11_6) (list_drop_mem_split 84 12 (List.all_eq_true.mp gd_11_7) (list_drop_mem_split 96 12 (List.all_eq_true.mp gd_11_8) (fun _ hc => by rw [show chunk11.certs.drop 108 = [] from rfl] at hc; cases hc))))))))))
  simpa only [List.drop_zero] using h0

private theorem gd_12_0 : ((chunk12.certs.drop 0).take 12).all (checkCellDisjointAndBnd 12) = true := by decide +kernel
private theorem gd_12_1 : ((chunk12.certs.drop 12).take 12).all (checkCellDisjointAndBnd 12) = true := by decide +kernel
private theorem gd_12_2 : ((chunk12.certs.drop 24).take 12).all (checkCellDisjointAndBnd 12) = true := by decide +kernel
private theorem gd_12_3 : ((chunk12.certs.drop 36).take 12).all (checkCellDisjointAndBnd 12) = true := by decide +kernel
private theorem gd_12_4 : ((chunk12.certs.drop 48).take 12).all (checkCellDisjointAndBnd 12) = true := by decide +kernel
private theorem gd_12_5 : ((chunk12.certs.drop 60).take 12).all (checkCellDisjointAndBnd 12) = true := by decide +kernel
private theorem gd_12_6 : ((chunk12.certs.drop 72).take 12).all (checkCellDisjointAndBnd 12) = true := by decide +kernel
private theorem gd_12_7 : ((chunk12.certs.drop 84).take 11).all (checkCellDisjointAndBnd 12) = true := by decide +kernel

theorem groupDisjoint_12_ok : ∀ c ∈ chunk12.certs, checkCellDisjointAndBnd 12 c = true := by
  have h0 : ∀ c ∈ chunk12.certs.drop 0, checkCellDisjointAndBnd 12 c = true :=
    (list_drop_mem_split 0 12 (List.all_eq_true.mp gd_12_0) (list_drop_mem_split 12 12 (List.all_eq_true.mp gd_12_1) (list_drop_mem_split 24 12 (List.all_eq_true.mp gd_12_2) (list_drop_mem_split 36 12 (List.all_eq_true.mp gd_12_3) (list_drop_mem_split 48 12 (List.all_eq_true.mp gd_12_4) (list_drop_mem_split 60 12 (List.all_eq_true.mp gd_12_5) (list_drop_mem_split 72 12 (List.all_eq_true.mp gd_12_6) (list_drop_mem_split 84 11 (List.all_eq_true.mp gd_12_7) (fun _ hc => by rw [show chunk12.certs.drop 95 = [] from rfl] at hc; cases hc)))))))))
  simpa only [List.drop_zero] using h0

private theorem gd_13_0 : ((chunk13.certs.drop 0).take 12).all (checkCellDisjointAndBnd 13) = true := by decide +kernel
private theorem gd_13_1 : ((chunk13.certs.drop 12).take 12).all (checkCellDisjointAndBnd 13) = true := by decide +kernel
private theorem gd_13_2 : ((chunk13.certs.drop 24).take 12).all (checkCellDisjointAndBnd 13) = true := by decide +kernel
private theorem gd_13_3 : ((chunk13.certs.drop 36).take 12).all (checkCellDisjointAndBnd 13) = true := by decide +kernel
private theorem gd_13_4 : ((chunk13.certs.drop 48).take 12).all (checkCellDisjointAndBnd 13) = true := by decide +kernel
private theorem gd_13_5 : ((chunk13.certs.drop 60).take 12).all (checkCellDisjointAndBnd 13) = true := by decide +kernel
private theorem gd_13_6 : ((chunk13.certs.drop 72).take 12).all (checkCellDisjointAndBnd 13) = true := by decide +kernel
private theorem gd_13_7 : ((chunk13.certs.drop 84).take 3).all (checkCellDisjointAndBnd 13) = true := by decide +kernel

theorem groupDisjoint_13_ok : ∀ c ∈ chunk13.certs, checkCellDisjointAndBnd 13 c = true := by
  have h0 : ∀ c ∈ chunk13.certs.drop 0, checkCellDisjointAndBnd 13 c = true :=
    (list_drop_mem_split 0 12 (List.all_eq_true.mp gd_13_0) (list_drop_mem_split 12 12 (List.all_eq_true.mp gd_13_1) (list_drop_mem_split 24 12 (List.all_eq_true.mp gd_13_2) (list_drop_mem_split 36 12 (List.all_eq_true.mp gd_13_3) (list_drop_mem_split 48 12 (List.all_eq_true.mp gd_13_4) (list_drop_mem_split 60 12 (List.all_eq_true.mp gd_13_5) (list_drop_mem_split 72 12 (List.all_eq_true.mp gd_13_6) (list_drop_mem_split 84 3 (List.all_eq_true.mp gd_13_7) (fun _ hc => by rw [show chunk13.certs.drop 87 = [] from rfl] at hc; cases hc)))))))))
  simpa only [List.drop_zero] using h0

private theorem gd_14_0 : ((chunk14.certs.drop 0).take 12).all (checkCellDisjointAndBnd 14) = true := by decide +kernel
private theorem gd_14_1 : ((chunk14.certs.drop 12).take 12).all (checkCellDisjointAndBnd 14) = true := by decide +kernel
private theorem gd_14_2 : ((chunk14.certs.drop 24).take 12).all (checkCellDisjointAndBnd 14) = true := by decide +kernel
private theorem gd_14_3 : ((chunk14.certs.drop 36).take 12).all (checkCellDisjointAndBnd 14) = true := by decide +kernel
private theorem gd_14_4 : ((chunk14.certs.drop 48).take 12).all (checkCellDisjointAndBnd 14) = true := by decide +kernel
private theorem gd_14_5 : ((chunk14.certs.drop 60).take 12).all (checkCellDisjointAndBnd 14) = true := by decide +kernel
private theorem gd_14_6 : ((chunk14.certs.drop 72).take 2).all (checkCellDisjointAndBnd 14) = true := by decide +kernel

theorem groupDisjoint_14_ok : ∀ c ∈ chunk14.certs, checkCellDisjointAndBnd 14 c = true := by
  have h0 : ∀ c ∈ chunk14.certs.drop 0, checkCellDisjointAndBnd 14 c = true :=
    (list_drop_mem_split 0 12 (List.all_eq_true.mp gd_14_0) (list_drop_mem_split 12 12 (List.all_eq_true.mp gd_14_1) (list_drop_mem_split 24 12 (List.all_eq_true.mp gd_14_2) (list_drop_mem_split 36 12 (List.all_eq_true.mp gd_14_3) (list_drop_mem_split 48 12 (List.all_eq_true.mp gd_14_4) (list_drop_mem_split 60 12 (List.all_eq_true.mp gd_14_5) (list_drop_mem_split 72 2 (List.all_eq_true.mp gd_14_6) (fun _ hc => by rw [show chunk14.certs.drop 74 = [] from rfl] at hc; cases hc))))))))
  simpa only [List.drop_zero] using h0

private theorem gd_15_0 : ((chunk15.certs.drop 0).take 12).all (checkCellDisjointAndBnd 15) = true := by decide +kernel
private theorem gd_15_1 : ((chunk15.certs.drop 12).take 12).all (checkCellDisjointAndBnd 15) = true := by decide +kernel
private theorem gd_15_2 : ((chunk15.certs.drop 24).take 12).all (checkCellDisjointAndBnd 15) = true := by decide +kernel
private theorem gd_15_3 : ((chunk15.certs.drop 36).take 12).all (checkCellDisjointAndBnd 15) = true := by decide +kernel
private theorem gd_15_4 : ((chunk15.certs.drop 48).take 12).all (checkCellDisjointAndBnd 15) = true := by decide +kernel
private theorem gd_15_5 : ((chunk15.certs.drop 60).take 12).all (checkCellDisjointAndBnd 15) = true := by decide +kernel
private theorem gd_15_6 : ((chunk15.certs.drop 72).take 2).all (checkCellDisjointAndBnd 15) = true := by decide +kernel

theorem groupDisjoint_15_ok : ∀ c ∈ chunk15.certs, checkCellDisjointAndBnd 15 c = true := by
  have h0 : ∀ c ∈ chunk15.certs.drop 0, checkCellDisjointAndBnd 15 c = true :=
    (list_drop_mem_split 0 12 (List.all_eq_true.mp gd_15_0) (list_drop_mem_split 12 12 (List.all_eq_true.mp gd_15_1) (list_drop_mem_split 24 12 (List.all_eq_true.mp gd_15_2) (list_drop_mem_split 36 12 (List.all_eq_true.mp gd_15_3) (list_drop_mem_split 48 12 (List.all_eq_true.mp gd_15_4) (list_drop_mem_split 60 12 (List.all_eq_true.mp gd_15_5) (list_drop_mem_split 72 2 (List.all_eq_true.mp gd_15_6) (fun _ hc => by rw [show chunk15.certs.drop 74 = [] from rfl] at hc; cases hc))))))))
  simpa only [List.drop_zero] using h0

private theorem gd_16_0 : ((chunk16.certs.drop 0).take 12).all (checkCellDisjointAndBnd 16) = true := by decide +kernel
private theorem gd_16_1 : ((chunk16.certs.drop 12).take 12).all (checkCellDisjointAndBnd 16) = true := by decide +kernel
private theorem gd_16_2 : ((chunk16.certs.drop 24).take 12).all (checkCellDisjointAndBnd 16) = true := by decide +kernel
private theorem gd_16_3 : ((chunk16.certs.drop 36).take 12).all (checkCellDisjointAndBnd 16) = true := by decide +kernel
private theorem gd_16_4 : ((chunk16.certs.drop 48).take 12).all (checkCellDisjointAndBnd 16) = true := by decide +kernel
private theorem gd_16_5 : ((chunk16.certs.drop 60).take 12).all (checkCellDisjointAndBnd 16) = true := by decide +kernel
private theorem gd_16_6 : ((chunk16.certs.drop 72).take 12).all (checkCellDisjointAndBnd 16) = true := by decide +kernel
private theorem gd_16_7 : ((chunk16.certs.drop 84).take 6).all (checkCellDisjointAndBnd 16) = true := by decide +kernel

theorem groupDisjoint_16_ok : ∀ c ∈ chunk16.certs, checkCellDisjointAndBnd 16 c = true := by
  have h0 : ∀ c ∈ chunk16.certs.drop 0, checkCellDisjointAndBnd 16 c = true :=
    (list_drop_mem_split 0 12 (List.all_eq_true.mp gd_16_0) (list_drop_mem_split 12 12 (List.all_eq_true.mp gd_16_1) (list_drop_mem_split 24 12 (List.all_eq_true.mp gd_16_2) (list_drop_mem_split 36 12 (List.all_eq_true.mp gd_16_3) (list_drop_mem_split 48 12 (List.all_eq_true.mp gd_16_4) (list_drop_mem_split 60 12 (List.all_eq_true.mp gd_16_5) (list_drop_mem_split 72 12 (List.all_eq_true.mp gd_16_6) (list_drop_mem_split 84 6 (List.all_eq_true.mp gd_16_7) (fun _ hc => by rw [show chunk16.certs.drop 90 = [] from rfl] at hc; cases hc)))))))))
  simpa only [List.drop_zero] using h0

private theorem gd_17_0 : ((chunk17.certs.drop 0).take 12).all (checkCellDisjointAndBnd 17) = true := by decide +kernel
private theorem gd_17_1 : ((chunk17.certs.drop 12).take 12).all (checkCellDisjointAndBnd 17) = true := by decide +kernel
private theorem gd_17_2 : ((chunk17.certs.drop 24).take 11).all (checkCellDisjointAndBnd 17) = true := by decide +kernel

theorem groupDisjoint_17_ok : ∀ c ∈ chunk17.certs, checkCellDisjointAndBnd 17 c = true := by
  have h0 : ∀ c ∈ chunk17.certs.drop 0, checkCellDisjointAndBnd 17 c = true :=
    (list_drop_mem_split 0 12 (List.all_eq_true.mp gd_17_0) (list_drop_mem_split 12 12 (List.all_eq_true.mp gd_17_1) (list_drop_mem_split 24 11 (List.all_eq_true.mp gd_17_2) (fun _ hc => by rw [show chunk17.certs.drop 35 = [] from rfl] at hc; cases hc))))
  simpa only [List.drop_zero] using h0

private theorem gd_18_0 : ((chunk18.certs.drop 0).take 12).all (checkCellDisjointAndBnd 18) = true := by decide +kernel
private theorem gd_18_1 : ((chunk18.certs.drop 12).take 12).all (checkCellDisjointAndBnd 18) = true := by decide +kernel
private theorem gd_18_2 : ((chunk18.certs.drop 24).take 12).all (checkCellDisjointAndBnd 18) = true := by decide +kernel

theorem groupDisjoint_18_ok : ∀ c ∈ chunk18.certs, checkCellDisjointAndBnd 18 c = true := by
  have h0 : ∀ c ∈ chunk18.certs.drop 0, checkCellDisjointAndBnd 18 c = true :=
    (list_drop_mem_split 0 12 (List.all_eq_true.mp gd_18_0) (list_drop_mem_split 12 12 (List.all_eq_true.mp gd_18_1) (list_drop_mem_split 24 12 (List.all_eq_true.mp gd_18_2) (fun _ hc => by rw [show chunk18.certs.drop 36 = [] from rfl] at hc; cases hc))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
