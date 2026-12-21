import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedDecompExtra01.PureChecker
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

private theorem de_10_0 : ((chunk10.certs.drop 0).take 8).all (checkCellDecompExtraPure 10) = true := by decide +kernel
private theorem de_10_1 : ((chunk10.certs.drop 8).take 8).all (checkCellDecompExtraPure 10) = true := by decide +kernel
private theorem de_10_2 : ((chunk10.certs.drop 16).take 8).all (checkCellDecompExtraPure 10) = true := by decide +kernel
private theorem de_10_3 : ((chunk10.certs.drop 24).take 8).all (checkCellDecompExtraPure 10) = true := by decide +kernel
private theorem de_10_4 : ((chunk10.certs.drop 32).take 8).all (checkCellDecompExtraPure 10) = true := by decide +kernel
private theorem de_10_5 : ((chunk10.certs.drop 40).take 8).all (checkCellDecompExtraPure 10) = true := by decide +kernel
private theorem de_10_6 : ((chunk10.certs.drop 48).take 8).all (checkCellDecompExtraPure 10) = true := by decide +kernel
private theorem de_10_7 : ((chunk10.certs.drop 56).take 8).all (checkCellDecompExtraPure 10) = true := by decide +kernel
private theorem de_10_8 : ((chunk10.certs.drop 64).take 8).all (checkCellDecompExtraPure 10) = true := by decide +kernel
private theorem de_10_9 : ((chunk10.certs.drop 72).take 8).all (checkCellDecompExtraPure 10) = true := by decide +kernel
private theorem de_10_10 : ((chunk10.certs.drop 80).take 8).all (checkCellDecompExtraPure 10) = true := by decide +kernel
private theorem de_10_11 : ((chunk10.certs.drop 88).take 8).all (checkCellDecompExtraPure 10) = true := by decide +kernel
private theorem de_10_12 : ((chunk10.certs.drop 96).take 8).all (checkCellDecompExtraPure 10) = true := by decide +kernel
private theorem de_10_13 : ((chunk10.certs.drop 104).take 8).all (checkCellDecompExtraPure 10) = true := by decide +kernel
private theorem de_10_14 : ((chunk10.certs.drop 112).take 5).all (checkCellDecompExtraPure 10) = true := by decide +kernel

theorem decompExtraPure_10_ok : ∀ c ∈ chunk10.certs, checkCellDecompExtraPure 10 c = true := by
  have h0 : ∀ c ∈ chunk10.certs.drop 0, checkCellDecompExtraPure 10 c = true :=
    (list_drop_mem_split 0 8 (List.all_eq_true.mp de_10_0) (list_drop_mem_split 8 8 (List.all_eq_true.mp de_10_1) (list_drop_mem_split 16 8 (List.all_eq_true.mp de_10_2) (list_drop_mem_split 24 8 (List.all_eq_true.mp de_10_3) (list_drop_mem_split 32 8 (List.all_eq_true.mp de_10_4) (list_drop_mem_split 40 8 (List.all_eq_true.mp de_10_5) (list_drop_mem_split 48 8 (List.all_eq_true.mp de_10_6) (list_drop_mem_split 56 8 (List.all_eq_true.mp de_10_7) (list_drop_mem_split 64 8 (List.all_eq_true.mp de_10_8) (list_drop_mem_split 72 8 (List.all_eq_true.mp de_10_9) (list_drop_mem_split 80 8 (List.all_eq_true.mp de_10_10) (list_drop_mem_split 88 8 (List.all_eq_true.mp de_10_11) (list_drop_mem_split 96 8 (List.all_eq_true.mp de_10_12) (list_drop_mem_split 104 8 (List.all_eq_true.mp de_10_13) (list_drop_mem_split 112 5 (List.all_eq_true.mp de_10_14) (fun _ hc => by rw [show chunk10.certs.drop 117 = [] from rfl] at hc; cases hc))))))))))))))))
  simpa only [List.drop_zero] using h0

private theorem de_11_0 : ((chunk11.certs.drop 0).take 8).all (checkCellDecompExtraPure 11) = true := by decide +kernel
private theorem de_11_1 : ((chunk11.certs.drop 8).take 8).all (checkCellDecompExtraPure 11) = true := by decide +kernel
private theorem de_11_2 : ((chunk11.certs.drop 16).take 8).all (checkCellDecompExtraPure 11) = true := by decide +kernel
private theorem de_11_3 : ((chunk11.certs.drop 24).take 8).all (checkCellDecompExtraPure 11) = true := by decide +kernel
private theorem de_11_4 : ((chunk11.certs.drop 32).take 8).all (checkCellDecompExtraPure 11) = true := by decide +kernel
private theorem de_11_5 : ((chunk11.certs.drop 40).take 8).all (checkCellDecompExtraPure 11) = true := by decide +kernel
private theorem de_11_6 : ((chunk11.certs.drop 48).take 8).all (checkCellDecompExtraPure 11) = true := by decide +kernel
private theorem de_11_7 : ((chunk11.certs.drop 56).take 8).all (checkCellDecompExtraPure 11) = true := by decide +kernel
private theorem de_11_8 : ((chunk11.certs.drop 64).take 8).all (checkCellDecompExtraPure 11) = true := by decide +kernel
private theorem de_11_9 : ((chunk11.certs.drop 72).take 8).all (checkCellDecompExtraPure 11) = true := by decide +kernel
private theorem de_11_10 : ((chunk11.certs.drop 80).take 8).all (checkCellDecompExtraPure 11) = true := by decide +kernel
private theorem de_11_11 : ((chunk11.certs.drop 88).take 8).all (checkCellDecompExtraPure 11) = true := by decide +kernel
private theorem de_11_12 : ((chunk11.certs.drop 96).take 8).all (checkCellDecompExtraPure 11) = true := by decide +kernel
private theorem de_11_13 : ((chunk11.certs.drop 104).take 4).all (checkCellDecompExtraPure 11) = true := by decide +kernel

theorem decompExtraPure_11_ok : ∀ c ∈ chunk11.certs, checkCellDecompExtraPure 11 c = true := by
  have h0 : ∀ c ∈ chunk11.certs.drop 0, checkCellDecompExtraPure 11 c = true :=
    (list_drop_mem_split 0 8 (List.all_eq_true.mp de_11_0) (list_drop_mem_split 8 8 (List.all_eq_true.mp de_11_1) (list_drop_mem_split 16 8 (List.all_eq_true.mp de_11_2) (list_drop_mem_split 24 8 (List.all_eq_true.mp de_11_3) (list_drop_mem_split 32 8 (List.all_eq_true.mp de_11_4) (list_drop_mem_split 40 8 (List.all_eq_true.mp de_11_5) (list_drop_mem_split 48 8 (List.all_eq_true.mp de_11_6) (list_drop_mem_split 56 8 (List.all_eq_true.mp de_11_7) (list_drop_mem_split 64 8 (List.all_eq_true.mp de_11_8) (list_drop_mem_split 72 8 (List.all_eq_true.mp de_11_9) (list_drop_mem_split 80 8 (List.all_eq_true.mp de_11_10) (list_drop_mem_split 88 8 (List.all_eq_true.mp de_11_11) (list_drop_mem_split 96 8 (List.all_eq_true.mp de_11_12) (list_drop_mem_split 104 4 (List.all_eq_true.mp de_11_13) (fun _ hc => by rw [show chunk11.certs.drop 108 = [] from rfl] at hc; cases hc)))))))))))))))
  simpa only [List.drop_zero] using h0

private theorem de_12_0 : ((chunk12.certs.drop 0).take 8).all (checkCellDecompExtraPure 12) = true := by decide +kernel
private theorem de_12_1 : ((chunk12.certs.drop 8).take 8).all (checkCellDecompExtraPure 12) = true := by decide +kernel
private theorem de_12_2 : ((chunk12.certs.drop 16).take 8).all (checkCellDecompExtraPure 12) = true := by decide +kernel
private theorem de_12_3 : ((chunk12.certs.drop 24).take 8).all (checkCellDecompExtraPure 12) = true := by decide +kernel
private theorem de_12_4 : ((chunk12.certs.drop 32).take 8).all (checkCellDecompExtraPure 12) = true := by decide +kernel
private theorem de_12_5 : ((chunk12.certs.drop 40).take 8).all (checkCellDecompExtraPure 12) = true := by decide +kernel
private theorem de_12_6 : ((chunk12.certs.drop 48).take 8).all (checkCellDecompExtraPure 12) = true := by decide +kernel
private theorem de_12_7 : ((chunk12.certs.drop 56).take 8).all (checkCellDecompExtraPure 12) = true := by decide +kernel
private theorem de_12_8 : ((chunk12.certs.drop 64).take 8).all (checkCellDecompExtraPure 12) = true := by decide +kernel
private theorem de_12_9 : ((chunk12.certs.drop 72).take 8).all (checkCellDecompExtraPure 12) = true := by decide +kernel
private theorem de_12_10 : ((chunk12.certs.drop 80).take 8).all (checkCellDecompExtraPure 12) = true := by decide +kernel
private theorem de_12_11 : ((chunk12.certs.drop 88).take 7).all (checkCellDecompExtraPure 12) = true := by decide +kernel

theorem decompExtraPure_12_ok : ∀ c ∈ chunk12.certs, checkCellDecompExtraPure 12 c = true := by
  have h0 : ∀ c ∈ chunk12.certs.drop 0, checkCellDecompExtraPure 12 c = true :=
    (list_drop_mem_split 0 8 (List.all_eq_true.mp de_12_0) (list_drop_mem_split 8 8 (List.all_eq_true.mp de_12_1) (list_drop_mem_split 16 8 (List.all_eq_true.mp de_12_2) (list_drop_mem_split 24 8 (List.all_eq_true.mp de_12_3) (list_drop_mem_split 32 8 (List.all_eq_true.mp de_12_4) (list_drop_mem_split 40 8 (List.all_eq_true.mp de_12_5) (list_drop_mem_split 48 8 (List.all_eq_true.mp de_12_6) (list_drop_mem_split 56 8 (List.all_eq_true.mp de_12_7) (list_drop_mem_split 64 8 (List.all_eq_true.mp de_12_8) (list_drop_mem_split 72 8 (List.all_eq_true.mp de_12_9) (list_drop_mem_split 80 8 (List.all_eq_true.mp de_12_10) (list_drop_mem_split 88 7 (List.all_eq_true.mp de_12_11) (fun _ hc => by rw [show chunk12.certs.drop 95 = [] from rfl] at hc; cases hc)))))))))))))
  simpa only [List.drop_zero] using h0

private theorem de_13_0 : ((chunk13.certs.drop 0).take 8).all (checkCellDecompExtraPure 13) = true := by decide +kernel
private theorem de_13_1 : ((chunk13.certs.drop 8).take 8).all (checkCellDecompExtraPure 13) = true := by decide +kernel
private theorem de_13_2 : ((chunk13.certs.drop 16).take 8).all (checkCellDecompExtraPure 13) = true := by decide +kernel
private theorem de_13_3 : ((chunk13.certs.drop 24).take 8).all (checkCellDecompExtraPure 13) = true := by decide +kernel
private theorem de_13_4 : ((chunk13.certs.drop 32).take 8).all (checkCellDecompExtraPure 13) = true := by decide +kernel
private theorem de_13_5 : ((chunk13.certs.drop 40).take 8).all (checkCellDecompExtraPure 13) = true := by decide +kernel
private theorem de_13_6 : ((chunk13.certs.drop 48).take 8).all (checkCellDecompExtraPure 13) = true := by decide +kernel
private theorem de_13_7 : ((chunk13.certs.drop 56).take 8).all (checkCellDecompExtraPure 13) = true := by decide +kernel
private theorem de_13_8 : ((chunk13.certs.drop 64).take 8).all (checkCellDecompExtraPure 13) = true := by decide +kernel
private theorem de_13_9 : ((chunk13.certs.drop 72).take 8).all (checkCellDecompExtraPure 13) = true := by decide +kernel
private theorem de_13_10 : ((chunk13.certs.drop 80).take 7).all (checkCellDecompExtraPure 13) = true := by decide +kernel

theorem decompExtraPure_13_ok : ∀ c ∈ chunk13.certs, checkCellDecompExtraPure 13 c = true := by
  have h0 : ∀ c ∈ chunk13.certs.drop 0, checkCellDecompExtraPure 13 c = true :=
    (list_drop_mem_split 0 8 (List.all_eq_true.mp de_13_0) (list_drop_mem_split 8 8 (List.all_eq_true.mp de_13_1) (list_drop_mem_split 16 8 (List.all_eq_true.mp de_13_2) (list_drop_mem_split 24 8 (List.all_eq_true.mp de_13_3) (list_drop_mem_split 32 8 (List.all_eq_true.mp de_13_4) (list_drop_mem_split 40 8 (List.all_eq_true.mp de_13_5) (list_drop_mem_split 48 8 (List.all_eq_true.mp de_13_6) (list_drop_mem_split 56 8 (List.all_eq_true.mp de_13_7) (list_drop_mem_split 64 8 (List.all_eq_true.mp de_13_8) (list_drop_mem_split 72 8 (List.all_eq_true.mp de_13_9) (list_drop_mem_split 80 7 (List.all_eq_true.mp de_13_10) (fun _ hc => by rw [show chunk13.certs.drop 87 = [] from rfl] at hc; cases hc))))))))))))
  simpa only [List.drop_zero] using h0

private theorem de_14_0 : ((chunk14.certs.drop 0).take 8).all (checkCellDecompExtraPure 14) = true := by decide +kernel
private theorem de_14_1 : ((chunk14.certs.drop 8).take 8).all (checkCellDecompExtraPure 14) = true := by decide +kernel
private theorem de_14_2 : ((chunk14.certs.drop 16).take 8).all (checkCellDecompExtraPure 14) = true := by decide +kernel
private theorem de_14_3 : ((chunk14.certs.drop 24).take 8).all (checkCellDecompExtraPure 14) = true := by decide +kernel
private theorem de_14_4 : ((chunk14.certs.drop 32).take 8).all (checkCellDecompExtraPure 14) = true := by decide +kernel
private theorem de_14_5 : ((chunk14.certs.drop 40).take 8).all (checkCellDecompExtraPure 14) = true := by decide +kernel
private theorem de_14_6 : ((chunk14.certs.drop 48).take 8).all (checkCellDecompExtraPure 14) = true := by decide +kernel
private theorem de_14_7 : ((chunk14.certs.drop 56).take 8).all (checkCellDecompExtraPure 14) = true := by decide +kernel
private theorem de_14_8 : ((chunk14.certs.drop 64).take 8).all (checkCellDecompExtraPure 14) = true := by decide +kernel
private theorem de_14_9 : ((chunk14.certs.drop 72).take 2).all (checkCellDecompExtraPure 14) = true := by decide +kernel

theorem decompExtraPure_14_ok : ∀ c ∈ chunk14.certs, checkCellDecompExtraPure 14 c = true := by
  have h0 : ∀ c ∈ chunk14.certs.drop 0, checkCellDecompExtraPure 14 c = true :=
    (list_drop_mem_split 0 8 (List.all_eq_true.mp de_14_0) (list_drop_mem_split 8 8 (List.all_eq_true.mp de_14_1) (list_drop_mem_split 16 8 (List.all_eq_true.mp de_14_2) (list_drop_mem_split 24 8 (List.all_eq_true.mp de_14_3) (list_drop_mem_split 32 8 (List.all_eq_true.mp de_14_4) (list_drop_mem_split 40 8 (List.all_eq_true.mp de_14_5) (list_drop_mem_split 48 8 (List.all_eq_true.mp de_14_6) (list_drop_mem_split 56 8 (List.all_eq_true.mp de_14_7) (list_drop_mem_split 64 8 (List.all_eq_true.mp de_14_8) (list_drop_mem_split 72 2 (List.all_eq_true.mp de_14_9) (fun _ hc => by rw [show chunk14.certs.drop 74 = [] from rfl] at hc; cases hc)))))))))))
  simpa only [List.drop_zero] using h0

private theorem de_15_0 : ((chunk15.certs.drop 0).take 8).all (checkCellDecompExtraPure 15) = true := by decide +kernel
private theorem de_15_1 : ((chunk15.certs.drop 8).take 8).all (checkCellDecompExtraPure 15) = true := by decide +kernel
private theorem de_15_2 : ((chunk15.certs.drop 16).take 8).all (checkCellDecompExtraPure 15) = true := by decide +kernel
private theorem de_15_3 : ((chunk15.certs.drop 24).take 8).all (checkCellDecompExtraPure 15) = true := by decide +kernel
private theorem de_15_4 : ((chunk15.certs.drop 32).take 8).all (checkCellDecompExtraPure 15) = true := by decide +kernel
private theorem de_15_5 : ((chunk15.certs.drop 40).take 8).all (checkCellDecompExtraPure 15) = true := by decide +kernel
private theorem de_15_6 : ((chunk15.certs.drop 48).take 8).all (checkCellDecompExtraPure 15) = true := by decide +kernel
private theorem de_15_7 : ((chunk15.certs.drop 56).take 8).all (checkCellDecompExtraPure 15) = true := by decide +kernel
private theorem de_15_8 : ((chunk15.certs.drop 64).take 8).all (checkCellDecompExtraPure 15) = true := by decide +kernel
private theorem de_15_9 : ((chunk15.certs.drop 72).take 2).all (checkCellDecompExtraPure 15) = true := by decide +kernel

theorem decompExtraPure_15_ok : ∀ c ∈ chunk15.certs, checkCellDecompExtraPure 15 c = true := by
  have h0 : ∀ c ∈ chunk15.certs.drop 0, checkCellDecompExtraPure 15 c = true :=
    (list_drop_mem_split 0 8 (List.all_eq_true.mp de_15_0) (list_drop_mem_split 8 8 (List.all_eq_true.mp de_15_1) (list_drop_mem_split 16 8 (List.all_eq_true.mp de_15_2) (list_drop_mem_split 24 8 (List.all_eq_true.mp de_15_3) (list_drop_mem_split 32 8 (List.all_eq_true.mp de_15_4) (list_drop_mem_split 40 8 (List.all_eq_true.mp de_15_5) (list_drop_mem_split 48 8 (List.all_eq_true.mp de_15_6) (list_drop_mem_split 56 8 (List.all_eq_true.mp de_15_7) (list_drop_mem_split 64 8 (List.all_eq_true.mp de_15_8) (list_drop_mem_split 72 2 (List.all_eq_true.mp de_15_9) (fun _ hc => by rw [show chunk15.certs.drop 74 = [] from rfl] at hc; cases hc)))))))))))
  simpa only [List.drop_zero] using h0

private theorem de_16_0 : ((chunk16.certs.drop 0).take 8).all (checkCellDecompExtraPure 16) = true := by decide +kernel
private theorem de_16_1 : ((chunk16.certs.drop 8).take 8).all (checkCellDecompExtraPure 16) = true := by decide +kernel
private theorem de_16_2 : ((chunk16.certs.drop 16).take 8).all (checkCellDecompExtraPure 16) = true := by decide +kernel
private theorem de_16_3 : ((chunk16.certs.drop 24).take 8).all (checkCellDecompExtraPure 16) = true := by decide +kernel
private theorem de_16_4 : ((chunk16.certs.drop 32).take 8).all (checkCellDecompExtraPure 16) = true := by decide +kernel
private theorem de_16_5 : ((chunk16.certs.drop 40).take 8).all (checkCellDecompExtraPure 16) = true := by decide +kernel
private theorem de_16_6 : ((chunk16.certs.drop 48).take 8).all (checkCellDecompExtraPure 16) = true := by decide +kernel
private theorem de_16_7 : ((chunk16.certs.drop 56).take 8).all (checkCellDecompExtraPure 16) = true := by decide +kernel
private theorem de_16_8 : ((chunk16.certs.drop 64).take 8).all (checkCellDecompExtraPure 16) = true := by decide +kernel
private theorem de_16_9 : ((chunk16.certs.drop 72).take 8).all (checkCellDecompExtraPure 16) = true := by decide +kernel
private theorem de_16_10 : ((chunk16.certs.drop 80).take 8).all (checkCellDecompExtraPure 16) = true := by decide +kernel
private theorem de_16_11 : ((chunk16.certs.drop 88).take 2).all (checkCellDecompExtraPure 16) = true := by decide +kernel

theorem decompExtraPure_16_ok : ∀ c ∈ chunk16.certs, checkCellDecompExtraPure 16 c = true := by
  have h0 : ∀ c ∈ chunk16.certs.drop 0, checkCellDecompExtraPure 16 c = true :=
    (list_drop_mem_split 0 8 (List.all_eq_true.mp de_16_0) (list_drop_mem_split 8 8 (List.all_eq_true.mp de_16_1) (list_drop_mem_split 16 8 (List.all_eq_true.mp de_16_2) (list_drop_mem_split 24 8 (List.all_eq_true.mp de_16_3) (list_drop_mem_split 32 8 (List.all_eq_true.mp de_16_4) (list_drop_mem_split 40 8 (List.all_eq_true.mp de_16_5) (list_drop_mem_split 48 8 (List.all_eq_true.mp de_16_6) (list_drop_mem_split 56 8 (List.all_eq_true.mp de_16_7) (list_drop_mem_split 64 8 (List.all_eq_true.mp de_16_8) (list_drop_mem_split 72 8 (List.all_eq_true.mp de_16_9) (list_drop_mem_split 80 8 (List.all_eq_true.mp de_16_10) (list_drop_mem_split 88 2 (List.all_eq_true.mp de_16_11) (fun _ hc => by rw [show chunk16.certs.drop 90 = [] from rfl] at hc; cases hc)))))))))))))
  simpa only [List.drop_zero] using h0

private theorem de_17_0 : ((chunk17.certs.drop 0).take 8).all (checkCellDecompExtraPure 17) = true := by decide +kernel
private theorem de_17_1 : ((chunk17.certs.drop 8).take 8).all (checkCellDecompExtraPure 17) = true := by decide +kernel
private theorem de_17_2 : ((chunk17.certs.drop 16).take 8).all (checkCellDecompExtraPure 17) = true := by decide +kernel
private theorem de_17_3 : ((chunk17.certs.drop 24).take 8).all (checkCellDecompExtraPure 17) = true := by decide +kernel
private theorem de_17_4 : ((chunk17.certs.drop 32).take 3).all (checkCellDecompExtraPure 17) = true := by decide +kernel

theorem decompExtraPure_17_ok : ∀ c ∈ chunk17.certs, checkCellDecompExtraPure 17 c = true := by
  have h0 : ∀ c ∈ chunk17.certs.drop 0, checkCellDecompExtraPure 17 c = true :=
    (list_drop_mem_split 0 8 (List.all_eq_true.mp de_17_0) (list_drop_mem_split 8 8 (List.all_eq_true.mp de_17_1) (list_drop_mem_split 16 8 (List.all_eq_true.mp de_17_2) (list_drop_mem_split 24 8 (List.all_eq_true.mp de_17_3) (list_drop_mem_split 32 3 (List.all_eq_true.mp de_17_4) (fun _ hc => by rw [show chunk17.certs.drop 35 = [] from rfl] at hc; cases hc))))))
  simpa only [List.drop_zero] using h0

private theorem de_18_0 : ((chunk18.certs.drop 0).take 8).all (checkCellDecompExtraPure 18) = true := by decide +kernel
private theorem de_18_1 : ((chunk18.certs.drop 8).take 8).all (checkCellDecompExtraPure 18) = true := by decide +kernel
private theorem de_18_2 : ((chunk18.certs.drop 16).take 8).all (checkCellDecompExtraPure 18) = true := by decide +kernel
private theorem de_18_3 : ((chunk18.certs.drop 24).take 8).all (checkCellDecompExtraPure 18) = true := by decide +kernel
private theorem de_18_4 : ((chunk18.certs.drop 32).take 4).all (checkCellDecompExtraPure 18) = true := by decide +kernel

theorem decompExtraPure_18_ok : ∀ c ∈ chunk18.certs, checkCellDecompExtraPure 18 c = true := by
  have h0 : ∀ c ∈ chunk18.certs.drop 0, checkCellDecompExtraPure 18 c = true :=
    (list_drop_mem_split 0 8 (List.all_eq_true.mp de_18_0) (list_drop_mem_split 8 8 (List.all_eq_true.mp de_18_1) (list_drop_mem_split 16 8 (List.all_eq_true.mp de_18_2) (list_drop_mem_split 24 8 (List.all_eq_true.mp de_18_3) (list_drop_mem_split 32 4 (List.all_eq_true.mp de_18_4) (fun _ hc => by rw [show chunk18.certs.drop 36 = [] from rfl] at hc; cases hc))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
