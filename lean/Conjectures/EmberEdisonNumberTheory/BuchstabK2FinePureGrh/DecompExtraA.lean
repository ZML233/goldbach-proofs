import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedDecompExtra01.PureChecker
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk08
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk09

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem de_01_0 : ((chunk01.certs.drop 0).take 8).all (checkCellDecompExtraPure 1) = true := by decide +kernel
private theorem de_01_1 : ((chunk01.certs.drop 8).take 8).all (checkCellDecompExtraPure 1) = true := by decide +kernel
private theorem de_01_2 : ((chunk01.certs.drop 16).take 8).all (checkCellDecompExtraPure 1) = true := by decide +kernel
private theorem de_01_3 : ((chunk01.certs.drop 24).take 8).all (checkCellDecompExtraPure 1) = true := by decide +kernel
private theorem de_01_4 : ((chunk01.certs.drop 32).take 8).all (checkCellDecompExtraPure 1) = true := by decide +kernel
private theorem de_01_5 : ((chunk01.certs.drop 40).take 8).all (checkCellDecompExtraPure 1) = true := by decide +kernel
private theorem de_01_6 : ((chunk01.certs.drop 48).take 8).all (checkCellDecompExtraPure 1) = true := by decide +kernel
private theorem de_01_7 : ((chunk01.certs.drop 56).take 8).all (checkCellDecompExtraPure 1) = true := by decide +kernel
private theorem de_01_8 : ((chunk01.certs.drop 64).take 8).all (checkCellDecompExtraPure 1) = true := by decide +kernel
private theorem de_01_9 : ((chunk01.certs.drop 72).take 8).all (checkCellDecompExtraPure 1) = true := by decide +kernel
private theorem de_01_10 : ((chunk01.certs.drop 80).take 8).all (checkCellDecompExtraPure 1) = true := by decide +kernel
private theorem de_01_11 : ((chunk01.certs.drop 88).take 8).all (checkCellDecompExtraPure 1) = true := by decide +kernel
private theorem de_01_12 : ((chunk01.certs.drop 96).take 6).all (checkCellDecompExtraPure 1) = true := by decide +kernel

theorem decompExtraPure_01_ok : ∀ c ∈ chunk01.certs, checkCellDecompExtraPure 1 c = true := by
  have h0 : ∀ c ∈ chunk01.certs.drop 0, checkCellDecompExtraPure 1 c = true :=
    (list_drop_mem_split 0 8 (List.all_eq_true.mp de_01_0) (list_drop_mem_split 8 8 (List.all_eq_true.mp de_01_1) (list_drop_mem_split 16 8 (List.all_eq_true.mp de_01_2) (list_drop_mem_split 24 8 (List.all_eq_true.mp de_01_3) (list_drop_mem_split 32 8 (List.all_eq_true.mp de_01_4) (list_drop_mem_split 40 8 (List.all_eq_true.mp de_01_5) (list_drop_mem_split 48 8 (List.all_eq_true.mp de_01_6) (list_drop_mem_split 56 8 (List.all_eq_true.mp de_01_7) (list_drop_mem_split 64 8 (List.all_eq_true.mp de_01_8) (list_drop_mem_split 72 8 (List.all_eq_true.mp de_01_9) (list_drop_mem_split 80 8 (List.all_eq_true.mp de_01_10) (list_drop_mem_split 88 8 (List.all_eq_true.mp de_01_11) (list_drop_mem_split 96 6 (List.all_eq_true.mp de_01_12) (fun _ hc => by rw [show chunk01.certs.drop 102 = [] from rfl] at hc; cases hc))))))))))))))
  simpa only [List.drop_zero] using h0

private theorem de_02_0 : ((chunk02.certs.drop 0).take 8).all (checkCellDecompExtraPure 2) = true := by decide +kernel
private theorem de_02_1 : ((chunk02.certs.drop 8).take 8).all (checkCellDecompExtraPure 2) = true := by decide +kernel
private theorem de_02_2 : ((chunk02.certs.drop 16).take 8).all (checkCellDecompExtraPure 2) = true := by decide +kernel
private theorem de_02_3 : ((chunk02.certs.drop 24).take 8).all (checkCellDecompExtraPure 2) = true := by decide +kernel
private theorem de_02_4 : ((chunk02.certs.drop 32).take 8).all (checkCellDecompExtraPure 2) = true := by decide +kernel
private theorem de_02_5 : ((chunk02.certs.drop 40).take 8).all (checkCellDecompExtraPure 2) = true := by decide +kernel
private theorem de_02_6 : ((chunk02.certs.drop 48).take 8).all (checkCellDecompExtraPure 2) = true := by decide +kernel
private theorem de_02_7 : ((chunk02.certs.drop 56).take 8).all (checkCellDecompExtraPure 2) = true := by decide +kernel
private theorem de_02_8 : ((chunk02.certs.drop 64).take 8).all (checkCellDecompExtraPure 2) = true := by decide +kernel
private theorem de_02_9 : ((chunk02.certs.drop 72).take 8).all (checkCellDecompExtraPure 2) = true := by decide +kernel
private theorem de_02_10 : ((chunk02.certs.drop 80).take 8).all (checkCellDecompExtraPure 2) = true := by decide +kernel
private theorem de_02_11 : ((chunk02.certs.drop 88).take 8).all (checkCellDecompExtraPure 2) = true := by decide +kernel
private theorem de_02_12 : ((chunk02.certs.drop 96).take 8).all (checkCellDecompExtraPure 2) = true := by decide +kernel
private theorem de_02_13 : ((chunk02.certs.drop 104).take 8).all (checkCellDecompExtraPure 2) = true := by decide +kernel
private theorem de_02_14 : ((chunk02.certs.drop 112).take 6).all (checkCellDecompExtraPure 2) = true := by decide +kernel

theorem decompExtraPure_02_ok : ∀ c ∈ chunk02.certs, checkCellDecompExtraPure 2 c = true := by
  have h0 : ∀ c ∈ chunk02.certs.drop 0, checkCellDecompExtraPure 2 c = true :=
    (list_drop_mem_split 0 8 (List.all_eq_true.mp de_02_0) (list_drop_mem_split 8 8 (List.all_eq_true.mp de_02_1) (list_drop_mem_split 16 8 (List.all_eq_true.mp de_02_2) (list_drop_mem_split 24 8 (List.all_eq_true.mp de_02_3) (list_drop_mem_split 32 8 (List.all_eq_true.mp de_02_4) (list_drop_mem_split 40 8 (List.all_eq_true.mp de_02_5) (list_drop_mem_split 48 8 (List.all_eq_true.mp de_02_6) (list_drop_mem_split 56 8 (List.all_eq_true.mp de_02_7) (list_drop_mem_split 64 8 (List.all_eq_true.mp de_02_8) (list_drop_mem_split 72 8 (List.all_eq_true.mp de_02_9) (list_drop_mem_split 80 8 (List.all_eq_true.mp de_02_10) (list_drop_mem_split 88 8 (List.all_eq_true.mp de_02_11) (list_drop_mem_split 96 8 (List.all_eq_true.mp de_02_12) (list_drop_mem_split 104 8 (List.all_eq_true.mp de_02_13) (list_drop_mem_split 112 6 (List.all_eq_true.mp de_02_14) (fun _ hc => by rw [show chunk02.certs.drop 118 = [] from rfl] at hc; cases hc))))))))))))))))
  simpa only [List.drop_zero] using h0

private theorem de_08_0 : ((chunk08.certs.drop 0).take 8).all (checkCellDecompExtraPure 8) = true := by decide +kernel
private theorem de_08_1 : ((chunk08.certs.drop 8).take 8).all (checkCellDecompExtraPure 8) = true := by decide +kernel
private theorem de_08_2 : ((chunk08.certs.drop 16).take 8).all (checkCellDecompExtraPure 8) = true := by decide +kernel
private theorem de_08_3 : ((chunk08.certs.drop 24).take 8).all (checkCellDecompExtraPure 8) = true := by decide +kernel
private theorem de_08_4 : ((chunk08.certs.drop 32).take 8).all (checkCellDecompExtraPure 8) = true := by decide +kernel
private theorem de_08_5 : ((chunk08.certs.drop 40).take 8).all (checkCellDecompExtraPure 8) = true := by decide +kernel
private theorem de_08_6 : ((chunk08.certs.drop 48).take 8).all (checkCellDecompExtraPure 8) = true := by decide +kernel
private theorem de_08_7 : ((chunk08.certs.drop 56).take 8).all (checkCellDecompExtraPure 8) = true := by decide +kernel
private theorem de_08_8 : ((chunk08.certs.drop 64).take 8).all (checkCellDecompExtraPure 8) = true := by decide +kernel
private theorem de_08_9 : ((chunk08.certs.drop 72).take 8).all (checkCellDecompExtraPure 8) = true := by decide +kernel
private theorem de_08_10 : ((chunk08.certs.drop 80).take 8).all (checkCellDecompExtraPure 8) = true := by decide +kernel
private theorem de_08_11 : ((chunk08.certs.drop 88).take 8).all (checkCellDecompExtraPure 8) = true := by decide +kernel
private theorem de_08_12 : ((chunk08.certs.drop 96).take 8).all (checkCellDecompExtraPure 8) = true := by decide +kernel
private theorem de_08_13 : ((chunk08.certs.drop 104).take 8).all (checkCellDecompExtraPure 8) = true := by decide +kernel
private theorem de_08_14 : ((chunk08.certs.drop 112).take 8).all (checkCellDecompExtraPure 8) = true := by decide +kernel
private theorem de_08_15 : ((chunk08.certs.drop 120).take 8).all (checkCellDecompExtraPure 8) = true := by decide +kernel

theorem decompExtraPure_08_ok : ∀ c ∈ chunk08.certs, checkCellDecompExtraPure 8 c = true := by
  have h0 : ∀ c ∈ chunk08.certs.drop 0, checkCellDecompExtraPure 8 c = true :=
    (list_drop_mem_split 0 8 (List.all_eq_true.mp de_08_0) (list_drop_mem_split 8 8 (List.all_eq_true.mp de_08_1) (list_drop_mem_split 16 8 (List.all_eq_true.mp de_08_2) (list_drop_mem_split 24 8 (List.all_eq_true.mp de_08_3) (list_drop_mem_split 32 8 (List.all_eq_true.mp de_08_4) (list_drop_mem_split 40 8 (List.all_eq_true.mp de_08_5) (list_drop_mem_split 48 8 (List.all_eq_true.mp de_08_6) (list_drop_mem_split 56 8 (List.all_eq_true.mp de_08_7) (list_drop_mem_split 64 8 (List.all_eq_true.mp de_08_8) (list_drop_mem_split 72 8 (List.all_eq_true.mp de_08_9) (list_drop_mem_split 80 8 (List.all_eq_true.mp de_08_10) (list_drop_mem_split 88 8 (List.all_eq_true.mp de_08_11) (list_drop_mem_split 96 8 (List.all_eq_true.mp de_08_12) (list_drop_mem_split 104 8 (List.all_eq_true.mp de_08_13) (list_drop_mem_split 112 8 (List.all_eq_true.mp de_08_14) (list_drop_mem_split 120 8 (List.all_eq_true.mp de_08_15) (fun _ hc => by rw [show chunk08.certs.drop 128 = [] from rfl] at hc; cases hc)))))))))))))))))
  simpa only [List.drop_zero] using h0

private theorem de_09_0 : ((chunk09.certs.drop 0).take 8).all (checkCellDecompExtraPure 9) = true := by decide +kernel
private theorem de_09_1 : ((chunk09.certs.drop 8).take 8).all (checkCellDecompExtraPure 9) = true := by decide +kernel
private theorem de_09_2 : ((chunk09.certs.drop 16).take 8).all (checkCellDecompExtraPure 9) = true := by decide +kernel
private theorem de_09_3 : ((chunk09.certs.drop 24).take 8).all (checkCellDecompExtraPure 9) = true := by decide +kernel
private theorem de_09_4 : ((chunk09.certs.drop 32).take 8).all (checkCellDecompExtraPure 9) = true := by decide +kernel
private theorem de_09_5 : ((chunk09.certs.drop 40).take 8).all (checkCellDecompExtraPure 9) = true := by decide +kernel
private theorem de_09_6 : ((chunk09.certs.drop 48).take 8).all (checkCellDecompExtraPure 9) = true := by decide +kernel
private theorem de_09_7 : ((chunk09.certs.drop 56).take 8).all (checkCellDecompExtraPure 9) = true := by decide +kernel
private theorem de_09_8 : ((chunk09.certs.drop 64).take 8).all (checkCellDecompExtraPure 9) = true := by decide +kernel
private theorem de_09_9 : ((chunk09.certs.drop 72).take 8).all (checkCellDecompExtraPure 9) = true := by decide +kernel
private theorem de_09_10 : ((chunk09.certs.drop 80).take 8).all (checkCellDecompExtraPure 9) = true := by decide +kernel
private theorem de_09_11 : ((chunk09.certs.drop 88).take 8).all (checkCellDecompExtraPure 9) = true := by decide +kernel
private theorem de_09_12 : ((chunk09.certs.drop 96).take 8).all (checkCellDecompExtraPure 9) = true := by decide +kernel
private theorem de_09_13 : ((chunk09.certs.drop 104).take 8).all (checkCellDecompExtraPure 9) = true := by decide +kernel
private theorem de_09_14 : ((chunk09.certs.drop 112).take 8).all (checkCellDecompExtraPure 9) = true := by decide +kernel
private theorem de_09_15 : ((chunk09.certs.drop 120).take 4).all (checkCellDecompExtraPure 9) = true := by decide +kernel

theorem decompExtraPure_09_ok : ∀ c ∈ chunk09.certs, checkCellDecompExtraPure 9 c = true := by
  have h0 : ∀ c ∈ chunk09.certs.drop 0, checkCellDecompExtraPure 9 c = true :=
    (list_drop_mem_split 0 8 (List.all_eq_true.mp de_09_0) (list_drop_mem_split 8 8 (List.all_eq_true.mp de_09_1) (list_drop_mem_split 16 8 (List.all_eq_true.mp de_09_2) (list_drop_mem_split 24 8 (List.all_eq_true.mp de_09_3) (list_drop_mem_split 32 8 (List.all_eq_true.mp de_09_4) (list_drop_mem_split 40 8 (List.all_eq_true.mp de_09_5) (list_drop_mem_split 48 8 (List.all_eq_true.mp de_09_6) (list_drop_mem_split 56 8 (List.all_eq_true.mp de_09_7) (list_drop_mem_split 64 8 (List.all_eq_true.mp de_09_8) (list_drop_mem_split 72 8 (List.all_eq_true.mp de_09_9) (list_drop_mem_split 80 8 (List.all_eq_true.mp de_09_10) (list_drop_mem_split 88 8 (List.all_eq_true.mp de_09_11) (list_drop_mem_split 96 8 (List.all_eq_true.mp de_09_12) (list_drop_mem_split 104 8 (List.all_eq_true.mp de_09_13) (list_drop_mem_split 112 8 (List.all_eq_true.mp de_09_14) (list_drop_mem_split 120 4 (List.all_eq_true.mp de_09_15) (fun _ hc => by rw [show chunk09.certs.drop 124 = [] from rfl] at hc; cases hc)))))))))))))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
