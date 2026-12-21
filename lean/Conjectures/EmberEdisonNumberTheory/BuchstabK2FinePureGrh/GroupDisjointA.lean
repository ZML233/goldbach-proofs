import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedDisjointness.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwGroupDisjointCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk07
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk08
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk09

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem gd_01_0 : ((chunk01.certs.drop 0).take 12).all (checkCellDisjointAndBnd 1) = true := by decide +kernel
private theorem gd_01_1 : ((chunk01.certs.drop 12).take 12).all (checkCellDisjointAndBnd 1) = true := by decide +kernel
private theorem gd_01_2 : ((chunk01.certs.drop 24).take 12).all (checkCellDisjointAndBnd 1) = true := by decide +kernel
private theorem gd_01_3 : ((chunk01.certs.drop 36).take 12).all (checkCellDisjointAndBnd 1) = true := by decide +kernel
private theorem gd_01_4 : ((chunk01.certs.drop 48).take 12).all (checkCellDisjointAndBnd 1) = true := by decide +kernel
private theorem gd_01_5 : ((chunk01.certs.drop 60).take 12).all (checkCellDisjointAndBnd 1) = true := by decide +kernel
private theorem gd_01_6 : ((chunk01.certs.drop 72).take 12).all (checkCellDisjointAndBnd 1) = true := by decide +kernel
private theorem gd_01_7 : ((chunk01.certs.drop 84).take 12).all (checkCellDisjointAndBnd 1) = true := by decide +kernel
private theorem gd_01_8 : ((chunk01.certs.drop 96).take 6).all (checkCellDisjointAndBnd 1) = true := by decide +kernel

theorem groupDisjoint_01_ok : ∀ c ∈ chunk01.certs, checkCellDisjointAndBnd 1 c = true := by
  have h0 : ∀ c ∈ chunk01.certs.drop 0, checkCellDisjointAndBnd 1 c = true :=
    (list_drop_mem_split 0 12 (List.all_eq_true.mp gd_01_0) (list_drop_mem_split 12 12 (List.all_eq_true.mp gd_01_1) (list_drop_mem_split 24 12 (List.all_eq_true.mp gd_01_2) (list_drop_mem_split 36 12 (List.all_eq_true.mp gd_01_3) (list_drop_mem_split 48 12 (List.all_eq_true.mp gd_01_4) (list_drop_mem_split 60 12 (List.all_eq_true.mp gd_01_5) (list_drop_mem_split 72 12 (List.all_eq_true.mp gd_01_6) (list_drop_mem_split 84 12 (List.all_eq_true.mp gd_01_7) (list_drop_mem_split 96 6 (List.all_eq_true.mp gd_01_8) (fun _ hc => by rw [show chunk01.certs.drop 102 = [] from rfl] at hc; cases hc))))))))))
  simpa only [List.drop_zero] using h0

private theorem gd_02_0 : ((chunk02.certs.drop 0).take 12).all (checkCellDisjointAndBnd 2) = true := by decide +kernel
private theorem gd_02_1 : ((chunk02.certs.drop 12).take 12).all (checkCellDisjointAndBnd 2) = true := by decide +kernel
private theorem gd_02_2 : ((chunk02.certs.drop 24).take 12).all (checkCellDisjointAndBnd 2) = true := by decide +kernel
private theorem gd_02_3 : ((chunk02.certs.drop 36).take 12).all (checkCellDisjointAndBnd 2) = true := by decide +kernel
private theorem gd_02_4 : ((chunk02.certs.drop 48).take 12).all (checkCellDisjointAndBnd 2) = true := by decide +kernel
private theorem gd_02_5 : ((chunk02.certs.drop 60).take 12).all (checkCellDisjointAndBnd 2) = true := by decide +kernel
private theorem gd_02_6 : ((chunk02.certs.drop 72).take 12).all (checkCellDisjointAndBnd 2) = true := by decide +kernel
private theorem gd_02_7 : ((chunk02.certs.drop 84).take 12).all (checkCellDisjointAndBnd 2) = true := by decide +kernel
private theorem gd_02_8 : ((chunk02.certs.drop 96).take 12).all (checkCellDisjointAndBnd 2) = true := by decide +kernel
private theorem gd_02_9 : ((chunk02.certs.drop 108).take 10).all (checkCellDisjointAndBnd 2) = true := by decide +kernel

theorem groupDisjoint_02_ok : ∀ c ∈ chunk02.certs, checkCellDisjointAndBnd 2 c = true := by
  have h0 : ∀ c ∈ chunk02.certs.drop 0, checkCellDisjointAndBnd 2 c = true :=
    (list_drop_mem_split 0 12 (List.all_eq_true.mp gd_02_0) (list_drop_mem_split 12 12 (List.all_eq_true.mp gd_02_1) (list_drop_mem_split 24 12 (List.all_eq_true.mp gd_02_2) (list_drop_mem_split 36 12 (List.all_eq_true.mp gd_02_3) (list_drop_mem_split 48 12 (List.all_eq_true.mp gd_02_4) (list_drop_mem_split 60 12 (List.all_eq_true.mp gd_02_5) (list_drop_mem_split 72 12 (List.all_eq_true.mp gd_02_6) (list_drop_mem_split 84 12 (List.all_eq_true.mp gd_02_7) (list_drop_mem_split 96 12 (List.all_eq_true.mp gd_02_8) (list_drop_mem_split 108 10 (List.all_eq_true.mp gd_02_9) (fun _ hc => by rw [show chunk02.certs.drop 118 = [] from rfl] at hc; cases hc)))))))))))
  simpa only [List.drop_zero] using h0

private theorem gd_03_0 : ((chunk03.certs.drop 0).take 12).all (checkCellDisjointAndBnd 3) = true := by decide +kernel
private theorem gd_03_1 : ((chunk03.certs.drop 12).take 12).all (checkCellDisjointAndBnd 3) = true := by decide +kernel
private theorem gd_03_2 : ((chunk03.certs.drop 24).take 12).all (checkCellDisjointAndBnd 3) = true := by decide +kernel
private theorem gd_03_3 : ((chunk03.certs.drop 36).take 12).all (checkCellDisjointAndBnd 3) = true := by decide +kernel
private theorem gd_03_4 : ((chunk03.certs.drop 48).take 12).all (checkCellDisjointAndBnd 3) = true := by decide +kernel
private theorem gd_03_5 : ((chunk03.certs.drop 60).take 12).all (checkCellDisjointAndBnd 3) = true := by decide +kernel
private theorem gd_03_6 : ((chunk03.certs.drop 72).take 12).all (checkCellDisjointAndBnd 3) = true := by decide +kernel
private theorem gd_03_7 : ((chunk03.certs.drop 84).take 12).all (checkCellDisjointAndBnd 3) = true := by decide +kernel
private theorem gd_03_8 : ((chunk03.certs.drop 96).take 12).all (checkCellDisjointAndBnd 3) = true := by decide +kernel
private theorem gd_03_9 : ((chunk03.certs.drop 108).take 12).all (checkCellDisjointAndBnd 3) = true := by decide +kernel
private theorem gd_03_10 : ((chunk03.certs.drop 120).take 12).all (checkCellDisjointAndBnd 3) = true := by decide +kernel

theorem groupDisjoint_03_ok : ∀ c ∈ chunk03.certs, checkCellDisjointAndBnd 3 c = true := by
  have h0 : ∀ c ∈ chunk03.certs.drop 0, checkCellDisjointAndBnd 3 c = true :=
    (list_drop_mem_split 0 12 (List.all_eq_true.mp gd_03_0) (list_drop_mem_split 12 12 (List.all_eq_true.mp gd_03_1) (list_drop_mem_split 24 12 (List.all_eq_true.mp gd_03_2) (list_drop_mem_split 36 12 (List.all_eq_true.mp gd_03_3) (list_drop_mem_split 48 12 (List.all_eq_true.mp gd_03_4) (list_drop_mem_split 60 12 (List.all_eq_true.mp gd_03_5) (list_drop_mem_split 72 12 (List.all_eq_true.mp gd_03_6) (list_drop_mem_split 84 12 (List.all_eq_true.mp gd_03_7) (list_drop_mem_split 96 12 (List.all_eq_true.mp gd_03_8) (list_drop_mem_split 108 12 (List.all_eq_true.mp gd_03_9) (list_drop_mem_split 120 12 (List.all_eq_true.mp gd_03_10) (fun _ hc => by rw [show chunk03.certs.drop 132 = [] from rfl] at hc; cases hc))))))))))))
  simpa only [List.drop_zero] using h0

private theorem gd_04_0 : ((chunk04.certs.drop 0).take 12).all (checkCellDisjointAndBnd 4) = true := by decide +kernel
private theorem gd_04_1 : ((chunk04.certs.drop 12).take 12).all (checkCellDisjointAndBnd 4) = true := by decide +kernel
private theorem gd_04_2 : ((chunk04.certs.drop 24).take 12).all (checkCellDisjointAndBnd 4) = true := by decide +kernel
private theorem gd_04_3 : ((chunk04.certs.drop 36).take 12).all (checkCellDisjointAndBnd 4) = true := by decide +kernel
private theorem gd_04_4 : ((chunk04.certs.drop 48).take 12).all (checkCellDisjointAndBnd 4) = true := by decide +kernel
private theorem gd_04_5 : ((chunk04.certs.drop 60).take 12).all (checkCellDisjointAndBnd 4) = true := by decide +kernel
private theorem gd_04_6 : ((chunk04.certs.drop 72).take 12).all (checkCellDisjointAndBnd 4) = true := by decide +kernel
private theorem gd_04_7 : ((chunk04.certs.drop 84).take 12).all (checkCellDisjointAndBnd 4) = true := by decide +kernel
private theorem gd_04_8 : ((chunk04.certs.drop 96).take 12).all (checkCellDisjointAndBnd 4) = true := by decide +kernel
private theorem gd_04_9 : ((chunk04.certs.drop 108).take 12).all (checkCellDisjointAndBnd 4) = true := by decide +kernel
private theorem gd_04_10 : ((chunk04.certs.drop 120).take 12).all (checkCellDisjointAndBnd 4) = true := by decide +kernel
private theorem gd_04_11 : ((chunk04.certs.drop 132).take 12).all (checkCellDisjointAndBnd 4) = true := by decide +kernel
private theorem gd_04_12 : ((chunk04.certs.drop 144).take 9).all (checkCellDisjointAndBnd 4) = true := by decide +kernel

theorem groupDisjoint_04_ok : ∀ c ∈ chunk04.certs, checkCellDisjointAndBnd 4 c = true := by
  have h0 : ∀ c ∈ chunk04.certs.drop 0, checkCellDisjointAndBnd 4 c = true :=
    (list_drop_mem_split 0 12 (List.all_eq_true.mp gd_04_0) (list_drop_mem_split 12 12 (List.all_eq_true.mp gd_04_1) (list_drop_mem_split 24 12 (List.all_eq_true.mp gd_04_2) (list_drop_mem_split 36 12 (List.all_eq_true.mp gd_04_3) (list_drop_mem_split 48 12 (List.all_eq_true.mp gd_04_4) (list_drop_mem_split 60 12 (List.all_eq_true.mp gd_04_5) (list_drop_mem_split 72 12 (List.all_eq_true.mp gd_04_6) (list_drop_mem_split 84 12 (List.all_eq_true.mp gd_04_7) (list_drop_mem_split 96 12 (List.all_eq_true.mp gd_04_8) (list_drop_mem_split 108 12 (List.all_eq_true.mp gd_04_9) (list_drop_mem_split 120 12 (List.all_eq_true.mp gd_04_10) (list_drop_mem_split 132 12 (List.all_eq_true.mp gd_04_11) (list_drop_mem_split 144 9 (List.all_eq_true.mp gd_04_12) (fun _ hc => by rw [show chunk04.certs.drop 153 = [] from rfl] at hc; cases hc))))))))))))))
  simpa only [List.drop_zero] using h0

private theorem gd_05_0 : ((chunk05.certs.drop 0).take 12).all (checkCellDisjointAndBnd 5) = true := by decide +kernel
private theorem gd_05_1 : ((chunk05.certs.drop 12).take 12).all (checkCellDisjointAndBnd 5) = true := by decide +kernel
private theorem gd_05_2 : ((chunk05.certs.drop 24).take 12).all (checkCellDisjointAndBnd 5) = true := by decide +kernel
private theorem gd_05_3 : ((chunk05.certs.drop 36).take 12).all (checkCellDisjointAndBnd 5) = true := by decide +kernel
private theorem gd_05_4 : ((chunk05.certs.drop 48).take 12).all (checkCellDisjointAndBnd 5) = true := by decide +kernel
private theorem gd_05_5 : ((chunk05.certs.drop 60).take 12).all (checkCellDisjointAndBnd 5) = true := by decide +kernel
private theorem gd_05_6 : ((chunk05.certs.drop 72).take 12).all (checkCellDisjointAndBnd 5) = true := by decide +kernel
private theorem gd_05_7 : ((chunk05.certs.drop 84).take 12).all (checkCellDisjointAndBnd 5) = true := by decide +kernel
private theorem gd_05_8 : ((chunk05.certs.drop 96).take 12).all (checkCellDisjointAndBnd 5) = true := by decide +kernel
private theorem gd_05_9 : ((chunk05.certs.drop 108).take 12).all (checkCellDisjointAndBnd 5) = true := by decide +kernel
private theorem gd_05_10 : ((chunk05.certs.drop 120).take 12).all (checkCellDisjointAndBnd 5) = true := by decide +kernel
private theorem gd_05_11 : ((chunk05.certs.drop 132).take 11).all (checkCellDisjointAndBnd 5) = true := by decide +kernel

theorem groupDisjoint_05_ok : ∀ c ∈ chunk05.certs, checkCellDisjointAndBnd 5 c = true := by
  have h0 : ∀ c ∈ chunk05.certs.drop 0, checkCellDisjointAndBnd 5 c = true :=
    (list_drop_mem_split 0 12 (List.all_eq_true.mp gd_05_0) (list_drop_mem_split 12 12 (List.all_eq_true.mp gd_05_1) (list_drop_mem_split 24 12 (List.all_eq_true.mp gd_05_2) (list_drop_mem_split 36 12 (List.all_eq_true.mp gd_05_3) (list_drop_mem_split 48 12 (List.all_eq_true.mp gd_05_4) (list_drop_mem_split 60 12 (List.all_eq_true.mp gd_05_5) (list_drop_mem_split 72 12 (List.all_eq_true.mp gd_05_6) (list_drop_mem_split 84 12 (List.all_eq_true.mp gd_05_7) (list_drop_mem_split 96 12 (List.all_eq_true.mp gd_05_8) (list_drop_mem_split 108 12 (List.all_eq_true.mp gd_05_9) (list_drop_mem_split 120 12 (List.all_eq_true.mp gd_05_10) (list_drop_mem_split 132 11 (List.all_eq_true.mp gd_05_11) (fun _ hc => by rw [show chunk05.certs.drop 143 = [] from rfl] at hc; cases hc)))))))))))))
  simpa only [List.drop_zero] using h0

private theorem gd_06_0 : ((chunk06.certs.drop 0).take 12).all (checkCellDisjointAndBnd 6) = true := by decide +kernel
private theorem gd_06_1 : ((chunk06.certs.drop 12).take 12).all (checkCellDisjointAndBnd 6) = true := by decide +kernel
private theorem gd_06_2 : ((chunk06.certs.drop 24).take 12).all (checkCellDisjointAndBnd 6) = true := by decide +kernel
private theorem gd_06_3 : ((chunk06.certs.drop 36).take 12).all (checkCellDisjointAndBnd 6) = true := by decide +kernel
private theorem gd_06_4 : ((chunk06.certs.drop 48).take 12).all (checkCellDisjointAndBnd 6) = true := by decide +kernel
private theorem gd_06_5 : ((chunk06.certs.drop 60).take 12).all (checkCellDisjointAndBnd 6) = true := by decide +kernel
private theorem gd_06_6 : ((chunk06.certs.drop 72).take 12).all (checkCellDisjointAndBnd 6) = true := by decide +kernel
private theorem gd_06_7 : ((chunk06.certs.drop 84).take 12).all (checkCellDisjointAndBnd 6) = true := by decide +kernel
private theorem gd_06_8 : ((chunk06.certs.drop 96).take 12).all (checkCellDisjointAndBnd 6) = true := by decide +kernel
private theorem gd_06_9 : ((chunk06.certs.drop 108).take 12).all (checkCellDisjointAndBnd 6) = true := by decide +kernel
private theorem gd_06_10 : ((chunk06.certs.drop 120).take 12).all (checkCellDisjointAndBnd 6) = true := by decide +kernel
private theorem gd_06_11 : ((chunk06.certs.drop 132).take 5).all (checkCellDisjointAndBnd 6) = true := by decide +kernel

theorem groupDisjoint_06_ok : ∀ c ∈ chunk06.certs, checkCellDisjointAndBnd 6 c = true := by
  have h0 : ∀ c ∈ chunk06.certs.drop 0, checkCellDisjointAndBnd 6 c = true :=
    (list_drop_mem_split 0 12 (List.all_eq_true.mp gd_06_0) (list_drop_mem_split 12 12 (List.all_eq_true.mp gd_06_1) (list_drop_mem_split 24 12 (List.all_eq_true.mp gd_06_2) (list_drop_mem_split 36 12 (List.all_eq_true.mp gd_06_3) (list_drop_mem_split 48 12 (List.all_eq_true.mp gd_06_4) (list_drop_mem_split 60 12 (List.all_eq_true.mp gd_06_5) (list_drop_mem_split 72 12 (List.all_eq_true.mp gd_06_6) (list_drop_mem_split 84 12 (List.all_eq_true.mp gd_06_7) (list_drop_mem_split 96 12 (List.all_eq_true.mp gd_06_8) (list_drop_mem_split 108 12 (List.all_eq_true.mp gd_06_9) (list_drop_mem_split 120 12 (List.all_eq_true.mp gd_06_10) (list_drop_mem_split 132 5 (List.all_eq_true.mp gd_06_11) (fun _ hc => by rw [show chunk06.certs.drop 137 = [] from rfl] at hc; cases hc)))))))))))))
  simpa only [List.drop_zero] using h0

private theorem gd_07_0 : ((chunk07.certs.drop 0).take 12).all (checkCellDisjointAndBnd 7) = true := by decide +kernel
private theorem gd_07_1 : ((chunk07.certs.drop 12).take 12).all (checkCellDisjointAndBnd 7) = true := by decide +kernel
private theorem gd_07_2 : ((chunk07.certs.drop 24).take 12).all (checkCellDisjointAndBnd 7) = true := by decide +kernel
private theorem gd_07_3 : ((chunk07.certs.drop 36).take 12).all (checkCellDisjointAndBnd 7) = true := by decide +kernel
private theorem gd_07_4 : ((chunk07.certs.drop 48).take 12).all (checkCellDisjointAndBnd 7) = true := by decide +kernel
private theorem gd_07_5 : ((chunk07.certs.drop 60).take 12).all (checkCellDisjointAndBnd 7) = true := by decide +kernel
private theorem gd_07_6 : ((chunk07.certs.drop 72).take 12).all (checkCellDisjointAndBnd 7) = true := by decide +kernel
private theorem gd_07_7 : ((chunk07.certs.drop 84).take 12).all (checkCellDisjointAndBnd 7) = true := by decide +kernel
private theorem gd_07_8 : ((chunk07.certs.drop 96).take 12).all (checkCellDisjointAndBnd 7) = true := by decide +kernel
private theorem gd_07_9 : ((chunk07.certs.drop 108).take 12).all (checkCellDisjointAndBnd 7) = true := by decide +kernel
private theorem gd_07_10 : ((chunk07.certs.drop 120).take 12).all (checkCellDisjointAndBnd 7) = true := by decide +kernel

theorem groupDisjoint_07_ok : ∀ c ∈ chunk07.certs, checkCellDisjointAndBnd 7 c = true := by
  have h0 : ∀ c ∈ chunk07.certs.drop 0, checkCellDisjointAndBnd 7 c = true :=
    (list_drop_mem_split 0 12 (List.all_eq_true.mp gd_07_0) (list_drop_mem_split 12 12 (List.all_eq_true.mp gd_07_1) (list_drop_mem_split 24 12 (List.all_eq_true.mp gd_07_2) (list_drop_mem_split 36 12 (List.all_eq_true.mp gd_07_3) (list_drop_mem_split 48 12 (List.all_eq_true.mp gd_07_4) (list_drop_mem_split 60 12 (List.all_eq_true.mp gd_07_5) (list_drop_mem_split 72 12 (List.all_eq_true.mp gd_07_6) (list_drop_mem_split 84 12 (List.all_eq_true.mp gd_07_7) (list_drop_mem_split 96 12 (List.all_eq_true.mp gd_07_8) (list_drop_mem_split 108 12 (List.all_eq_true.mp gd_07_9) (list_drop_mem_split 120 12 (List.all_eq_true.mp gd_07_10) (fun _ hc => by rw [show chunk07.certs.drop 132 = [] from rfl] at hc; cases hc))))))))))))
  simpa only [List.drop_zero] using h0

private theorem gd_08_0 : ((chunk08.certs.drop 0).take 12).all (checkCellDisjointAndBnd 8) = true := by decide +kernel
private theorem gd_08_1 : ((chunk08.certs.drop 12).take 12).all (checkCellDisjointAndBnd 8) = true := by decide +kernel
private theorem gd_08_2 : ((chunk08.certs.drop 24).take 12).all (checkCellDisjointAndBnd 8) = true := by decide +kernel
private theorem gd_08_3 : ((chunk08.certs.drop 36).take 12).all (checkCellDisjointAndBnd 8) = true := by decide +kernel
private theorem gd_08_4 : ((chunk08.certs.drop 48).take 12).all (checkCellDisjointAndBnd 8) = true := by decide +kernel
private theorem gd_08_5 : ((chunk08.certs.drop 60).take 12).all (checkCellDisjointAndBnd 8) = true := by decide +kernel
private theorem gd_08_6 : ((chunk08.certs.drop 72).take 12).all (checkCellDisjointAndBnd 8) = true := by decide +kernel
private theorem gd_08_7 : ((chunk08.certs.drop 84).take 12).all (checkCellDisjointAndBnd 8) = true := by decide +kernel
private theorem gd_08_8 : ((chunk08.certs.drop 96).take 12).all (checkCellDisjointAndBnd 8) = true := by decide +kernel
private theorem gd_08_9 : ((chunk08.certs.drop 108).take 12).all (checkCellDisjointAndBnd 8) = true := by decide +kernel
private theorem gd_08_10 : ((chunk08.certs.drop 120).take 8).all (checkCellDisjointAndBnd 8) = true := by decide +kernel

theorem groupDisjoint_08_ok : ∀ c ∈ chunk08.certs, checkCellDisjointAndBnd 8 c = true := by
  have h0 : ∀ c ∈ chunk08.certs.drop 0, checkCellDisjointAndBnd 8 c = true :=
    (list_drop_mem_split 0 12 (List.all_eq_true.mp gd_08_0) (list_drop_mem_split 12 12 (List.all_eq_true.mp gd_08_1) (list_drop_mem_split 24 12 (List.all_eq_true.mp gd_08_2) (list_drop_mem_split 36 12 (List.all_eq_true.mp gd_08_3) (list_drop_mem_split 48 12 (List.all_eq_true.mp gd_08_4) (list_drop_mem_split 60 12 (List.all_eq_true.mp gd_08_5) (list_drop_mem_split 72 12 (List.all_eq_true.mp gd_08_6) (list_drop_mem_split 84 12 (List.all_eq_true.mp gd_08_7) (list_drop_mem_split 96 12 (List.all_eq_true.mp gd_08_8) (list_drop_mem_split 108 12 (List.all_eq_true.mp gd_08_9) (list_drop_mem_split 120 8 (List.all_eq_true.mp gd_08_10) (fun _ hc => by rw [show chunk08.certs.drop 128 = [] from rfl] at hc; cases hc))))))))))))
  simpa only [List.drop_zero] using h0

private theorem gd_09_0 : ((chunk09.certs.drop 0).take 12).all (checkCellDisjointAndBnd 9) = true := by decide +kernel
private theorem gd_09_1 : ((chunk09.certs.drop 12).take 12).all (checkCellDisjointAndBnd 9) = true := by decide +kernel
private theorem gd_09_2 : ((chunk09.certs.drop 24).take 12).all (checkCellDisjointAndBnd 9) = true := by decide +kernel
private theorem gd_09_3 : ((chunk09.certs.drop 36).take 12).all (checkCellDisjointAndBnd 9) = true := by decide +kernel
private theorem gd_09_4 : ((chunk09.certs.drop 48).take 12).all (checkCellDisjointAndBnd 9) = true := by decide +kernel
private theorem gd_09_5 : ((chunk09.certs.drop 60).take 12).all (checkCellDisjointAndBnd 9) = true := by decide +kernel
private theorem gd_09_6 : ((chunk09.certs.drop 72).take 12).all (checkCellDisjointAndBnd 9) = true := by decide +kernel
private theorem gd_09_7 : ((chunk09.certs.drop 84).take 12).all (checkCellDisjointAndBnd 9) = true := by decide +kernel
private theorem gd_09_8 : ((chunk09.certs.drop 96).take 12).all (checkCellDisjointAndBnd 9) = true := by decide +kernel
private theorem gd_09_9 : ((chunk09.certs.drop 108).take 12).all (checkCellDisjointAndBnd 9) = true := by decide +kernel
private theorem gd_09_10 : ((chunk09.certs.drop 120).take 4).all (checkCellDisjointAndBnd 9) = true := by decide +kernel

theorem groupDisjoint_09_ok : ∀ c ∈ chunk09.certs, checkCellDisjointAndBnd 9 c = true := by
  have h0 : ∀ c ∈ chunk09.certs.drop 0, checkCellDisjointAndBnd 9 c = true :=
    (list_drop_mem_split 0 12 (List.all_eq_true.mp gd_09_0) (list_drop_mem_split 12 12 (List.all_eq_true.mp gd_09_1) (list_drop_mem_split 24 12 (List.all_eq_true.mp gd_09_2) (list_drop_mem_split 36 12 (List.all_eq_true.mp gd_09_3) (list_drop_mem_split 48 12 (List.all_eq_true.mp gd_09_4) (list_drop_mem_split 60 12 (List.all_eq_true.mp gd_09_5) (list_drop_mem_split 72 12 (List.all_eq_true.mp gd_09_6) (list_drop_mem_split 84 12 (List.all_eq_true.mp gd_09_7) (list_drop_mem_split 96 12 (List.all_eq_true.mp gd_09_8) (list_drop_mem_split 108 12 (List.all_eq_true.mp gd_09_9) (list_drop_mem_split 120 4 (List.all_eq_true.mp gd_09_10) (fun _ hc => by rw [show chunk09.certs.drop 124 = [] from rfl] at hc; cases hc))))))))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
