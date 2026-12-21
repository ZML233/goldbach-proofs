import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB01P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB01P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB02P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB02P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB03P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB03P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB04P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB04P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB05P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB05P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB06P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB06P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB07P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB07P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB08P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB08P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB09P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB09P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB10P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB10P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB11P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB11P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB12P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB12P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB13P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB13P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB13P03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB14P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB14P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB14P03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB15P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB15P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB15P03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB16P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB16P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB17P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB18P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB18P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB18P03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB18P04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB18P05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB18P06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB18P07
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB18P08
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB18P09
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB18P10
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB18P11
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB18P12
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB18P13
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB18P14
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CB18P15

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem swCellBoth_01_ok : ∀ c ∈ chunk01.certs, CellCheckValid inv128Val 1 c ∧ CellSmoothedF1RoundedValid inv128Val 1 c := by
  have h0 : ∀ c ∈ chunk01.certs.drop 0, CellCheckValid inv128Val 1 c ∧ CellSmoothedF1RoundedValid inv128Val 1 c :=
    (list_drop_mem_split 0 51 cellBoth_01_p01_ok (list_drop_mem_split 51 51 cellBoth_01_p02_ok (fun _ hc => by rw [show chunk01.certs.drop 102 = [] from rfl] at hc; cases hc)))
  simpa only [List.drop_zero] using h0
theorem swCellCheck_01_ok : ∀ c ∈ chunk01.certs, CellCheckValid inv128Val 1 c := fun c hc => (swCellBoth_01_ok c hc).1
theorem swF1Rounded_01_ok : ∀ c ∈ chunk01.certs, CellSmoothedF1RoundedValid inv128Val 1 c := fun c hc => (swCellBoth_01_ok c hc).2

private theorem swCellBoth_02_ok : ∀ c ∈ chunk02.certs, CellCheckValid inv128Val 2 c ∧ CellSmoothedF1RoundedValid inv128Val 2 c := by
  have h0 : ∀ c ∈ chunk02.certs.drop 0, CellCheckValid inv128Val 2 c ∧ CellSmoothedF1RoundedValid inv128Val 2 c :=
    (list_drop_mem_split 0 59 cellBoth_02_p01_ok (list_drop_mem_split 59 59 cellBoth_02_p02_ok (fun _ hc => by rw [show chunk02.certs.drop 118 = [] from rfl] at hc; cases hc)))
  simpa only [List.drop_zero] using h0
theorem swCellCheck_02_ok : ∀ c ∈ chunk02.certs, CellCheckValid inv128Val 2 c := fun c hc => (swCellBoth_02_ok c hc).1
theorem swF1Rounded_02_ok : ∀ c ∈ chunk02.certs, CellSmoothedF1RoundedValid inv128Val 2 c := fun c hc => (swCellBoth_02_ok c hc).2

private theorem swCellBoth_03_ok : ∀ c ∈ chunk03.certs, CellCheckValid inv128Val 3 c ∧ CellSmoothedF1RoundedValid inv128Val 3 c := by
  have h0 : ∀ c ∈ chunk03.certs.drop 0, CellCheckValid inv128Val 3 c ∧ CellSmoothedF1RoundedValid inv128Val 3 c :=
    (list_drop_mem_split 0 66 cellBoth_03_p01_ok (list_drop_mem_split 66 66 cellBoth_03_p02_ok (fun _ hc => by rw [show chunk03.certs.drop 132 = [] from rfl] at hc; cases hc)))
  simpa only [List.drop_zero] using h0
theorem swCellCheck_03_ok : ∀ c ∈ chunk03.certs, CellCheckValid inv128Val 3 c := fun c hc => (swCellBoth_03_ok c hc).1
theorem swF1Rounded_03_ok : ∀ c ∈ chunk03.certs, CellSmoothedF1RoundedValid inv128Val 3 c := fun c hc => (swCellBoth_03_ok c hc).2

private theorem swCellBoth_04_ok : ∀ c ∈ chunk04.certs, CellCheckValid inv128Val 4 c ∧ CellSmoothedF1RoundedValid inv128Val 4 c := by
  have h0 : ∀ c ∈ chunk04.certs.drop 0, CellCheckValid inv128Val 4 c ∧ CellSmoothedF1RoundedValid inv128Val 4 c :=
    (list_drop_mem_split 0 76 cellBoth_04_p01_ok (list_drop_mem_split 76 77 cellBoth_04_p02_ok (fun _ hc => by rw [show chunk04.certs.drop 153 = [] from rfl] at hc; cases hc)))
  simpa only [List.drop_zero] using h0
theorem swCellCheck_04_ok : ∀ c ∈ chunk04.certs, CellCheckValid inv128Val 4 c := fun c hc => (swCellBoth_04_ok c hc).1
theorem swF1Rounded_04_ok : ∀ c ∈ chunk04.certs, CellSmoothedF1RoundedValid inv128Val 4 c := fun c hc => (swCellBoth_04_ok c hc).2

private theorem swCellBoth_05_ok : ∀ c ∈ chunk05.certs, CellCheckValid inv128Val 5 c ∧ CellSmoothedF1RoundedValid inv128Val 5 c := by
  have h0 : ∀ c ∈ chunk05.certs.drop 0, CellCheckValid inv128Val 5 c ∧ CellSmoothedF1RoundedValid inv128Val 5 c :=
    (list_drop_mem_split 0 71 cellBoth_05_p01_ok (list_drop_mem_split 71 72 cellBoth_05_p02_ok (fun _ hc => by rw [show chunk05.certs.drop 143 = [] from rfl] at hc; cases hc)))
  simpa only [List.drop_zero] using h0
theorem swCellCheck_05_ok : ∀ c ∈ chunk05.certs, CellCheckValid inv128Val 5 c := fun c hc => (swCellBoth_05_ok c hc).1
theorem swF1Rounded_05_ok : ∀ c ∈ chunk05.certs, CellSmoothedF1RoundedValid inv128Val 5 c := fun c hc => (swCellBoth_05_ok c hc).2

private theorem swCellBoth_06_ok : ∀ c ∈ chunk06.certs, CellCheckValid inv128Val 6 c ∧ CellSmoothedF1RoundedValid inv128Val 6 c := by
  have h0 : ∀ c ∈ chunk06.certs.drop 0, CellCheckValid inv128Val 6 c ∧ CellSmoothedF1RoundedValid inv128Val 6 c :=
    (list_drop_mem_split 0 68 cellBoth_06_p01_ok (list_drop_mem_split 68 69 cellBoth_06_p02_ok (fun _ hc => by rw [show chunk06.certs.drop 137 = [] from rfl] at hc; cases hc)))
  simpa only [List.drop_zero] using h0
theorem swCellCheck_06_ok : ∀ c ∈ chunk06.certs, CellCheckValid inv128Val 6 c := fun c hc => (swCellBoth_06_ok c hc).1
theorem swF1Rounded_06_ok : ∀ c ∈ chunk06.certs, CellSmoothedF1RoundedValid inv128Val 6 c := fun c hc => (swCellBoth_06_ok c hc).2

private theorem swCellBoth_07_ok : ∀ c ∈ chunk07.certs, CellCheckValid inv128Val 7 c ∧ CellSmoothedF1RoundedValid inv128Val 7 c := by
  have h0 : ∀ c ∈ chunk07.certs.drop 0, CellCheckValid inv128Val 7 c ∧ CellSmoothedF1RoundedValid inv128Val 7 c :=
    (list_drop_mem_split 0 66 cellBoth_07_p01_ok (list_drop_mem_split 66 66 cellBoth_07_p02_ok (fun _ hc => by rw [show chunk07.certs.drop 132 = [] from rfl] at hc; cases hc)))
  simpa only [List.drop_zero] using h0
theorem swCellCheck_07_ok : ∀ c ∈ chunk07.certs, CellCheckValid inv128Val 7 c := fun c hc => (swCellBoth_07_ok c hc).1
theorem swF1Rounded_07_ok : ∀ c ∈ chunk07.certs, CellSmoothedF1RoundedValid inv128Val 7 c := fun c hc => (swCellBoth_07_ok c hc).2

private theorem swCellBoth_08_ok : ∀ c ∈ chunk08.certs, CellCheckValid inv128Val 8 c ∧ CellSmoothedF1RoundedValid inv128Val 8 c := by
  have h0 : ∀ c ∈ chunk08.certs.drop 0, CellCheckValid inv128Val 8 c ∧ CellSmoothedF1RoundedValid inv128Val 8 c :=
    (list_drop_mem_split 0 64 cellBoth_08_p01_ok (list_drop_mem_split 64 64 cellBoth_08_p02_ok (fun _ hc => by rw [show chunk08.certs.drop 128 = [] from rfl] at hc; cases hc)))
  simpa only [List.drop_zero] using h0
theorem swCellCheck_08_ok : ∀ c ∈ chunk08.certs, CellCheckValid inv128Val 8 c := fun c hc => (swCellBoth_08_ok c hc).1
theorem swF1Rounded_08_ok : ∀ c ∈ chunk08.certs, CellSmoothedF1RoundedValid inv128Val 8 c := fun c hc => (swCellBoth_08_ok c hc).2

private theorem swCellBoth_09_ok : ∀ c ∈ chunk09.certs, CellCheckValid inv128Val 9 c ∧ CellSmoothedF1RoundedValid inv128Val 9 c := by
  have h0 : ∀ c ∈ chunk09.certs.drop 0, CellCheckValid inv128Val 9 c ∧ CellSmoothedF1RoundedValid inv128Val 9 c :=
    (list_drop_mem_split 0 62 cellBoth_09_p01_ok (list_drop_mem_split 62 62 cellBoth_09_p02_ok (fun _ hc => by rw [show chunk09.certs.drop 124 = [] from rfl] at hc; cases hc)))
  simpa only [List.drop_zero] using h0
theorem swCellCheck_09_ok : ∀ c ∈ chunk09.certs, CellCheckValid inv128Val 9 c := fun c hc => (swCellBoth_09_ok c hc).1
theorem swF1Rounded_09_ok : ∀ c ∈ chunk09.certs, CellSmoothedF1RoundedValid inv128Val 9 c := fun c hc => (swCellBoth_09_ok c hc).2

private theorem swCellBoth_10_ok : ∀ c ∈ chunk10.certs, CellCheckValid inv128Val 10 c ∧ CellSmoothedF1RoundedValid inv128Val 10 c := by
  have h0 : ∀ c ∈ chunk10.certs.drop 0, CellCheckValid inv128Val 10 c ∧ CellSmoothedF1RoundedValid inv128Val 10 c :=
    (list_drop_mem_split 0 58 cellBoth_10_p01_ok (list_drop_mem_split 58 59 cellBoth_10_p02_ok (fun _ hc => by rw [show chunk10.certs.drop 117 = [] from rfl] at hc; cases hc)))
  simpa only [List.drop_zero] using h0
theorem swCellCheck_10_ok : ∀ c ∈ chunk10.certs, CellCheckValid inv128Val 10 c := fun c hc => (swCellBoth_10_ok c hc).1
theorem swF1Rounded_10_ok : ∀ c ∈ chunk10.certs, CellSmoothedF1RoundedValid inv128Val 10 c := fun c hc => (swCellBoth_10_ok c hc).2

private theorem swCellBoth_11_ok : ∀ c ∈ chunk11.certs, CellCheckValid inv128Val 11 c ∧ CellSmoothedF1RoundedValid inv128Val 11 c := by
  have h0 : ∀ c ∈ chunk11.certs.drop 0, CellCheckValid inv128Val 11 c ∧ CellSmoothedF1RoundedValid inv128Val 11 c :=
    (list_drop_mem_split 0 54 cellBoth_11_p01_ok (list_drop_mem_split 54 54 cellBoth_11_p02_ok (fun _ hc => by rw [show chunk11.certs.drop 108 = [] from rfl] at hc; cases hc)))
  simpa only [List.drop_zero] using h0
theorem swCellCheck_11_ok : ∀ c ∈ chunk11.certs, CellCheckValid inv128Val 11 c := fun c hc => (swCellBoth_11_ok c hc).1
theorem swF1Rounded_11_ok : ∀ c ∈ chunk11.certs, CellSmoothedF1RoundedValid inv128Val 11 c := fun c hc => (swCellBoth_11_ok c hc).2

private theorem swCellBoth_12_ok : ∀ c ∈ chunk12.certs, CellCheckValid inv128Val 12 c ∧ CellSmoothedF1RoundedValid inv128Val 12 c := by
  have h0 : ∀ c ∈ chunk12.certs.drop 0, CellCheckValid inv128Val 12 c ∧ CellSmoothedF1RoundedValid inv128Val 12 c :=
    (list_drop_mem_split 0 47 cellBoth_12_p01_ok (list_drop_mem_split 47 48 cellBoth_12_p02_ok (fun _ hc => by rw [show chunk12.certs.drop 95 = [] from rfl] at hc; cases hc)))
  simpa only [List.drop_zero] using h0
theorem swCellCheck_12_ok : ∀ c ∈ chunk12.certs, CellCheckValid inv128Val 12 c := fun c hc => (swCellBoth_12_ok c hc).1
theorem swF1Rounded_12_ok : ∀ c ∈ chunk12.certs, CellSmoothedF1RoundedValid inv128Val 12 c := fun c hc => (swCellBoth_12_ok c hc).2

private theorem swCellBoth_13_ok : ∀ c ∈ chunk13.certs, CellCheckValid inv128Val 13 c ∧ CellSmoothedF1RoundedValid inv128Val 13 c := by
  have h0 : ∀ c ∈ chunk13.certs.drop 0, CellCheckValid inv128Val 13 c ∧ CellSmoothedF1RoundedValid inv128Val 13 c :=
    (list_drop_mem_split 0 29 cellBoth_13_p01_ok (list_drop_mem_split 29 29 cellBoth_13_p02_ok (list_drop_mem_split 58 29 cellBoth_13_p03_ok (fun _ hc => by rw [show chunk13.certs.drop 87 = [] from rfl] at hc; cases hc))))
  simpa only [List.drop_zero] using h0
theorem swCellCheck_13_ok : ∀ c ∈ chunk13.certs, CellCheckValid inv128Val 13 c := fun c hc => (swCellBoth_13_ok c hc).1
theorem swF1Rounded_13_ok : ∀ c ∈ chunk13.certs, CellSmoothedF1RoundedValid inv128Val 13 c := fun c hc => (swCellBoth_13_ok c hc).2

private theorem swCellBoth_14_ok : ∀ c ∈ chunk14.certs, CellCheckValid inv128Val 14 c ∧ CellSmoothedF1RoundedValid inv128Val 14 c := by
  have h0 : ∀ c ∈ chunk14.certs.drop 0, CellCheckValid inv128Val 14 c ∧ CellSmoothedF1RoundedValid inv128Val 14 c :=
    (list_drop_mem_split 0 24 cellBoth_14_p01_ok (list_drop_mem_split 24 25 cellBoth_14_p02_ok (list_drop_mem_split 49 25 cellBoth_14_p03_ok (fun _ hc => by rw [show chunk14.certs.drop 74 = [] from rfl] at hc; cases hc))))
  simpa only [List.drop_zero] using h0
theorem swCellCheck_14_ok : ∀ c ∈ chunk14.certs, CellCheckValid inv128Val 14 c := fun c hc => (swCellBoth_14_ok c hc).1
theorem swF1Rounded_14_ok : ∀ c ∈ chunk14.certs, CellSmoothedF1RoundedValid inv128Val 14 c := fun c hc => (swCellBoth_14_ok c hc).2

private theorem swCellBoth_15_ok : ∀ c ∈ chunk15.certs, CellCheckValid inv128Val 15 c ∧ CellSmoothedF1RoundedValid inv128Val 15 c := by
  have h0 : ∀ c ∈ chunk15.certs.drop 0, CellCheckValid inv128Val 15 c ∧ CellSmoothedF1RoundedValid inv128Val 15 c :=
    (list_drop_mem_split 0 24 cellBoth_15_p01_ok (list_drop_mem_split 24 25 cellBoth_15_p02_ok (list_drop_mem_split 49 25 cellBoth_15_p03_ok (fun _ hc => by rw [show chunk15.certs.drop 74 = [] from rfl] at hc; cases hc))))
  simpa only [List.drop_zero] using h0
theorem swCellCheck_15_ok : ∀ c ∈ chunk15.certs, CellCheckValid inv128Val 15 c := fun c hc => (swCellBoth_15_ok c hc).1
theorem swF1Rounded_15_ok : ∀ c ∈ chunk15.certs, CellSmoothedF1RoundedValid inv128Val 15 c := fun c hc => (swCellBoth_15_ok c hc).2

private theorem swCellBoth_16_ok : ∀ c ∈ chunk16.certs, CellCheckValid inv128Val 16 c ∧ CellSmoothedF1RoundedValid inv128Val 16 c := by
  have h0 : ∀ c ∈ chunk16.certs.drop 0, CellCheckValid inv128Val 16 c ∧ CellSmoothedF1RoundedValid inv128Val 16 c :=
    (list_drop_mem_split 0 30 cellBoth_16_p01_ok (list_drop_mem_split 30 60 cellBoth_16_p02_ok (fun _ hc => by rw [show chunk16.certs.drop 90 = [] from rfl] at hc; cases hc)))
  simpa only [List.drop_zero] using h0
theorem swCellCheck_16_ok : ∀ c ∈ chunk16.certs, CellCheckValid inv128Val 16 c := fun c hc => (swCellBoth_16_ok c hc).1
theorem swF1Rounded_16_ok : ∀ c ∈ chunk16.certs, CellSmoothedF1RoundedValid inv128Val 16 c := fun c hc => (swCellBoth_16_ok c hc).2

private theorem swCellBoth_17_ok : ∀ c ∈ chunk17.certs, CellCheckValid inv128Val 17 c ∧ CellSmoothedF1RoundedValid inv128Val 17 c := by
  have h0 : ∀ c ∈ chunk17.certs.drop 0, CellCheckValid inv128Val 17 c ∧ CellSmoothedF1RoundedValid inv128Val 17 c :=
    (list_drop_mem_split 0 35 cellBoth_17_p01_ok (fun _ hc => by rw [show chunk17.certs.drop 35 = [] from rfl] at hc; cases hc))
  simpa only [List.drop_zero] using h0
theorem swCellCheck_17_ok : ∀ c ∈ chunk17.certs, CellCheckValid inv128Val 17 c := fun c hc => (swCellBoth_17_ok c hc).1
theorem swF1Rounded_17_ok : ∀ c ∈ chunk17.certs, CellSmoothedF1RoundedValid inv128Val 17 c := fun c hc => (swCellBoth_17_ok c hc).2

private theorem swCellBoth_18_ok : ∀ c ∈ chunk18.certs, CellCheckValid inv128Val 18 c ∧ CellSmoothedF1RoundedValid inv128Val 18 c := by
  have h0 : ∀ c ∈ chunk18.certs.drop 0, CellCheckValid inv128Val 18 c ∧ CellSmoothedF1RoundedValid inv128Val 18 c :=
    (list_drop_mem_split 0 6 cellBoth_18_p01_ok (list_drop_mem_split 6 6 cellBoth_18_p02_ok (list_drop_mem_split 12 2 cellBoth_18_p03_ok (list_drop_mem_split 14 3 cellBoth_18_p04_ok (list_drop_mem_split 17 4 cellBoth_18_p05_ok (list_drop_mem_split 21 3 cellBoth_18_p06_ok (list_drop_mem_split 24 1 cellBoth_18_p07_ok (list_drop_mem_split 25 1 cellBoth_18_p08_ok (list_drop_mem_split 26 1 cellBoth_18_p09_ok (list_drop_mem_split 27 1 cellBoth_18_p10_ok (list_drop_mem_split 28 1 cellBoth_18_p11_ok (list_drop_mem_split 29 1 cellBoth_18_p12_ok (list_drop_mem_split 30 1 cellBoth_18_p13_ok (list_drop_mem_split 31 2 cellBoth_18_p14_ok (list_drop_mem_split 33 3 cellBoth_18_p15_ok (fun _ hc => by rw [show chunk18.certs.drop 36 = [] from rfl] at hc; cases hc))))))))))))))))
  simpa only [List.drop_zero] using h0
theorem swCellCheck_18_ok : ∀ c ∈ chunk18.certs, CellCheckValid inv128Val 18 c := fun c hc => (swCellBoth_18_ok c hc).1
theorem swF1Rounded_18_ok : ∀ c ∈ chunk18.certs, CellSmoothedF1RoundedValid inv128Val 18 c := fun c hc => (swCellBoth_18_ok c hc).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
