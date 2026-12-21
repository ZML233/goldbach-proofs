import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedMassDecomp.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwDecompCover
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedDecompExtra01.PureChecker
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.DecompExtraA
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.DecompExtraB
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedDecompExtra03.CheckedCells
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedDecompExtra04.CheckedCells
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedDecompExtra05.CheckedCells
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedDecompExtra06.CheckedCells
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedDecompExtra07.CheckedCells

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem nat_blt_zero_eq (n : ℕ) : Nat.blt 0 n = decide (0 < n) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.blt_eq, decide_eq_true_eq]

private theorem checkEnvCutLoPure_eq (k idx : ℕ) (cutQ : RatQ) :
    checkEnvCutLoPure k idx cutQ = checkEnvCutLo k idx cutQ := by
  unfold checkEnvCutLoPure checkEnvCutLo
  cases envLookupBMax k idx with
  | none => rfl
  | some p => simp only [nat_blt_zero_eq]

private theorem checkFamDecompExtraPure_eq (k : ℕ) (yQ cutQ : RatQ) (g : SwitchGroupCert) (f : FamilyWitness) :
    checkFamDecompExtraPure k yQ cutQ g f = checkFamDecompExtra k yQ cutQ g f := by
  unfold checkFamDecompExtraPure checkFamDecompExtra
  cases (qrTreeOfChunk k).get (fwQrIdx f) with
  | none => rfl
  | some p =>
    cases f <;> simp only [checkEnvCutLoPure_eq, swMomTargetNZPure, swMomTargetNZ]

theorem checkCellDecompExtraPure_eq (k : ℕ) (c : FiniteCellCert) :
    checkCellDecompExtraPure k c = checkCellDecompExtra k c := by
  unfold checkCellDecompExtraPure checkCellDecompExtra checkGroupDecompExtraPure checkGroupDecompExtra
  have hfam : ∀ (yQ cutQ : RatQ) (g : SwitchGroupCert),
      checkFamDecompExtraPure k yQ cutQ g = checkFamDecompExtra k yQ cutQ g :=
    fun yQ cutQ g => funext (checkFamDecompExtraPure_eq k yQ cutQ g)
  simp only [headBinsForPure, headBinsFor, hfam]

theorem decompExtra_01_ok : ∀ c ∈ chunk01.certs, checkCellDecompExtra 1 c = true :=
  fun c hc => checkCellDecompExtraPure_eq 1 c ▸ decompExtraPure_01_ok c hc
theorem decompExtra_02_ok : ∀ c ∈ chunk02.certs, checkCellDecompExtra 2 c = true :=
  fun c hc => checkCellDecompExtraPure_eq 2 c ▸ decompExtraPure_02_ok c hc
theorem decompExtra_03_ok : ∀ c ∈ chunk03.certs, checkCellDecompExtra 3 c = true :=
  fun c hc => checkCellDecompExtraPure_eq 3 c ▸ decompExtraPure_03_ok c hc
theorem decompExtra_04_ok : ∀ c ∈ chunk04.certs, checkCellDecompExtra 4 c = true :=
  fun c hc => checkCellDecompExtraPure_eq 4 c ▸ decompExtraPure_04_ok c hc
theorem decompExtra_05_ok : ∀ c ∈ chunk05.certs, checkCellDecompExtra 5 c = true :=
  fun c hc => checkCellDecompExtraPure_eq 5 c ▸ decompExtraPure_05_ok c hc
theorem decompExtra_06_ok : ∀ c ∈ chunk06.certs, checkCellDecompExtra 6 c = true :=
  fun c hc => checkCellDecompExtraPure_eq 6 c ▸ decompExtraPure_06_ok c hc
theorem decompExtra_07_ok : ∀ c ∈ chunk07.certs, checkCellDecompExtra 7 c = true :=
  fun c hc => checkCellDecompExtraPure_eq 7 c ▸ decompExtraPure_07_ok c hc
theorem decompExtra_08_ok : ∀ c ∈ chunk08.certs, checkCellDecompExtra 8 c = true :=
  fun c hc => checkCellDecompExtraPure_eq 8 c ▸ decompExtraPure_08_ok c hc
theorem decompExtra_09_ok : ∀ c ∈ chunk09.certs, checkCellDecompExtra 9 c = true :=
  fun c hc => checkCellDecompExtraPure_eq 9 c ▸ decompExtraPure_09_ok c hc
theorem decompExtra_10_ok : ∀ c ∈ chunk10.certs, checkCellDecompExtra 10 c = true :=
  fun c hc => checkCellDecompExtraPure_eq 10 c ▸ decompExtraPure_10_ok c hc
theorem decompExtra_11_ok : ∀ c ∈ chunk11.certs, checkCellDecompExtra 11 c = true :=
  fun c hc => checkCellDecompExtraPure_eq 11 c ▸ decompExtraPure_11_ok c hc
theorem decompExtra_12_ok : ∀ c ∈ chunk12.certs, checkCellDecompExtra 12 c = true :=
  fun c hc => checkCellDecompExtraPure_eq 12 c ▸ decompExtraPure_12_ok c hc
theorem decompExtra_13_ok : ∀ c ∈ chunk13.certs, checkCellDecompExtra 13 c = true :=
  fun c hc => checkCellDecompExtraPure_eq 13 c ▸ decompExtraPure_13_ok c hc
theorem decompExtra_14_ok : ∀ c ∈ chunk14.certs, checkCellDecompExtra 14 c = true :=
  fun c hc => checkCellDecompExtraPure_eq 14 c ▸ decompExtraPure_14_ok c hc
theorem decompExtra_15_ok : ∀ c ∈ chunk15.certs, checkCellDecompExtra 15 c = true :=
  fun c hc => checkCellDecompExtraPure_eq 15 c ▸ decompExtraPure_15_ok c hc
theorem decompExtra_16_ok : ∀ c ∈ chunk16.certs, checkCellDecompExtra 16 c = true :=
  fun c hc => checkCellDecompExtraPure_eq 16 c ▸ decompExtraPure_16_ok c hc
theorem decompExtra_17_ok : ∀ c ∈ chunk17.certs, checkCellDecompExtra 17 c = true :=
  fun c hc => checkCellDecompExtraPure_eq 17 c ▸ decompExtraPure_17_ok c hc
theorem decompExtra_18_ok : ∀ c ∈ chunk18.certs, checkCellDecompExtra 18 c = true :=
  fun c hc => checkCellDecompExtraPure_eq 18 c ▸ decompExtraPure_18_ok c hc

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
