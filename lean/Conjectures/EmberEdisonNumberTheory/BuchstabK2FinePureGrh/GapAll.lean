import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.GapTrajSmall
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.GapTraj2
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.GapTraj1S6
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk07
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk08
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk09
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

def maxCapOf : Nat → Nat
  | 16 => 290 | 8 => 797 | 4 => 634 | 2 => 861 | 1 => 1812 | _ => 0

def gapDiag1 : List Int :=
  gapD1S1 ++ gapD1S2 ++ gapD1S3 ++ gapD1S4 ++ gapD1S5 ++ gapD1S6

def gapVecOf : Nat → List Int
  | 1 => [0, 0, 0, 0] ++ gapDiag1
  | 2 => [0, 0, 0, 0] ++ gapDiag2
  | 4 => [0, 0, 0, 0] ++ gapDiag4
  | 8 => [0, 0, 0, 0] ++ gapDiag8
  | 16 => [0, 0, 0, 0] ++ gapDiag16
  | _ => []

def gapValOf (si cap : Nat) : Int := (gapVecOf si).getD cap 0

theorem gapTraj1 :
    ∃ f0 f1 : Nat, bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 603 1 0 0 [] =
      some ((f0, f1), gapDiag1) := by
  have h1 := gapStep1S1
  have h2 := bgGapDiagLoop_add _ _ _ 5 10 1 _ _ _ _ _ _ _ _ h1 gapStep1S2
  have h3 := bgGapDiagLoop_add _ _ _ 15 30 1 _ _ _ _ _ _ _ _ h2 gapStep1S3
  have h4 := bgGapDiagLoop_add _ _ _ 45 90 1 _ _ _ _ _ _ _ _ h3 gapStep1S4
  have h5 := bgGapDiagLoop_add _ _ _ 135 215 1 _ _ _ _ _ _ _ _ h4 gapStep1S5
  obtain ⟨f0, f1, h6⟩ := gapStep1S6
  exact ⟨f0, f1, bgGapDiagLoop_add _ _ _ 350 253 1 _ _ _ _ _ _ _ _ h5 h6⟩

theorem runSwGapDp28_eq_gapValOf {si cap : Nat}
    (hsi : si = 16 ∨ si = 8 ∨ si = 4 ∨ si = 2 ∨ si = 1)
    (h1 : 1 ≤ cap) (h2 : cap ≤ maxCapOf si) :
    runSwGapDp28 (swBinOf si) ((cap - 1) / 3) cap = some (gapValOf si cap) := by
  rcases hsi with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨f0, f1, ht⟩ := gapTraj16; exact bgGapDiag_to_runSwGapDp28 rfl ht cap h1 h2
  · obtain ⟨f0, f1, ht⟩ := gapTraj8; exact bgGapDiag_to_runSwGapDp28 rfl ht cap h1 h2
  · obtain ⟨f0, f1, ht⟩ := gapTraj4; exact bgGapDiag_to_runSwGapDp28 rfl ht cap h1 h2
  · obtain ⟨f0, f1, ht⟩ := gapTraj2; exact bgGapDiag_to_runSwGapDp28 rfl ht cap h1 h2
  · obtain ⟨f0, f1, ht⟩ := gapTraj1; exact bgGapDiag_to_runSwGapDp28 rfl ht cap h1 h2

def gapSiOk (si : Nat) : Bool := si == 16 || si == 8 || si == 4 || si == 2 || si == 1

theorem gapSiOk_sound {si : Nat} (h : gapSiOk si = true) :
    si = 16 ∨ si = 8 ∨ si = 4 ∨ si = 2 ∨ si = 1 := by
  unfold gapSiOk at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((h | h) | h) | h) | h <;> simp [h]

def gapGroupOk (si : Nat) (g : SwitchGroupCert) : Bool :=
  Nat.ble 1 g.cap && Nat.ble g.cap (maxCapOf si) &&
    decide (ceilDiv (gapValOf si g.cap) SW18 ≤ g.sieveGapHi)

def gapChunkOk (ch : FiniteChunk) : Bool :=
  ch.certs.all fun c => gapSiOk c.stepInv && c.switchGroups.all (gapGroupOk c.stepInv)

theorem gapChunkOk_sound {ch : FiniteChunk} (h : gapChunkOk ch = true) :
    ∀ c ∈ ch.certs, ∀ g ∈ c.switchGroups,
      runSwGapDp28 (swBinOf c.stepInv) ((g.cap - 1) / 3) g.cap = some (gapValOf c.stepInv g.cap) ∧
      ceilDiv (gapValOf c.stepInv g.cap) SW18 ≤ g.sieveGapHi := by
  intro c hc g hg
  unfold gapChunkOk at h
  have hc' := List.all_eq_true.mp h c hc
  simp only [Bool.and_eq_true] at hc'
  have hg' := List.all_eq_true.mp hc'.2 g hg
  unfold gapGroupOk at hg'
  simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at hg'
  exact ⟨runSwGapDp28_eq_gapValOf (gapSiOk_sound hc'.1) hg'.1.1 hg'.1.2, hg'.2⟩

private theorem gapChunk01_ok : gapChunkOk chunk01 = true := by decide +kernel
private theorem gapChunk02_ok : gapChunkOk chunk02 = true := by decide +kernel
private theorem gapChunk03_ok : gapChunkOk chunk03 = true := by decide +kernel
private theorem gapChunk04_ok : gapChunkOk chunk04 = true := by decide +kernel
private theorem gapChunk05_ok : gapChunkOk chunk05 = true := by decide +kernel
private theorem gapChunk06_ok : gapChunkOk chunk06 = true := by decide +kernel
private theorem gapChunk07_ok : gapChunkOk chunk07 = true := by decide +kernel
private theorem gapChunk08_ok : gapChunkOk chunk08 = true := by decide +kernel
private theorem gapChunk09_ok : gapChunkOk chunk09 = true := by decide +kernel
private theorem gapChunk10_ok : gapChunkOk chunk10 = true := by decide +kernel
private theorem gapChunk11_ok : gapChunkOk chunk11 = true := by decide +kernel
private theorem gapChunk12_ok : gapChunkOk chunk12 = true := by decide +kernel
private theorem gapChunk13_ok : gapChunkOk chunk13 = true := by decide +kernel
private theorem gapChunk14_ok : gapChunkOk chunk14 = true := by decide +kernel
private theorem gapChunk15_ok : gapChunkOk chunk15 = true := by decide +kernel
private theorem gapChunk16_ok : gapChunkOk chunk16 = true := by decide +kernel
private theorem gapChunk17_ok : gapChunkOk chunk17 = true := by decide +kernel
private theorem gapChunk18_ok : gapChunkOk chunk18 = true := by decide +kernel

def swGapChunks : List FiniteChunk :=
  [chunk01, chunk02, chunk03, chunk04, chunk05, chunk06, chunk07, chunk08, chunk09,
   chunk10, chunk11, chunk12, chunk13, chunk14, chunk15, chunk16, chunk17, chunk18]

theorem gapAll18_ok :
    ∀ ch ∈ swGapChunks, ∀ c ∈ ch.certs, ∀ g ∈ c.switchGroups,
      runSwGapDp28 (swBinOf c.stepInv) ((g.cap - 1) / 3) g.cap = some (gapValOf c.stepInv g.cap) ∧
      ceilDiv (gapValOf c.stepInv g.cap) SW18 ≤ g.sieveGapHi := by
  intro ch hch
  simp only [swGapChunks, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gapChunkOk_sound gapChunk01_ok
  · exact gapChunkOk_sound gapChunk02_ok
  · exact gapChunkOk_sound gapChunk03_ok
  · exact gapChunkOk_sound gapChunk04_ok
  · exact gapChunkOk_sound gapChunk05_ok
  · exact gapChunkOk_sound gapChunk06_ok
  · exact gapChunkOk_sound gapChunk07_ok
  · exact gapChunkOk_sound gapChunk08_ok
  · exact gapChunkOk_sound gapChunk09_ok
  · exact gapChunkOk_sound gapChunk10_ok
  · exact gapChunkOk_sound gapChunk11_ok
  · exact gapChunkOk_sound gapChunk12_ok
  · exact gapChunkOk_sound gapChunk13_ok
  · exact gapChunkOk_sound gapChunk14_ok
  · exact gapChunkOk_sound gapChunk15_ok
  · exact gapChunkOk_sound gapChunk16_ok
  · exact gapChunkOk_sound gapChunk17_ok
  · exact gapChunkOk_sound gapChunk18_ok

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
