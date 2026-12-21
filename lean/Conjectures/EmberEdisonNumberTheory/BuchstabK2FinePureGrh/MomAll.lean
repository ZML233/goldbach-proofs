import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.MomTraj16
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.MomTraj8T
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.MomTraj8F
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.MomTraj8M
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.MomTraj8M4
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.MomTraj8Z
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.MomTraj4Z
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.MomTraj2Z0
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.MomTraj2Z2
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.MomTraj2Z4
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.Mom1S0S4
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.Mom1S2S4
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.Mom1S4S4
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

def reqsOfTag : MomTag → MapTree (SciHi × SciHi)
  | .t_16_47T_0 => reqs_t_16_47T_0
  | .t_16_47T_1 => reqs_t_16_47T_1
  | .t_16_47T_2 => reqs_t_16_47T_2
  | .t_16_47T_3 => reqs_t_16_47T_3
  | .t_16_47T_4 => reqs_t_16_47T_4
  | .t_8_47T_0 => reqs_t_8_47T_0
  | .t_8_47T_1 => reqs_t_8_47T_1
  | .t_8_47T_2 => reqs_t_8_47T_2
  | .t_8_47T_3 => reqs_t_8_47T_3
  | .t_8_47T_4 => reqs_t_8_47T_4
  | .t_8_47F_0 => reqs_t_8_47F_0
  | .t_8_47F_1 => reqs_t_8_47F_1
  | .t_8_47F_2 => reqs_t_8_47F_2
  | .t_8_47F_3 => reqs_t_8_47F_3
  | .t_8_47F_4 => reqs_t_8_47F_4
  | .t_8_19F_0 => reqs_t_8_19F_0
  | .t_8_19F_2 => reqs_t_8_19F_2
  | .t_8_19F_4 => reqs_t_8_19F_4
  | .t_8_0F_0 => reqs_t_8_0F_0
  | .t_8_0F_2 => reqs_t_8_0F_2
  | .t_8_0F_4 => reqs_t_8_0F_4
  | .t_4_0F_0 => reqs_t_4_0F_0
  | .t_4_0F_2 => reqs_t_4_0F_2
  | .t_4_0F_4 => reqs_t_4_0F_4
  | .t_2_0F_0 => reqs_t_2_0F_0
  | .t_2_0F_2 => reqs_t_2_0F_2
  | .t_2_0F_4 => reqs_t_2_0F_4
  | .t_1_0F_0 => reqs_t_1_0F_0
  | .t_1_0F_2 => reqs_t_1_0F_2
  | .t_1_0F_4 => reqs_t_1_0F_4

theorem momTagAll_ok (t : MomTag) :
    ∃ fin : Nat × Nat × Nat × Nat,
      runMomTag t = some fin ∧
      ∀ k ≤ (momSpecOfTag t).1, ∀ tgt, (reqsOfTag t).get k = some tgt →
        let (si, fp, prim, sn) := momParamsOfTag t
        (momEvalPowAt si fp prim sn k fin.1 fin.2.2.1).1.leSciHi tgt.1 = true ∧
        (momEvalPowAt si fp prim sn k fin.1 fin.2.2.1).2.leSciHi tgt.2 = true := by
  cases t
  · exact ok_t_16_47T_0
  · exact ok_t_16_47T_1
  · exact ok_t_16_47T_2
  · exact ok_t_16_47T_3
  · exact ok_t_16_47T_4
  · exact ok_t_8_47T_0
  · exact ok_t_8_47T_1
  · exact ok_t_8_47T_2
  · exact ok_t_8_47T_3
  · exact ok_t_8_47T_4
  · exact ok_t_8_47F_0
  · exact ok_t_8_47F_1
  · exact ok_t_8_47F_2
  · exact ok_t_8_47F_3
  · exact ok_t_8_47F_4
  · exact ok_t_8_19F_0
  · exact ok_t_8_19F_2
  · exact ok_t_8_19F_4
  · exact ok_t_8_0F_0
  · exact ok_t_8_0F_2
  · exact ok_t_8_0F_4
  · exact ok_t_4_0F_0
  · exact ok_t_4_0F_2
  · exact ok_t_4_0F_4
  · exact ok_t_2_0F_0
  · exact ok_t_2_0F_2
  · exact ok_t_2_0F_4
  · exact ok_t_1_0F_0
  · exact ok_t_1_0F_2
  · exact ok_t_1_0F_4

def momTargetInReqs (si fp : Nat) (prim : Bool) (cap sn : Nat) (tgt : SciHi × SciHi) : Bool :=
  if !momTargetNonzero tgt then true
  else match momTagOf si fp prim sn with
  | none => false
  | some t =>
    Nat.ble 1 cap && Nat.ble cap (momSpecOfTag t).1 && ((reqsOfTag t).get cap == some tgt)

def momGroupInReqs (si fp : Nat) (prim : Bool) (g : SwitchGroupCert) : Bool :=
  momTargetInReqs si fp prim g.cap 0 g.m0 &&
  momTargetInReqs si fp prim g.cap 1 g.mQuarter &&
  momTargetInReqs si fp prim g.cap 2 g.mHalf &&
  momTargetInReqs si fp prim g.cap 3 g.mThreeQuarter &&
  momTargetInReqs si fp prim g.cap 4 g.m1

def momChunkInReqs (ch : FiniteChunk) : Bool :=
  ch.certs.all fun c => c.switchGroups.all (momGroupInReqs c.stepInv c.swFoldPrime c.swPrimMoments)

private theorem momTargetInReqs_sound {si fp cap sn : Nat} {prim : Bool} {tgt : SciHi × SciHi}
    (hok : momTargetInReqs si fp prim cap sn tgt = true) (hnz : momTargetNonzero tgt = true) :
    ∃ t : MomTag, ∃ fin : Nat × Nat × Nat × Nat,
      momTagOf si fp prim sn = some t ∧
      runMomTag t = some fin ∧
      1 ≤ cap ∧ cap ≤ (momSpecOfTag t).1 ∧
      (momEvalPowAt si fp prim sn cap fin.1 fin.2.2.1).1.leSciHi tgt.1 = true ∧
      (momEvalPowAt si fp prim sn cap fin.1 fin.2.2.1).2.leSciHi tgt.2 = true := by
  unfold momTargetInReqs at hok
  simp only [hnz, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  cases ht : momTagOf si fp prim sn with
  | none => rw [ht] at hok; cases hok
  | some t =>
    rw [ht] at hok
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hok
    obtain ⟨fin, hrun, hall⟩ := momTagAll_ok t
    have hsub := hall cap hok.1.2 tgt hok.2
    rw [momTagOf_params ht] at hsub
    exact ⟨t, fin, rfl, hrun, hok.1.1, hok.1.2, hsub.1, hsub.2⟩

private theorem momChunkInReqs_sound {ch : FiniteChunk} (h : momChunkInReqs ch = true) :
    ∀ c ∈ ch.certs, ∀ g ∈ c.switchGroups, ∀ sn ≤ 4,
      momTargetNonzero (swGroupMomentTarget g sn) = true →
      ∃ t : MomTag, ∃ fin : Nat × Nat × Nat × Nat,
        momTagOf c.stepInv c.swFoldPrime c.swPrimMoments sn = some t ∧
        runMomTag t = some fin ∧
        1 ≤ g.cap ∧ g.cap ≤ (momSpecOfTag t).1 ∧
        (momEvalPowAt c.stepInv c.swFoldPrime c.swPrimMoments sn g.cap fin.1 fin.2.2.1).1.leSciHi
          (swGroupMomentTarget g sn).1 = true ∧
        (momEvalPowAt c.stepInv c.swFoldPrime c.swPrimMoments sn g.cap fin.1 fin.2.2.1).2.leSciHi
          (swGroupMomentTarget g sn).2 = true := by
  intro c hc g hg sn hsn hnz
  unfold momChunkInReqs at h
  have hc' := List.all_eq_true.mp h c hc
  have hg' := List.all_eq_true.mp hc' g hg
  unfold momGroupInReqs at hg'
  simp only [Bool.and_eq_true] at hg'
  match sn with
  | 0 => exact momTargetInReqs_sound hg'.1.1.1.1 hnz
  | 1 => exact momTargetInReqs_sound hg'.1.1.1.2 hnz
  | 2 => exact momTargetInReqs_sound hg'.1.1.2 hnz
  | 3 => exact momTargetInReqs_sound hg'.1.2 hnz
  | 4 => exact momTargetInReqs_sound hg'.2 hnz
  | _ + 5 => lia

private theorem momChunk01_ok : momChunkInReqs chunk01 = true := by decide +kernel
private theorem momChunk02_ok : momChunkInReqs chunk02 = true := by decide +kernel
private theorem momChunk03_ok : momChunkInReqs chunk03 = true := by decide +kernel
private theorem momChunk04_ok : momChunkInReqs chunk04 = true := by decide +kernel
private theorem momChunk05_ok : momChunkInReqs chunk05 = true := by decide +kernel
private theorem momChunk06_ok : momChunkInReqs chunk06 = true := by decide +kernel
private theorem momChunk07_ok : momChunkInReqs chunk07 = true := by decide +kernel
private theorem momChunk08_ok : momChunkInReqs chunk08 = true := by decide +kernel
private theorem momChunk09_ok : momChunkInReqs chunk09 = true := by decide +kernel
private theorem momChunk10_ok : momChunkInReqs chunk10 = true := by decide +kernel
private theorem momChunk11_ok : momChunkInReqs chunk11 = true := by decide +kernel
private theorem momChunk12_ok : momChunkInReqs chunk12 = true := by decide +kernel
private theorem momChunk13_ok : momChunkInReqs chunk13 = true := by decide +kernel
private theorem momChunk14_ok : momChunkInReqs chunk14 = true := by decide +kernel
private theorem momChunk15_ok : momChunkInReqs chunk15 = true := by decide +kernel
private theorem momChunk16_ok : momChunkInReqs chunk16 = true := by decide +kernel
private theorem momChunk17_ok : momChunkInReqs chunk17 = true := by decide +kernel
private theorem momChunk18_ok : momChunkInReqs chunk18 = true := by decide +kernel

def swMomChunks : List FiniteChunk :=
  [chunk01, chunk02, chunk03, chunk04, chunk05, chunk06, chunk07, chunk08, chunk09,
   chunk10, chunk11, chunk12, chunk13, chunk14, chunk15, chunk16, chunk17, chunk18]

theorem momAll18_ok :
    ∀ ch ∈ swMomChunks, ∀ c ∈ ch.certs, ∀ g ∈ c.switchGroups, ∀ sn ≤ 4,
      momTargetNonzero (swGroupMomentTarget g sn) = true →
      ∃ t : MomTag, ∃ fin : Nat × Nat × Nat × Nat,
        momTagOf c.stepInv c.swFoldPrime c.swPrimMoments sn = some t ∧
        runMomTag t = some fin ∧
        1 ≤ g.cap ∧ g.cap ≤ (momSpecOfTag t).1 ∧
        (momEvalPowAt c.stepInv c.swFoldPrime c.swPrimMoments sn g.cap fin.1 fin.2.2.1).1.leSciHi
          (swGroupMomentTarget g sn).1 = true ∧
        (momEvalPowAt c.stepInv c.swFoldPrime c.swPrimMoments sn g.cap fin.1 fin.2.2.1).2.leSciHi
          (swGroupMomentTarget g sn).2 = true := by
  intro ch hch
  simp only [swMomChunks, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact momChunkInReqs_sound momChunk01_ok
  · exact momChunkInReqs_sound momChunk02_ok
  · exact momChunkInReqs_sound momChunk03_ok
  · exact momChunkInReqs_sound momChunk04_ok
  · exact momChunkInReqs_sound momChunk05_ok
  · exact momChunkInReqs_sound momChunk06_ok
  · exact momChunkInReqs_sound momChunk07_ok
  · exact momChunkInReqs_sound momChunk08_ok
  · exact momChunkInReqs_sound momChunk09_ok
  · exact momChunkInReqs_sound momChunk10_ok
  · exact momChunkInReqs_sound momChunk11_ok
  · exact momChunkInReqs_sound momChunk12_ok
  · exact momChunkInReqs_sound momChunk13_ok
  · exact momChunkInReqs_sound momChunk14_ok
  · exact momChunkInReqs_sound momChunk15_ok
  · exact momChunkInReqs_sound momChunk16_ok
  · exact momChunkInReqs_sound momChunk17_ok
  · exact momChunkInReqs_sound momChunk18_ok

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
