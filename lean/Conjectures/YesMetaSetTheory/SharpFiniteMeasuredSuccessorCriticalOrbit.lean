import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorReadback.FiniteRelativeMeasuredWindowReadback
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCriticalOrbit.FiniteRelativeMeasuredOrbit
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCriticalOrbit.FiniteRelativeMeasuredOrbitTruth
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCriticalOrbit.FiniteRelativeMeasuredSuccessorOrbit

theorem Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCriticalOrbit :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω κ U zero a D : M.Domain} {measure : YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d κ U}
    (edge : YesMetaZFC.SetTheory.InnerModel.Sharp_measured_successor_readback_m Z ω κ U zero a D measure)
    (above : M.mem ω κ) {n : Nat}
    (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula n) (closed : p.FreeClosed),
    let L := YesMetaZFC.SetTheory.InnerModel.ja_model_l Z a
    let name : L.Domain := ⟨a, YesMetaZFC.SetTheory.InnerModel.sharp_relative_em_real_in_l Z
      edge.agreement.short_source.omega edge.agreement.short_source.real⟩
    let leftOrbit : Nat → L.Domain := fun i =>
      Nat.rec (motive := fun _ => L.Domain)
        ⟨κ, YesMetaZFC.SetTheory.InnerModel.ja_member_ordinal_l Z a edge.agreement.short_source.limit.1⟩
        (fun _ x => edge.short_window.shift x) i
    let rightOrbit : Nat → L.Domain := fun i =>
      Nat.rec (motive := fun _ => L.Domain)
        ⟨κ, YesMetaZFC.SetTheory.InnerModel.ja_member_ordinal_l Z a edge.agreement.long_source.limit.1⟩
        (fun _ x => edge.long_window.shift x) i
    let leftTail : Nat → M.Domain := fun k =>
      Nat.rec (motive := fun _ => M.Domain) edge.agreement.short_source.H
        (fun _ x => edge.short_window.image x) k
    let rightTail : Nat → M.Domain := fun k =>
      Nat.rec (motive := fun _ => M.Domain) edge.agreement.long_source.H
        (fun _ x => edge.long_window.image x) k
    (∀ k : Nat, leftOrbit k = rightOrbit k) ∧
    ∃ len q l F r num bit : M.Domain,
      YesMetaZFC.SetTheory.Internal.Num_d n len ∧
      YesMetaZFC.SetTheory.Internal.Sformula_d I ω q l F r ∧
      YesMetaZFC.SetTheory.Internal.Sc_num_d I ω q num ∧
      YesMetaZFC.SetTheory.Oc_pair_d I num len bit ∧ M.mem bit ω ∧
      ∀ (k : Nat) (s : Fin n → Fin k), (∀ i j, i < j → s i < s j) →
        (∀ i, M.mem (leftOrbit (s i).val).val (leftTail k) ∧
          M.mem (rightOrbit (s i).val).val (rightTail k)) ∧
        (M.mem bit D ↔ YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l
          (fun x : L.Domain => M.mem x.val a) ⟨fun i => leftOrbit (s i).val, fun _ => name⟩ p) ∧
        (M.mem bit D ↔ YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l
          (fun x : L.Domain => M.mem x.val a) ⟨fun i => rightOrbit (s i).val, fun _ => name⟩ p) := by
  intro M C Z I ω κ U zero a D measure edge above n p closed
  intro L name leftOrbit rightOrbit leftTail rightTail
  exact YesMetaZFC.SetTheory.InnerModel.Sharp_measured_successor_readback_m.read_mixed_critical_orbit_l
    C edge above p closed
