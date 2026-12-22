import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorReadback.MeasuredNamedWindow
import Conjectures.YesMetaSetTheory.SharpRealPredicateNormalMeasure.MeasuredRealTrace
import Conjectures.YesMetaSetTheory.SharpRealPredicateNormalMeasure.MeasuredRealCriticalQuery
import Conjectures.YesMetaSetTheory.SharpRealPredicateNormalMeasure.MeasuredRealSharp

theorem Conjectures.YesMetaSetTheory.SharpRealPredicateNormalMeasure :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω κ U a : M.Domain} (omega : M.IsOmega ω) (card : M.IsCardinal I κ)
    (above : M.mem ω κ) (measure : YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d κ U)
    (real : M.MemberSubset a ω),
    let L := YesMetaZFC.SetTheory.InnerModel.ja_model_l Z a
    let pred (x : L.Domain) := M.mem x.val a
    ∃ (source : YesMetaZFC.SetTheory.InnerModel.Sharp_relative_measured_source_m Z ω κ U a)
      (window : YesMetaZFC.SetTheory.InnerModel.Sharp_relative_measured_window_m Z source) (T : L.Domain),
      let critical : L.Domain := ⟨κ, YesMetaZFC.SetTheory.InnerModel.ja_member_ordinal_l Z a source.limit.1⟩
      let orbit : Nat → L.Domain := fun k =>
        Nat.rec (motive := fun _ => L.Domain) critical (fun _ x => window.shift x) k
      let tail : Nat → M.Domain := fun k =>
        Nat.rec (motive := fun _ => M.Domain) source.H (fun _ x => window.image x) k
      M.MemberSubset source.D ω ∧ M.mem source.H U ∧ T.val = a ∧
      (∀ x, M.mem x T.val ↔ M.mem x a ∧ YesMetaZFC.SetTheory.InnerModel.Ja_member_d a x) ∧
      YesMetaZFC.SetTheory.Pe_d (M := L) (N := L) window.shift ∧
      M.mem κ (window.shift critical).val ∧
      (∀ x : L.Domain, M.mem x.val κ → window.shift x = x) ∧ window.shift T = T ∧
      (∀ x : L.Domain, YesMetaZFC.SetTheory.LargeCardinal.Nu_diagonal_value_d
        Z measure.ultra x.val (window.shift x).val) ∧
      (∀ {n : Nat} (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula n), p.FreeClosed →
        ∀ ρ : YesMetaZFC.SetTheory.Env L n,
          YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l pred ρ p ↔
          YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l pred
            (YesMetaZFC.SetTheory.image_env_l window.shift ρ) p) ∧
      (∀ {n : Nat} (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula n), p.FreeClosed →
        ∃ len q l F r num bit : M.Domain,
          YesMetaZFC.SetTheory.Internal.Num_d n len ∧
          YesMetaZFC.SetTheory.Internal.Sformula_d I ω q l F r ∧
          YesMetaZFC.SetTheory.Internal.Sc_num_d I ω q num ∧
          YesMetaZFC.SetTheory.Oc_pair_d I num len bit ∧ M.mem bit ω ∧
          ∀ (k : Nat) (s : Fin n → Fin k), (∀ i j, i < j → s i < s j) →
            (∀ i, M.mem (orbit (s i).val).val (tail k)) ∧
            (M.mem bit source.D ↔ YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l pred
              ⟨fun i => orbit (s i).val, fun _ => T⟩ p)) ∧
      ∀ (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula 1), p.FreeClosed →
        ∃ (len q l F r num bit : M.Domain) (B : L.Domain),
          YesMetaZFC.SetTheory.Internal.Num_d 1 len ∧
          YesMetaZFC.SetTheory.Internal.Sformula_d I ω q l F r ∧
          YesMetaZFC.SetTheory.Internal.Sc_num_d I ω q num ∧
          YesMetaZFC.SetTheory.Oc_pair_d I num len bit ∧ M.mem bit ω ∧ M.MemberSubset B.val κ ∧
          (∀ x : L.Domain, M.mem x.val B.val ↔ M.mem x.val κ ∧
            YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l pred ⟨fun _ => x, fun _ => T⟩ p) ∧
          (M.mem bit source.D ↔ M.mem B.val U) ∧
          (M.mem B.val U ↔ YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l pred
            ⟨fun _ => critical, fun _ => T⟩ p) := by
  intro M C Z I ω κ U a omega card above measure real L pred
  obtain ⟨source, window, T, named, trace, fixed, expanded, orbitRead, unaryRead⟩ :=
    YesMetaZFC.SetTheory.InnerModel.sharp_relative_measured_real_exists_l
      C omega card above measure real
  refine ⟨source, window, T, ?_⟩
  intro critical orbit tail
  have codeReal : M.MemberSubset source.D ω := fun x hx => ((source.code x).mp hx).1
  have moved : M.mem κ (window.shift critical).val := by
    rw [window.action]
    exact window.critical_move
  have fixesBelow (x : L.Domain) (hx : M.mem x.val κ) : window.shift x = x :=
    Subtype.ext ((window.action x).trans (window.fixed_below x.val hx))
  have originalDiagonal (x : L.Domain) : YesMetaZFC.SetTheory.LargeCardinal.Nu_diagonal_value_d
      Z measure.ultra x.val (window.shift x).val :=
    Eq.mp (congrArg (YesMetaZFC.SetTheory.LargeCardinal.Nu_diagonal_value_d Z measure.ultra x.val)
      (window.action x).symm) (window.diagonal x.val)
  refine ⟨codeReal, source.large, named, trace, window.elementary, moved, fixesBelow,
    fixed, originalDiagonal, @expanded, @orbitRead, ?_⟩
  intro p closed
  obtain ⟨len, q, l, F, r, num, bit, B, arity, form, number, pair, nat, members, inMeasure, atSeed⟩ :=
    unaryRead p closed
  have subset : M.MemberSubset B.val κ := fun x hx =>
    ((members ⟨x, B.property.transitive_l Z hx⟩).mp hx).1
  exact ⟨len, q, l, F, r, num, bit, B, arity, form, number, pair, nat, subset, members, inMeasure, atSeed⟩
