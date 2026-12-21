import Conjectures.YesMetaSetTheory.SharpSeedShiftFromMeasuredPrefixes.CommonMeasuredPrefix
import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.RealBlueprintCode
import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.MeasuredStageComparison
import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.MeasuredBlueprintComparison
import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.MeasuredCode
import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.MeasuredWindowCoherence

theorem Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  ∀ {ω B S D D' : M.Domain}
    (W W' : YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedMeasuredWindow_m Z ω B S B)
    (seed : YesMetaZFC.SetTheory.InnerModel.Relative.Lr_seed_d Z ω B S)
    (left : YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω W.code W.target B B W.indiscernibles ∧
      ∃ A Q P₀ P₁ T J A₀ f : M.Domain,
        YesMetaZFC.SetTheory.Internal.Mc_family_d K ω W.height W.code W.target B B A Q P₀ P₁ T J A₀ f ∧
        YesMetaZFC.SetTheory.Internal.Bp_set_d I ω W.code W.target B B W.indiscernibles J D)
    (right : YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω W'.code W'.target B B W'.indiscernibles ∧
      ∃ A Q P₀ P₁ T J A₀ f : M.Domain,
        YesMetaZFC.SetTheory.Internal.Mc_family_d K ω W'.height W'.code W'.target B B A Q P₀ P₁ T J A₀ f ∧
        YesMetaZFC.SetTheory.Internal.Bp_set_d I ω W'.code W'.target B B W'.indiscernibles J D')
    (height : W.height = W'.height) (measure : W.measureSet = W'.measureSet)
    (long : M.MemberSubset ω W.height)
    {m : Nat} (r : Fin m → M.Domain) (rb : ∀ i, M.mem (r i) B),
    D = D' ∧ ∃ p V o x z : M.Domain,
      YesMetaZFC.SetTheory.Internal.Wt_seq_d I r p ∧
      (∀ v, M.mem v V ↔ M.mem v ω ∧ ∃ a n q j : M.Domain,
        M.mem n ω ∧ YesMetaZFC.SetTheory.Internal.Sc_num_d I ω a q ∧
        YesMetaZFC.SetTheory.Oc_pair_d I q n v ∧ M.mem j D ∧
        YesMetaZFC.SetTheory.Internal.Mc_task_d I j a n p) ∧
      M.IsOrdinalOne o ∧ (∀ y, ¬ M.mem y z) ∧
      M.IsCharacteristicFunctionOf I ω ω z o V x ∧
      M.mem x B ∧ YesMetaZFC.SetTheory.InnerModel.Relative.Lr_d Z x ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x W.inverse ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x W'.inverse := by
  intro M Z
  dsimp only
  intro ω B S D D' W W' seed left right height measure long m r rb
  have blue : YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedMeasuredBlueprint_d Z W D :=
    ⟨left.1, left.2⟩
  have blue' : YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedMeasuredBlueprint_d Z W' D' :=
    ⟨right.1, right.2⟩
  obtain ⟨same, p, V, o, x, code, code'⟩ :=
    YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedMeasuredBlueprint_d.named_code_same_measure_l
      Z blue blue' seed height measure long r rb
  obtain ⟨z, empty, characteristic⟩ := code.characteristic
  exact ⟨same, p, V, o, x, z, code.measured.parameters, code.measured.code, code.measured.one,
    empty, characteristic, code.measured.real, code.measured.belongs,
    code.measured.fixed_full, code'.measured.fixed_full⟩
