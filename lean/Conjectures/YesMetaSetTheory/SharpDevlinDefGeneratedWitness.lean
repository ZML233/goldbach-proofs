import Conjectures.YesMetaSetTheory.SharpDevlinDefIndiscerniblesFullL.DevlinDefIndiscerniblesFullL
import Conjectures.YesMetaSetTheory.SharpDevlinDefGeneratedWitness.DevlinDefGeneratedWitness
import Conjectures.YesMetaSetTheory.SharpDevlinDefGeneratedWitness.DevlinDefWitnessEquivalence

theorem Conjectures.YesMetaSetTheory.SharpDevlinDefGeneratedWitness :
  (∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC)
  {ω κ : M.Domain} (source : YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_source_m ZC ω κ)
  (wf : WellFounded M.mem),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  ∃ shift : YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_l_shift_m ZC source,
    ∀ a : {a : M.Domain // M.IsUncountableCardinal I ω a},
      let stage := shift.stages a
      YesMetaZFC.SetTheory.InnerModel.Jpdef_value_d I
        YesMetaZFC.SetTheory.InnerModel.lp_set_membership_schema
        (YesMetaZFC.SetTheory.InnerModel.lp_set_membership_env_l source.B) ω a.val stage.U ∧
      M.IsSetBijectionFromTo I stage.generator_graph a.val stage.generator_range ∧
      M.IsIncreasingOrdinalSequence I stage.generator_graph a.val ∧
      YesMetaZFC.SetTheory.Ideal.Oc_club_d a.val stage.generator_range ∧
      ¬ M.CardinalLessOrEqual I stage.generator_range ω ∧
      M.MemberSubset stage.generator_range stage.U ∧
      (∀ x, M.mem x stage.generator_range → M.IsOrdinal x) ∧
      (∀ i x, entry i x stage.generator_graph ↔ M.mem i a.val ∧ shift.generator_relation i x) ∧
      (∀ x, M.mem x stage.generator_range ↔ M.mem x a.val ∧ ∃ i, shift.generator_relation i x) ∧
      ∃ c R : M.Domain,
        YesMetaZFC.SetTheory.Internal.Smem_d I c stage.U R ∧ M.mem source.B stage.U ∧
        YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c stage.U source.B source.B stage.generator_range ∧
        YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω stage.U R stage.generator_range source.real) ∧
(∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC)
  {ω : M.Domain} (hw : M.IsOmega ω) (wf : WellFounded M.mem),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let hasIndiscernibles := fun α : M.Domain =>
    ∃ A b H c R : M.Domain, (∀ x, ¬ M.mem x b) ∧
      YesMetaZFC.SetTheory.InnerModel.Jpdef_value_d I
        YesMetaZFC.SetTheory.InnerModel.lp_set_membership_schema
        (YesMetaZFC.SetTheory.InnerModel.lp_set_membership_env_l b) ω α A ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I c A R ∧ M.mem b A ∧ M.MemberSubset H A ∧
      (∀ x, M.mem x H → M.IsOrdinal x) ∧ ¬ M.CardinalLessOrEqual I H ω ∧
      YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c A b b H
  let sharpExists := ∃ κ, ∃ source : YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_source_m ZC ω κ,
    Nonempty (YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_l_shift_m ZC source)
  let allLevels := ∀ α, M.IsUncountableCardinal I ω α → hasIndiscernibles α
  let someLevel := ∃ α, M.IsUncountableCardinal I ω α ∧ hasIndiscernibles α
  (sharpExists ↔ allLevels) ∧ (allLevels ↔ someLevel) ∧
    (someLevel → ∃ κ, ∃ source : YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_source_m ZC ω κ,
      ∃ shift : YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_l_shift_m ZC source,
        ∀ a : {a : M.Domain // M.IsUncountableCardinal I ω a},
          let stage := shift.stages a
          YesMetaZFC.SetTheory.Ideal.Oc_club_d a.val stage.generator_range ∧
          ∃ c R : M.Domain, YesMetaZFC.SetTheory.Internal.Smem_d I c stage.U R ∧
            YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω stage.U R stage.generator_range source.real)) := by
  constructor
  · intro M ZC ω κ source wf
    dsimp only
    obtain ⟨shift⟩ :=
      YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_source_m.full_l_successor_l ZC source wf
    refine ⟨shift, ?_⟩
    intro a
    exact YesMetaZFC.SetTheory.InnerModel.sharp_devlin_def_witness_of_full_l_l wf shift a
  · intro M ZC ω hw wf
    dsimp only
    have equivalent := YesMetaZFC.SetTheory.InnerModel.sharp_devlin_def_witness_equivalences_l ZC hw wf
    refine ⟨equivalent.1, equivalent.2, ?_⟩
    intro someLevel
    obtain ⟨κ, source, ⟨shift⟩⟩ := equivalent.1.mpr (equivalent.2.mpr someLevel)
    refine ⟨κ, source, shift, ?_⟩
    intro a
    obtain ⟨_, _, _, club, _, _, _, _, _, c, R, smem, _, _, originalReal⟩ :=
      YesMetaZFC.SetTheory.InnerModel.sharp_devlin_def_witness_of_full_l_l wf shift a
    exact ⟨club, c, R, smem, originalReal⟩
