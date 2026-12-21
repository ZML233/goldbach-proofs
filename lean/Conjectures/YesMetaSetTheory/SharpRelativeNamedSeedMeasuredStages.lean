import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.MeasuredRealStages
import Conjectures.YesMetaSetTheory.SharpRelativeNamedSeedMeasuredStages.NamedFlatTerms
import Conjectures.YesMetaSetTheory.SharpRelativeNamedSeedMeasuredStages.NamedSeedWitness
import Conjectures.YesMetaSetTheory.SharpRelativeNamedSeedMeasuredStages.NamedSeedMeasuredStages

theorem Conjectures.YesMetaSetTheory.SharpRelativeNamedSeedMeasuredStages :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω B S u₀ κ U c X R : M.Domain}
    (hw : M.IsOmega ω) (standard : YesMetaZFC.SetTheory.Internal.Omega_std_d (M := M) ω)
    (ωX : M.mem ω X) (lim : M.IsLimitOrdinal κ)
    (source : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (base : M.MemberSubset B X) (defaultNamed : M.mem u₀ B)
    (ts : M.TransitiveSet S) (names : ∀ x, x = S ∨ M.mem x S → M.mem x B)
    {nx : Nonempty {x : M.Domain // M.mem x X}}
    (native : (YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx).Models YesMetaZFC.SetTheory.ZF)
    (level : YesMetaZFC.SetTheory.InnerModel.Relative.Ja_value_d (M := M) S κ X)
    (cut : ∀ a, M.mem a κ ↔ M.mem a X ∧ M.IsOrdinal a)
    (measure : YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d (M := M) κ U),
    (∀ {H e : M.Domain} (tr : M.TransitiveSet X) (large : M.mem H U)
      (ready : YesMetaZFC.SetTheory.Internal.Ep_ready_d I ω κ c X B u₀ H)
      (en : M.IsSetBijectionFromTo I e κ H) (inc : M.IsIncreasingOrdinalSequence I e κ),
      ∃ W : YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedMeasuredWindow_m Z ω B S u₀,
        W.height = κ ∧ W.measureSet = U ∧ W.enumeration = e ∧ W.target = X ∧ W.code = c ∧
        W.relation = R ∧ W.indiscernibles = H ∧
        ∀ δ, M.IsLimitOrdinal δ → M.mem δ κ →
          ∃ C k E L, YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedMeasuredStage_d Z W δ C k E L) ∧
    (∀ {μ : M.Domain} (below : M.mem μ κ) (infinite : M.IsInfiniteCardinal I ω μ)
      (small : M.CardinalLessOrEqual I B μ),
      ∃ (W : YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedMeasuredWindow_m Z ω B S u₀) (D : M.Domain),
        W.height = κ ∧ W.measureSet = U ∧ W.target = X ∧ W.code = c ∧ W.relation = R ∧
        YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedMeasuredBlueprint_d Z W D ∧
        ∀ δ, M.IsLimitOrdinal δ → M.mem δ κ →
          ∃ C k E L, YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedMeasuredStage_d Z W δ C k E L) := by
  intro M Z
  dsimp only
  intro ω B S u₀ κ U c X R hw standard ωX lim source base defaultNamed ts names nx native level cut measure
  constructor
  · intro H e tr large ready en inc
    exact YesMetaZFC.SetTheory.InnerModel.Relative.sharp_seed_measured_window_of_named_seed_l
      Z hw standard ωX lim source tr base defaultNamed ts names native level cut measure large ready en inc
  · intro μ below infinite small
    exact YesMetaZFC.SetTheory.InnerModel.Relative.sharp_seed_named_measured_stages_at_layer_l
      Z hw standard ωX lim source base defaultNamed ts names native level cut measure below infinite small
