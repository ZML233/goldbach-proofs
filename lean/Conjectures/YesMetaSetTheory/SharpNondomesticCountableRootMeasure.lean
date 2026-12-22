import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderClassLimit
import Conjectures.YesMetaSetTheory.JensenSteelPowerCollapsingUltrapowerHeight.PowerRepresentativePool
import Conjectures.YesMetaSetTheory.SharpNondomesticCountableRootMeasure.TopExtenderLimitSupportOrder
import Conjectures.YesMetaSetTheory.SharpNondomesticCountableRootMeasure.TopExtenderCountableRootMeasure

theorem Conjectures.YesMetaSetTheory.SharpNondomesticCountableRootMeasure :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (CM : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l CM
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω c₀ α T Q G E C ν : M.Domain}
    (h : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (cof : M.IsCofinalOrdinalSequence I C α ν),
    (∀ {i p κ L F : M.Domain},
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p E →
      YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ L F →
      M.IsOrdinal κ ∧ M.IsOrdinal L ∧ M.mem κ L ∧ M.mem L ν ∧
      ∀ k a, M.mem i k → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d k a C → M.MemberSubset L a) ∧
    (∀ {d N W P J Λ F A J₂ O₂ V₂ D₂ p₂ T₂ R₂ q₂ b₂ B₂ S₂ : M.Domain}
      (lim : M.IsLimitOrdinal α)
      (cone : YesMetaZFC.SetTheory.LargeCardinal.It_cone_d I ω α Q G d N W P)
      (mn : YesMetaZFC.SetTheory.Internal.Smem_d I d N W)
      (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ν J N W)
      (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω ν Λ N F)
      (coherent : YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I ω ν Λ N F)
      (trace : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_d N F A)
      (sub : M.MemberSubset Λ N)
      (readA : ∀ z, M.mem z A ↔ M.mem z N ∧ YesMetaZFC.SetTheory.LargeCardinal.Nd_top_limit_accept_d E P z)
      (rows : ∀ a U, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U F →
        YesMetaZFC.SetTheory.LargeCardinal.Nd_top_limit_row_d N A a U)
      (fn : M.IsSetFunction I F)
      (system : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω ν Λ N W F J₂ O₂ V₂ D₂ p₂ T₂ R₂)
      (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d D₂ p₂ T₂ R₂ q₂ B₂ S₂)
      (model : YesMetaZFC.SetTheory.Internal.Smdl_d I b₂ B₂ S₂)
      (bad : ¬ YesMetaZFC.SetTheory.Wf_rel_d B₂ S₂),
      ∃ o X π r₀ f fₛ cₛ Xₛ Rₛ αₛ βₛ γₛ Tₛ Qₛ Gₛ Eₛ pₛ Pₛ Bₛ Sₛ νₛ Λₛ Fₛ dₛ Nₛ Wₛ r₁
        κ L₀ F₀ p₀ κₛ L₀ₛ F₀ₛ A₀ A₀ₛ : M.Domain,
        (∀ x, ¬ M.mem x o) ∧ YesMetaZFC.SetTheory.Internal.Smem_d I cₛ Xₛ Rₛ ∧
        M.IsRestrictionOf I r₀ π Xₛ ∧ M.CardinalLessOrEqual I Xₛ ω ∧ M.CardinalLessOrEqual I γₛ ω ∧
        YesMetaZFC.SetTheory.LargeCardinal.It_tree_core_d Z ω cₛ γₛ Tₛ Qₛ Gₛ Eₛ ∧
        YesMetaZFC.SetTheory.LargeCardinal.It_branch_d γₛ Tₛ γₛ ∧
        YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z ω Tₛ Qₛ Gₛ Eₛ αₛ βₛ ∧
        (∀ B, YesMetaZFC.SetTheory.LargeCardinal.It_wf_branch_d Z ω γₛ Tₛ Qₛ Gₛ B → False) ∧
        ¬ YesMetaZFC.SetTheory.Wf_rel_d Bₛ Sₛ ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d o cₛ Qₛ ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d o fₛ Pₛ ∧
        YesMetaZFC.SetTheory.LargeCardinal.It_map_d Gₛ o αₛ fₛ ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d o f P ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d fₛ f π ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d Xₛ X π ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d Pₛ P π ∧
        YesMetaZFC.SetTheory.Internal.Smem_d I dₛ Nₛ Wₛ ∧
        YesMetaZFC.SetTheory.Internal.Smap_d I ω cₛ dₛ Xₛ Nₛ fₛ ∧
        YesMetaZFC.SetTheory.Internal.Smap_d I ω dₛ d Nₛ N r₁ ∧ M.IsRestrictionOf I r₁ π Nₛ ∧
        (∀ x y x' y', YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y fₛ →
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x' r₀ →
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y y' r₁ →
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x' y' f) ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d νₛ ν π ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d Λₛ Λ π ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d Fₛ F π ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d αₛ pₛ Eₛ ∧
        YesMetaZFC.SetTheory.LargeCardinal.It_payload_d pₛ νₛ Λₛ Fₛ ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d o κ C ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d o p₀ E ∧
        YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p₀ κ L₀ F₀ ∧
        YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_d X F₀ A₀ ∧
        YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_d Xₛ F₀ₛ A₀ₛ ∧
        YesMetaZFC.SetTheory.LargeCardinal.It_local_d I ω Xₛ Rₛ κₛ L₀ₛ F₀ₛ ∧
        YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω Xₛ A₀ₛ X A₀ r₀ ∧
        YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I Xₛ fₛ κₛ νₛ ∧
        M.mem κₛ L₀ₛ ∧ M.mem L₀ₛ νₛ ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d L₀ₛ Λₛ fₛ ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d F₀ₛ Fₛ fₛ ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d κₛ κ r₀ ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d L₀ₛ L₀ r₀ ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d F₀ₛ F₀ r₀) := by
  intro M CM
  dsimp only
  intro ω c₀ α T Q G E C ν h cof
  constructor
  · intro i p κ L F ip payload
    exact YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d.prior_support_l
      (YesMetaZFC.SetTheory.ZFC.models_zf_l CM) h cof ip payload
  · intro d N W P J Λ F A J₂ O₂ V₂ D₂ p₂ T₂ R₂ q₂ b₂ B₂ S₂
      lim cone mn source family coherent trace sub readA rows fn system limit model bad
    exact YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d.limit_quotient_countable_root_measure_l
      CM h lim cone mn cof source family coherent trace sub readA rows fn system limit model bad
