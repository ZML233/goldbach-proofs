import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderClassLimit
import Conjectures.YesMetaSetTheory.JensenSteelPowerCollapsingUltrapowerHeight.PowerRepresentativePool
import Conjectures.YesMetaSetTheory.SharpNondomesticCountableTreeNoWfBranch.TreeCoreReflectReadback
import Conjectures.YesMetaSetTheory.SharpNondomesticCountableTreeNoWfBranch.LinearActiveStep
import Conjectures.YesMetaSetTheory.SharpNondomesticCountableTreeNoWfBranch.TopExtenderLimitActiveRead
import Conjectures.YesMetaSetTheory.SharpNondomesticCountableTreeNoWfBranch.TopExtenderOldStepReadback
import Conjectures.YesMetaSetTheory.SharpNondomesticCountableTreeNoWfBranch.TopExtenderReflectedTree
import Conjectures.YesMetaSetTheory.SharpNondomesticCountableTreeNoWfBranch.TopExtenderLimitCountableCertifiedTree
import Conjectures.YesMetaSetTheory.SharpNondomesticCountableTreeNoWfBranch.TopExtenderLimitCountableGeometry

theorem Conjectures.YesMetaSetTheory.SharpNondomesticCountableTreeNoWfBranch :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (CM : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l CM
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω c₀ α T Q G E C d N W P ν J Λ F A J₂ O₂ V₂ D₂ p₂ T₂ R₂ q₂ b₂ B₂ S₂ : M.Domain}
    (h : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : YesMetaZFC.SetTheory.LargeCardinal.It_cone_d I ω α Q G d N W P) (mn : YesMetaZFC.SetTheory.Internal.Smem_d I d N W)
    (cof : M.IsCofinalOrdinalSequence I C α ν) (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ν J N W)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω ν Λ N F) (coherent : YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I ω ν Λ N F)
    (trace : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_d N F A) (sub : M.MemberSubset Λ N)
    (readA : ∀ z, M.mem z A ↔ M.mem z N ∧ YesMetaZFC.SetTheory.LargeCardinal.Nd_top_limit_accept_d E P z)
    (rows : ∀ a U, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U F → YesMetaZFC.SetTheory.LargeCardinal.Nd_top_limit_row_d N A a U) (fn : M.IsSetFunction I F)
    (system : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω ν Λ N W F J₂ O₂ V₂ D₂ p₂ T₂ R₂)
    (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d D₂ p₂ T₂ R₂ q₂ B₂ S₂) (model : YesMetaZFC.SetTheory.Internal.Smdl_d I b₂ B₂ S₂) (bad : ¬ YesMetaZFC.SetTheory.Wf_rel_d B₂ S₂),
    ∃ β γ T' Q' G' E' j p e X Aᵣ Rᵣ D π,
      M.SuccessorOf β α ∧ M.SuccessorOf γ β ∧ YesMetaZFC.SetTheory.LargeCardinal.It_tree_core_d Z ω c₀ γ T' Q' G' E' ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_map_d G' α β j ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d α p E' ∧ YesMetaZFC.SetTheory.Internal.Spred_d I e X Aᵣ Rᵣ ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d ω B₂ D ∧ YesMetaZFC.SetTheory.Wf_desc_d S₂ D ∧
    ∃ cₛ eₛ Aₛ Xₛ Rₛ Rₐ r₀ bₛ Bₛ Sₛ r₂ Dₛ αₛ βₛ γₛ Tₛ Qₛ Gₛ Eₛ dₛ jₛ pₛ qₛ D₂ₛ p₂ₛ T₂ₛ R₂ₛ Pₛ Nₛ Wₛ r₁,
      YesMetaZFC.SetTheory.Internal.Smem_d I cₛ Xₛ Rₛ ∧ YesMetaZFC.SetTheory.Internal.Spred_d I eₛ Xₛ Aₛ Rₐ ∧ YesMetaZFC.SetTheory.Internal.Smap_d I ω eₛ e Xₛ X r₀ ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_diagram_d I ω γₛ Tₛ Qₛ Gₛ ∧ YesMetaZFC.SetTheory.LargeCardinal.It_branch_d γₛ Tₛ γₛ ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_tree_core_d Z ω cₛ γₛ Tₛ Qₛ Gₛ Eₛ ∧
      (∀ B, YesMetaZFC.SetTheory.LargeCardinal.It_wf_branch_d Z ω γₛ Tₛ Qₛ Gₛ B → False) ∧
      M.CardinalLessOrEqual I γₛ ω ∧ M.CardinalLessOrEqual I Xₛ ω ∧ M.CardinalLessOrEqual I Bₛ ω ∧
      (∀ i c X R, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Qₛ → YesMetaZFC.SetTheory.KPair_d M c X R → M.CardinalLessOrEqual I X ω) ∧
      (∀ z, (∀ x, ¬ M.mem x z) → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d z cₛ Qₛ) ∧
      M.IsSetFunction I Eₛ ∧
      (∀ i, (∃ v, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i v Eₛ) ↔ ∃ k, M.mem k γₛ ∧ M.SuccessorOf k i) ∧
      (∀ δ, M.mem δ γₛ → M.IsLimitOrdinal δ → YesMetaZFC.SetTheory.LargeCardinal.It_limit_d Tₛ Qₛ Gₛ δ) ∧
      M.SuccessorOf βₛ αₛ ∧ M.SuccessorOf γₛ βₛ ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d αₛ dₛ Qₛ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d βₛ bₛ Qₛ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d αₛ pₛ Eₛ ∧ YesMetaZFC.SetTheory.LargeCardinal.It_map_d Gₛ αₛ βₛ jₛ ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I dₛ Nₛ Wₛ ∧ YesMetaZFC.SetTheory.Internal.Smdl_d I bₛ Bₛ Sₛ ∧ YesMetaZFC.SetTheory.Internal.Smap_d I ω dₛ bₛ Nₛ Bₛ jₛ ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_active_d Z ω dₛ dₛ bₛ jₛ pₛ ∧ YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z ω Tₛ Qₛ Gₛ Eₛ αₛ βₛ ∧
      YesMetaZFC.SetTheory.Internal.Smap_d I ω dₛ d Nₛ N r₁ ∧ YesMetaZFC.SetTheory.Internal.Smap_d I ω bₛ b₂ Bₛ B₂ r₂ ∧
      M.IsRestrictionOf I r₀ π Xₛ ∧ M.IsRestrictionOf I r₁ π Nₛ ∧ M.IsRestrictionOf I r₂ π Bₛ ∧
      (∀ x y x' y', YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y jₛ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x' r₁ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y y' r₂ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x' y' j) ∧
      YesMetaZFC.SetTheory.Internal.Di_limit_d D₂ₛ p₂ₛ T₂ₛ R₂ₛ qₛ Bₛ Sₛ ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d qₛ q₂ π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d D₂ₛ D₂ π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p₂ₛ p₂ π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d T₂ₛ T₂ π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d R₂ₛ R₂ π ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d Bₛ B₂ π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d Sₛ S₂ π ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d Tₛ T' π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d Qₛ Q' π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d Gₛ G' π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d Eₛ E' π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d Pₛ P π ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d αₛ α π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d βₛ β π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d jₛ j π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d pₛ p π ∧
      (∀ i i' f f', YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i i' π → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d f f' π → M.mem i αₛ →
        (YesMetaZFC.SetTheory.LargeCardinal.It_map_d Gₛ i αₛ f ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f Pₛ)) ∧
      YesMetaZFC.SetTheory.InnerModel.Fn0_d ω Bₛ Dₛ ∧ YesMetaZFC.SetTheory.Wf_desc_d Sₛ Dₛ ∧ ¬ YesMetaZFC.SetTheory.Wf_rel_d Bₛ Sₛ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d Dₛ D π ∧
      (∀ n v, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n v D ↔ ∃ w, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n w Dₛ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d w v r₂) := by
  intro M CM
  dsimp only
  exact @YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d.limit_quotient_countable_geometry_l M CM
