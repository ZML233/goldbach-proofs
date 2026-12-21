import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderClassLimit
import Conjectures.YesMetaSetTheory.JensenSteelPowerCollapsingUltrapowerHeight.PowerRepresentativePool
import Conjectures.YesMetaSetTheory.SharpNondomesticLimitWfFromContinuation.CountableCore
import Conjectures.YesMetaSetTheory.SharpNondomesticLimitWfFromContinuation.ConeComparison
import Conjectures.YesMetaSetTheory.SharpNondomesticLimitWfFromContinuation.TopExtenderLimitReplay
import Conjectures.YesMetaSetTheory.SharpNondomesticLimitWfFromContinuation.TopExtenderLimitContinuation
import Conjectures.YesMetaSetTheory.SharpNondomesticLimitWfFromContinuation.TopExtenderLimitCountable
import Conjectures.YesMetaSetTheory.SharpNondomesticLimitWfFromContinuation.TopExtenderLimitWellFounded
import Conjectures.YesMetaSetTheory.SharpNondomesticLimitWfFromContinuation.TopExtenderLimitPrefixReplay

theorem Conjectures.YesMetaSetTheory.SharpNondomesticLimitWfFromContinuation :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω c₀ α T Q G E C d N W P ν J Λ F A β θ U Q' G' E' C'
      J₂ O₂ V₂ D₂ p₂ T₂ R₂ q₂ b₂ B₂ S₂ : M.Domain}
    (h : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : YesMetaZFC.SetTheory.LargeCardinal.It_cone_d I ω α Q G d N W P) (mn : YesMetaZFC.SetTheory.Internal.Smem_d I d N W)
    (cof : M.IsCofinalOrdinalSequence I C α ν) (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ν J N W)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω ν Λ N F) (coherent : YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I ω ν Λ N F)
    (trace : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_d N F A) (sub : M.MemberSubset Λ N)
    (readA : ∀ z, M.mem z A ↔ M.mem z N ∧ YesMetaZFC.SetTheory.LargeCardinal.Nd_top_limit_accept_d E P z)
    (rows : ∀ a U, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U F → YesMetaZFC.SetTheory.LargeCardinal.Nd_top_limit_row_d N A a U) (fn : M.IsSetFunction I F)
    (system : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω ν Λ N W F J₂ O₂ V₂ D₂ p₂ T₂ R₂)
    (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d D₂ p₂ T₂ R₂ q₂ B₂ S₂) (model : YesMetaZFC.SetTheory.Internal.Smdl_d I b₂ B₂ S₂)
    (later : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d Z ω c₀ θ U Q' G' E' C') (lim' : M.IsLimitOrdinal θ)
    (succ : M.SuccessorOf β α) (hβ : M.mem β θ)
    (models : ∀ i c, M.mem i α → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q')
    (maps : ∀ i k f, M.mem k α → YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i k f → YesMetaZFC.SetTheory.LargeCardinal.It_map_d G' i k f)
    (moves : ∀ i p, M.mem i α → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p E → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p E')
    (criticals : ∀ i κ, M.mem i α → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i κ C → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i κ C'),
    ∃ γ T₃ Q₃ G₃ E₃ j b f Y V t,
      M.SuccessorOf γ β ∧ YesMetaZFC.SetTheory.LargeCardinal.It_tree_core_d Z ω c₀ γ T₃ Q₃ G₃ E₃ ∧ YesMetaZFC.SetTheory.LargeCardinal.It_branch_d γ T₃ γ ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d α d Q₃ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d β b₂ Q₃ ∧ YesMetaZFC.SetTheory.LargeCardinal.It_map_d G₃ α β j ∧
      YesMetaZFC.SetTheory.Internal.Smap_d I ω d b₂ N B₂ j ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_constants_d N q₂ j ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d β b Q' ∧ YesMetaZFC.SetTheory.LargeCardinal.It_map_d G' α β f ∧ YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω ν Λ F d b f ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I b Y V ∧ YesMetaZFC.SetTheory.Internal.Smap_d I ω b₂ b B₂ Y t ∧ YesMetaZFC.SetTheory.LargeCardinal.It_comp_d j t f ∧
      (∀ i u, M.mem i α → (YesMetaZFC.SetTheory.LargeCardinal.It_map_d G₃ i β u ↔ ∃ g, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i g P ∧ YesMetaZFC.SetTheory.LargeCardinal.It_comp_d g j u)) ∧
      (∀ i u v, M.mem i α → YesMetaZFC.SetTheory.LargeCardinal.It_map_d G₃ i β u → YesMetaZFC.SetTheory.LargeCardinal.It_map_d G' i β v → YesMetaZFC.SetTheory.LargeCardinal.It_comp_d u t v) ∧
      YesMetaZFC.SetTheory.Wf_rel_d B₂ S₂ ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_collapse_d Z ω N W q₂ b₂ B₂ S₂ := by
  intro M Z
  dsimp only
  exact @YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d.limit_quotient_wf_of_continuation_l M Z
