import Conjectures.YesMetaSetTheory.SharpNondomesticLimitFullLengthMeasureRows.TopExtenderPredicateHistory
import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderStageImages
import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderStageCopy
import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderCofinalMovingLegs

theorem Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  (∀ {ω c₀ α T Q G E C d N W P H A B : M.Domain}
    (h : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α) (dc : YesMetaZFC.SetTheory.Dc_d I ω)
    (cone : YesMetaZFC.SetTheory.LargeCardinal.It_cone_d I ω α Q G d N W P)
    (stageCofinal : M.IsCofinalOrdinalSequence I H ω α)
    (a : YesMetaZFC.SetTheory.InnerModel.Fn0_d ω N A)
    (b : YesMetaZFC.SetTheory.InnerModel.Fn0_d ω N B),
    ∃ H₀, YesMetaZFC.SetTheory.InnerModel.Fn0_d ω α H₀ ∧
      (∀ n i x y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n i H₀ →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n x A →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n y B →
        ∃ f u v, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f P ∧
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d u x f ∧
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d v y f) ∧
      (∀ j, M.mem j α → ∃ n i, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n i H₀ ∧ M.mem j i) ∧
      ∀ n i κ p L F, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n i H₀ →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i κ C →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p E →
        YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ L F →
        ∃ m k σ μ q L' F',
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d m k H₀ ∧ M.mem i k ∧
          YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i k σ ∧
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d k μ C ∧
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d k q E ∧
          YesMetaZFC.SetTheory.LargeCardinal.It_payload_d q μ L' F' ∧
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d L L' σ ∧
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d F F' σ) ∧
  (∀ {ω c₀ α T Q G E C i k σ κ μ r s L L' F F'
      c d X R Y S K₀ K₁
      J₀ O₀ Z₀ D₀ p₀ T₀ V₀ q₀ e₀ C₀ W₀
      J₁ O₁ Z₁ D₁ p₁ T₁ V₁ q₁ e₁ C₁ W₁ : M.Domain}
    (h : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α)
    (edge : YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i k σ)
    (ik : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i κ C)
    (km : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d k μ C)
    (ir : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i r E)
    (ks : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d k s E)
    (pay : YesMetaZFC.SetTheory.LargeCardinal.It_payload_d r κ L F)
    (pay' : YesMetaZFC.SetTheory.LargeCardinal.It_payload_d s μ L' F')
    (ic : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q)
    (kd : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d k d Q)
    (mx : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (my : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K₀ X R)
    (target : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ K₁ Y S)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X F)
    (family' : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω μ L' Y F')
    (sys : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ L X R F J₀ O₀ Z₀ D₀ p₀ T₀ V₀)
    (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d D₀ p₀ T₀ V₀ q₀ C₀ W₀)
    (model : YesMetaZFC.SetTheory.Internal.Smdl_d I e₀ C₀ W₀)
    (sys' : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω μ L' Y S F' J₁ O₁ Z₁ D₁ p₁ T₁ V₁)
    (limit' : YesMetaZFC.SetTheory.Internal.Di_limit_d D₁ p₁ T₁ V₁ q₁ C₁ W₁)
    (model' : YesMetaZFC.SetTheory.Internal.Smdl_d I e₁ C₁ W₁),
    let nodeCopy (u value : M.Domain) : Prop :=
      ∃ a B a' D v, YesMetaZFC.SetTheory.KPair_d M u a B ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a a' σ ∧
        YesMetaZFC.SetTheory.LargeCardinal.Ec_class_d σ B D ∧
        YesMetaZFC.SetTheory.KPair_d M v a' D ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d v value q₁
    ∃ τ j₀ j₁,
      YesMetaZFC.SetTheory.Internal.Smap_d I ω e₀ e₁ C₀ C₁ τ ∧
      YesMetaZFC.SetTheory.Internal.Smap_d I ω c e₀ X C₀ j₀ ∧
      YesMetaZFC.SetTheory.Internal.Smap_d I ω d e₁ Y C₁ j₁ ∧
      (∀ B E, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d B E τ ↔
        M.mem B C₀ ∧ ∃ u, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d u B q₀ ∧ nodeCopy u E) ∧
      (∀ x x' B E, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x' σ →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x B j₀ →
        (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d B E τ ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x' E j₁)) ∧
      (∀ g, YesMetaZFC.SetTheory.InnerModel.Fn0_d C₀ C₁ g →
        (∀ u B E, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d u B q₀ → nodeCopy u E →
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d B E g) → g = τ) ∧
      (YesMetaZFC.SetTheory.Wf_rel_d C₁ W₁ → YesMetaZFC.SetTheory.Wf_rel_d C₀ W₀)) := by
  intro M Z
  dsimp only
  constructor
  · exact @YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d.limit_countable_cofinal_moving_legs_l M Z
  · intro ω c₀ α T Q G E C i k σ κ μ r s L L' F F'
      c d X R Y S K₀ K₁
      J₀ O₀ Z₀ D₀ p₀ T₀ V₀ q₀ e₀ C₀ W₀
      J₁ O₁ Z₁ D₁ p₁ T₁ V₁ q₁ e₁ C₁ W₁
      h lim edge ik km ir ks pay pay' ic kd mx my source target
      family family' sys limit model sys' limit' model'
    change YesMetaZFC.SetTheory.LargeCardinal.Ec_limit_d Z ω c X d Y σ σ q₀ q₁ e₀ C₀ W₀ e₁ C₁ W₁
    exact @YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d.limit_stage_copy_l M Z
      ω c₀ α T Q G E C i k σ κ μ r s L L' F F'
      c d X R Y S K₀ K₁
      J₀ O₀ Z₀ D₀ p₀ T₀ V₀ q₀ e₀ C₀ W₀
      J₁ O₁ Z₁ D₁ p₁ T₁ V₁ q₁ e₁ C₁ W₁
      h lim edge ik km ir ks pay pay' ic kd mx my source target
      family family' sys limit model sys' limit' model'
