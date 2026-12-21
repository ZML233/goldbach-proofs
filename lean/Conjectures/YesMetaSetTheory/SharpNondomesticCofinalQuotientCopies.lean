import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderClassLimit
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Ultrapower
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptMember
import YesMetaZFC.SetTheory.Collapse.RelationSequence
import Conjectures.YesMetaSetTheory.SharpNondomesticCofinalQuotientCopies.TopExtenderMovingSchedule
import Conjectures.YesMetaSetTheory.SharpNondomesticCofinalQuotientCopies.TopExtenderLimitLegCopy
import Conjectures.YesMetaSetTheory.SharpNondomesticCofinalQuotientCopies.TopExtenderLimitCopySquare
import Conjectures.YesMetaSetTheory.SharpNondomesticCofinalQuotientCopies.TopExtenderMovingDescent
import Conjectures.YesMetaSetTheory.SharpNondomesticCofinalQuotientCopies.TopExtenderCofinalQuotient
import Conjectures.YesMetaSetTheory.SharpNondomesticCofinalQuotientCopies.TopExtenderCofinalQuotientCopies

theorem Conjectures.YesMetaSetTheory.SharpNondomesticCofinalQuotientCopies :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let InOriginalLeg (P q i y : M.Domain) : Prop :=
    ∃ f a a' g g', YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f P ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a a' f ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d g g' f ∧
      YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d q a' g' y
  ∀ {ω c₀ α T Q G E C d N W P ν J Λ F A H J₂ O₂ V₂ D₂ p₂ T₂ R₂ q b₂ B S : M.Domain}
    (h : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : YesMetaZFC.SetTheory.LargeCardinal.It_cone_d I ω α Q G d N W P)
    (mn : YesMetaZFC.SetTheory.Internal.Smem_d I d N W) (target : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ν J N W)
    (critical : M.IsCofinalOrdinalSequence I C α ν) (sub : M.MemberSubset Λ N)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω ν Λ N F) (coherent : YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I ω ν Λ N F)
    (trace : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_d N F A)
    (readA : ∀ z, M.mem z A ↔ M.mem z N ∧ YesMetaZFC.SetTheory.LargeCardinal.Nd_top_limit_accept_d E P z)
    (rows : ∀ a V, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a V F → YesMetaZFC.SetTheory.LargeCardinal.Nd_top_limit_row_d N A a V)
    (fn : M.IsSetFunction I F) (cofinal : M.IsCofinalOrdinalSequence I H ω α)
    (system : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω ν Λ N W F J₂ O₂ V₂ D₂ p₂ T₂ R₂)
    (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d D₂ p₂ T₂ R₂ q B S) (model : YesMetaZFC.SetTheory.Internal.Smdl_d I b₂ B S),
    ∃ L D p U R e, YesMetaZFC.SetTheory.Internal.Di_system_d ω L D p U R ∧ YesMetaZFC.SetTheory.Internal.Di_limit_d D p U R e B S ∧
      (∀ n m, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n m L ↔ M.mem n ω ∧ M.mem m ω ∧ (n = m ∨ M.mem n m)) ∧
      (∀ v n y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d v n p → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d v y e → YesMetaZFC.SetTheory.KPair_d M v n y) ∧
      (∀ a b i j x y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a i p → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b j p →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a x e → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b y e → (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a b U ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j L ∧ x = y)) ∧
      (∀ a b i j x y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a i p → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b j p →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a x e → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b y e → (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a b R ↔ i = j ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y S)) ∧
      (∀ n i, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n i H →
        ∃ j c₁ Y W₁ κ c p₀ L₀ F₀ σ b₀ B₀ S₀ g τ,
          M.SuccessorOf j i ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j c₁ Q ∧ YesMetaZFC.SetTheory.Internal.Smem_d I c₁ Y W₁ ∧
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i κ C ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p₀ E ∧ YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p₀ κ L₀ F₀ ∧
          YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i j σ ∧ YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω κ L₀ F₀ c c₁ σ ∧
          YesMetaZFC.SetTheory.Internal.Smdl_d I b₀ B₀ S₀ ∧ M.IsSetBijectionFromTo I g B₀ Y ∧ YesMetaZFC.SetTheory.Internal.Smap_d I ω b₀ c₁ B₀ Y g ∧
          YesMetaZFC.SetTheory.Wf_rel_d B₀ S₀ ∧ YesMetaZFC.SetTheory.Internal.Smap_d I ω b₀ b₂ B₀ B τ ∧
          ∀ y, (∃ v, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d v n p ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d v y e) ↔ ∃ x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y τ) ∧
      ∀ Hd, YesMetaZFC.SetTheory.InnerModel.Fn0_d ω B Hd →
        (∀ n m x y, M.SuccessorOf m n → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n x Hd → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d m y Hd → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y x S) →
        ∀ n i, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n i H → ∃ m y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d m y Hd ∧ ¬ InOriginalLeg P q i y := by
  intro M Z
  dsimp only
  exact @YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d.limit_quotient_cofinal_actual_system_l M Z
