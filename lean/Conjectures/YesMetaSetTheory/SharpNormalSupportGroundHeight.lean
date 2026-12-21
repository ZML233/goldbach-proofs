import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportStage
import Conjectures.YesMetaSetTheory.SharpNormalSupportGroundHeight.NormalSupportGroundHeight

theorem Conjectures.YesMetaSetTheory.SharpNormalSupportGroundHeight :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC)
    {ω κ ℓ U X c R : M.Domain},
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  M.IsOmega ω → M.IsCardinal I κ → M.mem ω κ → M.IsLimitOrdinal ℓ →
  YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d κ U →
  M.TransitiveSet X → M.mem κ X → YesMetaZFC.SetTheory.Internal.Smem_d I c X R →
  ∃ S G D q f Y d K j b,
    YesMetaZFC.SetTheory.Fseq_space_d I ω κ S ∧ M.IsFunctionSpace I G S X ∧
    YesMetaZFC.SetTheory.LargeCardinal.Nm_stage_d Z ω ℓ U G D q f Y d K ∧
    (∀ x y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y D ↔ M.mem x X ∧ x = y) ∧
    M.TransitiveSet Y ∧ YesMetaZFC.SetTheory.Internal.Smem_d I d Y K ∧
    YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X Y j ∧
    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d κ b j ∧ M.IsOrdinal b ∧ M.MemberSubset ℓ b ∧
    ∀ x t y, M.mem x X → YesMetaZFC.SetTheory.LargeCardinal.Nm_term_d Z ω ℓ G t →
      YesMetaZFC.SetTheory.LargeCardinal.Nm_ground_term_d S x t →
      (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y j ↔
        YesMetaZFC.SetTheory.LargeCardinal.Nm_stage_value_d q f t y) := by
  intro M C ω κ ℓ U X c R
  dsimp only
  intro hw card above lim measure trans κX source
  exact YesMetaZFC.SetTheory.LargeCardinal.nm_support_ground_height_l
    C hw card above lim measure trans κX source
