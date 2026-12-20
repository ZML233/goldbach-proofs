import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import Conjectures.YesMetaSetTheory.JensenSteelUltrapowerPrefixAgreement.UltrapowerPhalanxPrefix

theorem Conjectures.YesMetaSetTheory.JensenSteelUltrapowerPrefixAgreement :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ω κ K K' L F X R X' R' c c' d d' Y S Y' S' j j' B B₀ B₁
      E E' A A' U C α exchangePoint Λ : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω κ K X R) (source' : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω κ K' X' R')
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X F) (agree : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ X X')
    (hm : YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c X R) (hm' : YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c' X' R')
    (hn : YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) d Y S) (hn' : YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) d' Y' S')
    (ultra : YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω κ L F c d j) (ultra' : YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω κ L F c' d' j')
    (hB : M.mem B X) (hB' : M.mem B X') (trB : M.TransitiveSet B)
    (common : ∀ n D f, M.mem n ω → YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D → YesMetaZFC.SetTheory.InnerModel.Fn0_d D B f →
      (M.mem f X ↔ M.mem f X'))
    (image : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d B B₀ j) (image' : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d B B₁ j')
    (leftPred : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d E A j) (rightPred : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d E' A' j')
    (layer : M.mem U B) (trace : M.mem C B) (index : M.mem α B)
    (trU : M.TransitiveSet U) (height : YesMetaZFC.SetTheory.InnerModel.Ra_height_d α U)
    (leftCut : YesMetaZFC.SetTheory.InnerModel.Ra_cut_d E U C) (rightCut : YesMetaZFC.SetTheory.InnerModel.Ra_cut_d E' U C)
    (exchangeOrdinal : M.IsOrdinal exchangePoint) (low : M.mem α exchangePoint) (exchange : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d exchangePoint Λ j'),
  ∃ V D η, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d U V j ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d U V j' ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d C D j ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d C D j' ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d α η j ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d α η j' ∧
      M.mem V B₀ ∧ M.mem V B₁ ∧ M.mem V Y ∧ M.mem V Y' ∧
      M.mem η Λ ∧ M.IsOrdinal η ∧ M.TransitiveSet V ∧ YesMetaZFC.SetTheory.InnerModel.Ra_height_d η V ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A V D ∧ YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A' V D ∧
      ∀ x, M.mem x V → (M.mem x A ↔ M.mem x A') := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_ultrapower_phalanx_prefix_l
