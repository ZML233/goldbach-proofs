import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedClosure
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingUltrapowerHeight.UltrapowerOrdinalBound
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingUltrapowerHeight.CollapsingUltrapowerHeight

theorem Conjectures.YesMetaSetTheory.JensenSteelCollapsingUltrapowerHeight :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω μ μ' K X R N V A B π κ κ' L slots F ν γ Γ c d Y S j Ω : M.Domain},
  YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω μ K X R →
  YesMetaZFC.SetTheory.Internal.Smem_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c X R →
  YesMetaZFC.SetTheory.Internal.Smem_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) d Y S →
  YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω μ L F c d j →
  M.TransitiveSet N →
  M.TransitiveSet V →
  YesMetaZFC.SetTheory.Internal.Spred_emb_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω N A V B π →
  YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) N π κ κ' →
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d μ μ' π →
  M.MemberSubset L μ' →
  M.MemberSubset slots V →
  YesMetaZFC.SetTheory.LargeCardinal.Es_family_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) π μ L slots
  F →
  YesMetaZFC.SetTheory.Internal.Sc_algebra_d N →
  YesMetaZFC.SetTheory.InnerModel.Rd_closed_d N →
  YesMetaZFC.SetTheory.LargeCardinal.Ec_closed_d ν N →
  M.mem ν κ →
  YesMetaZFC.SetTheory.LargeCardinal.Ea_subset_d ω μ X N →
  YesMetaZFC.SetTheory.Structure.IsCofinality
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z))
  ν γ →
  YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω μ L X F →
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d γ Γ j →
  YesMetaZFC.SetTheory.Structure.IsRegularCardinal
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l
  (YesMetaZFC.SetTheory.ZF.modelsKP Z))
  Ω →
  M.mem γ Ω →
  (∀ (a : M.Domain),
  M.mem a X →
  M.IsOrdinal a →
  ∃ f, M.mem f X ∧ YesMetaZFC.SetTheory.Internal.Sc_index_d γ a f) →
  (∀ (b : M.Domain),
  M.mem b γ →
  ∃ χ G,
  M.mem χ Ω ∧
  YesMetaZFC.SetTheory.Structure.IsInfiniteCardinal
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l
  (YesMetaZFC.SetTheory.ZF.modelsKP Z))
  ω χ ∧
  YesMetaZFC.SetTheory.Structure.CardinalLessOrEqual
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l
  (YesMetaZFC.SetTheory.ZF.modelsKP Z))
  L χ ∧
  YesMetaZFC.SetTheory.Structure.CardinalLessOrEqual
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l
  (YesMetaZFC.SetTheory.ZF.modelsKP Z))
  G χ ∧
  ∀ (n D f : M.Domain),
  M.mem n ω →
  YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d μ n
  D →
  M.mem f X →
  YesMetaZFC.SetTheory.InnerModel.Fn0_d D b f →
  M.mem f G) →
  M.mem Γ Ω ∧
  ∃ height,
  M.IsOrdinal height ∧
  (∀ (a : M.Domain), M.mem a height ↔ M.mem a Y ∧ M.IsOrdinal a) ∧
  M.MemberSubset height Ω := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_collapsing_ultrapower_height_l
