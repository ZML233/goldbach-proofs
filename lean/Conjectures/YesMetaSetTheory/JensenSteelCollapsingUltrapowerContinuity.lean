import YesMetaZFC.SetTheory.LargeCardinal.Extender.ValueApply
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.DerivedPredicate
import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedClosure
import YesMetaZFC.SetTheory.Card.Cofinality.Basic
import YesMetaZFC.Model.SetTheory.Source.Theory
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingUltrapowerContinuity.DerivedFinitePowerBound
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingUltrapowerContinuity.CollapsingUltrapowerContinuity

theorem Conjectures.YesMetaSetTheory.JensenSteelCollapsingUltrapowerContinuity :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω μ μ' K X R N V A B π κ κ' L slots F ν γ Γ c d j : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ K X R) (sourceCode : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (Ntrans : M.TransitiveSet N) (Vtrans : M.TransitiveSet V)
    (emb : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω N A V B π) (crit : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I N π κ κ')
    (πμ : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d μ μ' π) (supports : M.MemberSubset L μ')
    (slotV : M.MemberSubset slots V) (derived : YesMetaZFC.SetTheory.LargeCardinal.Es_family_d I π μ L slots F)
    (algebra : YesMetaZFC.SetTheory.Internal.Sc_algebra_d N) (rud : YesMetaZFC.SetTheory.InnerModel.Rd_closed_d N) (closed : YesMetaZFC.SetTheory.LargeCardinal.Ec_closed_d ν N)
    (νκ : M.mem ν κ) (agree : YesMetaZFC.SetTheory.LargeCardinal.Ea_subset_d ω μ X N)
    (cf : M.IsCofinality I ν γ) (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω μ L X F)
    (actual : YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω μ L F c d j) (imageΓ : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d γ Γ j),
      ∃ T, M.IsCofinalSubset T Γ ∧
      ∀ y, M.mem y T ↔ ∃ b, M.mem b γ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b y j := by
  intro M Z I ω μ μ' K X R N V A B π κ κ' L slots F ν γ Γ c d j source sourceCode Ntrans Vtrans
    emb crit πμ supports slotV derived algebra rud closed νκ agree cf family actual imageΓ
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_collapsing_ultrapower_continuous_l Z source sourceCode Ntrans Vtrans emb crit πμ supports slotV derived algebra rud
    closed νκ agree cf family actual imageΓ
