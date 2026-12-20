import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.DerivedPredicate
import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedClosure
import YesMetaZFC.SetTheory.Card.Cofinality.Basic
import YesMetaZFC.SetTheory.Filter.Relative
import YesMetaZFC.Model.SetTheory.Source.Theory
import Conjectures.YesMetaSetTheory.JensenSteelDerivedFunctionBound.ThickClubCofinality
import Conjectures.YesMetaSetTheory.JensenSteelDerivedFunctionBound.ThickCofinalityTrace
import Conjectures.YesMetaSetTheory.JensenSteelDerivedFunctionBound.ThickFilter
import Conjectures.YesMetaSetTheory.JensenSteelDerivedFunctionBound.StackThickness
import Conjectures.YesMetaSetTheory.JensenSteelDerivedFunctionBound.ThickLimitBasis
import Conjectures.YesMetaSetTheory.JensenSteelDerivedFunctionBound.ThickIterationRange
import Conjectures.YesMetaSetTheory.JensenSteelDerivedFunctionBound.DerivedCommonPoint
import Conjectures.YesMetaSetTheory.JensenSteelDerivedFunctionBound.CollapsingUltrapowerBound

theorem Conjectures.YesMetaSetTheory.JensenSteelDerivedFunctionBound :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ω N V A B π D D' a P U ν γ f : M.Domain}
    (hw : M.IsOmega ω) (Ntrans : M.TransitiveSet N) (Vtrans : M.TransitiveSet V)
    (emb : YesMetaZFC.SetTheory.Internal.Spred_emb_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω N A V B π)
    (algebra : YesMetaZFC.SetTheory.Internal.Sc_algebra_d N) (closed : YesMetaZFC.SetTheory.LargeCardinal.Ec_closed_d ν N)
    (lengthFixed : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ν ν π)
    (indexFixed : ∀ i, M.mem i ν → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i i π)
    (space : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d D D' π) (seed : M.mem a D')
    (derived : YesMetaZFC.SetTheory.LargeCardinal.Ed_filter_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) π a D U) (ultra : YesMetaZFC.SetTheory.FilterZF.Rel_ultra_d (ℳ := M) D P U)
    (cf : M.IsCofinality (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ν γ) (fn : YesMetaZFC.SetTheory.InnerModel.Fn0_d D γ f)
    (admissible : ∀ b, M.mem b γ → ∃ T, M.mem T P ∧ (∀ x, M.mem x T ↔ M.mem x D ∧ ∃ y, M.mem y γ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f ∧ M.mem b y)),
    ∃ b, M.mem b γ ∧ ∃ C, M.mem C U ∧
      ∀ x y, M.mem x C → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f → M.mem y b := by
  intro M Z ω N V A B π D D' a P U ν γ f hw Ntrans Vtrans emb algebra closed lengthFixed indexFixed space seed derived ultra cf fn admissible
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_derived_function_bounded_l Z hw Ntrans Vtrans emb algebra closed lengthFixed indexFixed space seed derived ultra cf fn admissible
