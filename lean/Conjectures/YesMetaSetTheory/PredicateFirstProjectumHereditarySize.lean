import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import YesMetaZFC.SetTheory.Hereditary
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstReduct
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProjectum
import Conjectures.YesMetaSetTheory.PredicateFirstProjectumHereditarySize.ProjectumHereditaryInternal

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal

theorem Conjectures.YesMetaSetTheory.PredicateFirstProjectumHereditarySize :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ω A α c C R ρ p β B Q d S : M.Domain},
  M.IsOmega ω →
  ∀ (oa : M.IsOrdinal α) (hC : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α C),
  YesMetaZFC.SetTheory.Internal.Spred_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c C A R →
  YesMetaZFC.SetTheory.InnerModel.Ra_pr1_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω c C ρ →
  YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) A α →
  YesMetaZFC.SetTheory.InnerModel.Ra_r1_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω A α c C ρ p β B Q d S →
  M.mem p C →
    (∀ x, M.mem x B ↔
      ∃ T ξ f, M.mem T C ∧ YesMetaZFC.SetTheory.Tc_d x T ∧ M.mem ξ ρ ∧ M.mem f C ∧
        M.IsSetInjectionFromTo (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) f T ξ) ∧
    (∀ (ne : Nonempty {x // M.mem x C}),
      let N := YesMetaZFC.SetTheory.InnerModel.rt_model_l C ne
      let J := YesMetaZFC.SetTheory.Internal.rt_pair_l (YesMetaZFC.SetTheory.InnerModel.ja_value_trans_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z) hC) ne Z.1
        (fun _ _ xC yC =>
          (YesMetaZFC.SetTheory.InnerModel.ja_value_closed_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z) oa hC).1.exists_l
            (YesMetaZFC.SetTheory.ZF.modelsKP Z) .pair xC yC xC)
      (∀ x : N.Domain, M.mem x.val B ↔ ∃ T ξ : N.Domain,
        YesMetaZFC.SetTheory.Tc_d (M := N) x T ∧ M.mem ξ.val ρ ∧ N.CardinalLessOrEqual J T ξ) ∧
      (∀ ρC : M.mem ρ C, ∃ H : N.Domain, H.val = B ∧ YesMetaZFC.SetTheory.H_d J ⟨ρ, ρC⟩ H)) := by
  intro M Z ω A α c C R ρ p β B Q d S hw oa hC hs hρ acc reduct pC
  constructor
  · intro x
    exact reduct.hereditary_iff_l Z hw oa hC hs hρ acc pC
  · intro ne
    constructor
    · intro x
      exact reduct.hereditary_relative_iff_l Z hw oa hC hs hρ acc pC ne x
    · intro ρC
      exact reduct.hereditary_internal_set_l Z hw oa hC hs hρ acc pC ne ρC
