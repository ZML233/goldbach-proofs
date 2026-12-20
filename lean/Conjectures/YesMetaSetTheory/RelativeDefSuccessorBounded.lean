import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax
import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import YesMetaZFC.Model.SetTheory.Internal.FiniteSource
import Conjectures.YesMetaSetTheory.RelativeDefSuccessorBounded.Proof

theorem Conjectures.YesMetaSetTheory.RelativeDefSuccessorBounded :
  ∀ {M : YesMetaZFC.SetTheory.Structure}
    (hZF : M.Models YesMetaZFC.SetTheory.ZF) (S : M.Domain) (hS : M.TransitiveSet S),
  let N := YesMetaZFC.SetTheory.InnerModel.Relative.la_model_l S
    (YesMetaZFC.SetTheory.ZF.models_kpi_l hZF)
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
    (YesMetaZFC.SetTheory.ZF.modelsKP
      (YesMetaZFC.SetTheory.InnerModel.Relative.la_model_zf_l S hZF hS))
  ∀ U : N.Domain, ∃ (ω D : N.Domain) (b C : M.Domain),
    N.IsOmega ω ∧
      (∀ Y : N.Domain, N.mem Y D ↔ N.MemberSubset Y U ∧
        ((∀ x : N.Domain, ¬ N.mem x Y) ∨
          ∃ c R a i u s : N.Domain,
            YesMetaZFC.SetTheory.Internal.Smem_d I c U R ∧
            (∃ n F r : N.Domain, YesMetaZFC.SetTheory.Internal.Sformula_d I ω a n F r) ∧
            N.mem i ω ∧ N.mem u U ∧
            ∀ x : N.Domain, N.mem x U →
              (N.mem x Y ↔ YesMetaZFC.SetTheory.Internal.Ssk_wit_d I ω c U u a i s x))) ∧
      YesMetaZFC.SetTheory.InnerModel.Relative.Ja_d S b C ∧ M.mem D.val C :=
  @YesMetaZFC.SetTheory.InnerModel.Relative.la_jdef_bounded_l
