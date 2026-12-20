import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstReduct
import Conjectures.YesMetaSetTheory.PredicateFirstMasterCodeAmenability.ProjectumSuccessorAmenability

theorem Conjectures.YesMetaSetTheory.PredicateFirstMasterCodeAmenability :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ω A α c C R ρ p β B Q d S : M.Domain},
  let k := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l k
  ∀ (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (hC : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α C)
    (hs : YesMetaZFC.SetTheory.Internal.Spred_d I c C A R)
    (hρ : YesMetaZFC.SetTheory.InnerModel.Ra_pr1_d k ω c C ρ)
    (acc : YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d k A α)
    (h : YesMetaZFC.SetTheory.InnerModel.Ra_r1_d k ω A α c C ρ p β B Q d S)
    (pC : M.mem p C),
    YesMetaZFC.SetTheory.InnerModel.Ra_closed_d Q B ∧
      (∀ {D : M.Domain} {n : Nat} {φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 (n + 1)}
        (hφ : YesMetaZFC.SetTheory.InnerModel.Pr_sigma1_d φ) (cφ : φ.FreeClosed)
        (η : YesMetaZFC.SetTheory.Env
          (YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := R) hs.1.2.1) n),
        (∀ q : {z // M.mem z C}, M.mem q.val B →
          (YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies (η.push q) φ ↔ M.mem q.val D)) →
        YesMetaZFC.SetTheory.InnerModel.Ra_closed_d D B) :=
  fun {M} Z {ω A α c C R ρ p β B Q d S} hw oa hC hs hρ acc h pC =>
    ⟨h.master_amenable_l Z hw oa hC hs hρ acc pC,
     fun {D} {n} {φ} hφ cφ η test =>
       h.sigma1_amenable_l Z hw oa hC hs hρ acc pC hφ cφ η test⟩
