import Conjectures.YesMetaSetTheory.SharpMomegaSmallTestsRecordReadback.MasterCodeAmenability
import Conjectures.YesMetaSetTheory.StackingFullSupportPassiveJensenPrefix.PrefixOrdinalInjection

/-! # 极限 Jensen 宏层上的第一主码可顺从性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 极限宏层中，原层的任意 Σ₁ 谓词在第一投影初段上可顺从。 -/
theoremₛ Ra_r1_d.sigma1_amenable_at_limit_l (Z : M.Models ZF) {ω A α c C R ρ p β B Q d S D}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (pC : M.mem p C) (lim : M.IsLimitOrdinal β)
    {n} {φ : Formula 1 (n + 1)} (hφ : Pr_sigma1_d φ) (cφ : φ.FreeClosed)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) n)
    (test : ∀ q : {z // M.mem z C}, M.mem q.val B →
      (Formula.satisfies (η.push q) φ ↔ M.mem q.val D)) :
    Ra_closed_d D B := by
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K h.level
  refine ⟨(ja_value_closed_l K lim.1 h.level).1,?_⟩
  intro W wB V cut
  obtain_dep ⟨ξ,f,ξρ,fB,inj⟩ := ja_limit_set_small_l Z hw lim h.level h.height wB
  obtain_dep ⟨T,tB,hT⟩ := h.separate_small_injection_l Z hw oa hC hs hρ acc pC ξρ wB fB inj hφ cφ η
    (fun q qw => test q (tr W wB q.val qw))
  exact (ra_cut_unique_l Z.1 hT cut) ▸ tB

/-- 第一归约的宏索引为极限时，主码在载体的任意集合上有实际截口。 -/
theoremₛ Ra_r1_d.master_amenable_at_limit_l (Z : M.Models ZF) {ω A α c C R ρ p β B Q d S}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (pC : M.mem p C) (lim : M.IsLimitOrdinal β) :
    Ra_closed_d Q B := by
  let K := ZF.models_kpi_l Z
  refine ⟨(ja_value_closed_l K lim.1 h.level).1,?_⟩
  intro W wB V cut
  obtain_dep ⟨ξ,f,ξρ,fB,inj⟩ := ja_limit_set_small_l Z hw lim h.level h.height wB
  obtain_dep ⟨T,tB,hT⟩ := h.cut_of_small_injection_l Z hw oa hC hs hρ acc pC ξρ wB fB inj
  exact (ra_cut_unique_l Z.1 hT cut) ▸ tB

end YesMetaZFC.SetTheory.InnerModel
