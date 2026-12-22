import Conjectures.YesMetaSetTheory.StackingCertifiedLimitAndSuccessorCardinal.CertifiedLimitAbsorption
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability

/-! # 认证极限之后的新低秩子集

在同一个认证构造的实际极限载体上接后续宏步。若一步中出现一个新的
较小序数的子集，可接受性给出原载体的小编号。在后续 Jensen 层内限制
这个编号，得到该层对原截点不再是基数的见证。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 引理 2.12 的最后一步。用实际极限载体上的谓词一致性读出同一被动
    初段，把由后续一步产生的小编号限制到 α，且限制图属于后续层。 -/
theoremₛ stacking_certified_successor_cardinal_obstruction_l
    {ξ F θ N E₀ E a U T α ρ B : M.Domain}
    (limξ : M.IsLimitOrdinal ξ) (funF : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F)
    (limθ : M.IsLimitOrdinal θ) (target : Ja_value_d E₀ θ N)
    (archive : Stacking_limit_archive_d ξ F θ N E₀)
    (oa : M.IsOrdinal a) (θa : M.mem θ a) (later : Ja_value_d E a T)
    (agree : ∀ x, M.mem x N → (M.mem x E₀ ↔ M.mem x E))
    (step : Ja_step_d E N U) (acc : Ra_acceptable_d (ZF.modelsKP Z) E a)
    (oα : M.IsOrdinal α) (αN : M.mem α N) (ρα : M.mem ρ α)
    (newMem : M.mem B U) (oldMissing : ¬ M.mem B N) (sub : M.MemberSubset B ρ) :
    ∃ f, M.mem f T ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f α ρ := by
  let L := ZF.models_kpi_l Z
  obtain_dep ⟨P, trace, limit⟩ := stacking_certified_limit_absorption_l Z limξ funF limθ target archive
  have same x (xN : M.mem x N) : M.mem x P ↔ M.mem x E :=
    (((ra_cut_iff_l.mp trace) x).trans (and_iff_right xN)).trans (agree x xN)
  have passive := ja_value_congr_l L limit.1 limit.2.1 same
  have tr := ja_value_trans_l L passive
  have ρN := tr α αN ρ ρα
  have ρU := (ja_step_spec_l L step).2.1 ρ ρN
  obtain_dep ⟨g, gU, inj⟩ := acc θ θa N U passive step ρ ρU (oα.mem ρα)
    ⟨B, newMem, oldMissing, sub⟩
  have gT := (ja_value_equation_l L later g).mpr ⟨θ, θa, N, passive, U, step, gU⟩
  have contain := ja_value_mono_l L (oa.transitive θ θa) passive later
  exact ja_restrict_injection_l Z oa later gT (contain α αN) (contain ρ ρN) inj (tr α αN)

end YesMetaZFC.SetTheory.InnerModel.Stacking
