import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefHierarchyLaws
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace

/-! # 带谓词 Def 后继对纯隶属有界定义的封闭性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 对传递载体上的纯隶属有界定义，背景真值给出带谓词 Def 后继的实际成员。 -/
theoremₛ jpdef_delta_mem_l {ω U T D Y : M.Domain}
    (ne : Nonempty {x : M.Domain // M.mem x U})
    (hw : M.IsOmega ω) (tr : M.TransitiveSet U) (mark : M.MemberSubset T U)
    (step : Jpdef_step_d ((kp_pair_l (ZF.modelsKP Z))) ω U T D) {n} (f : Formula 1 (n + 1))
    (closed : f.FreeClosed) (delta : f.IsDelta0) (ρ : Env (rt_model_l U ne) n)
    (cut : ∀ x : M.Domain, M.mem x Y ↔ ∃ _ : M.mem x U,
      Formula.satisfies ((image_env_l (N := M) Subtype.val ρ).push x) f) :
    M.mem Y D := by
  obtain_dep ⟨c, R, spec⟩ := spred_exists_l ((kp_pair_l (ZF.modelsKP Z))) Z
    (ne.elim fun x => ⟨x.val, x.property⟩) mark
  let S := smdl_structure_l ((kp_pair_l (ZF.modelsKP Z))) (R := R) spec.1.2.1
  let η : Env S n := ⟨ρ.bound, ρ.free⟩
  let q := source_core_l f
  let g := spred_core_l q
  have cg : g.FreeClosed := spred_core_closed_l q (source_core_closed_l f closed)
  let ψ : UnarySchema n := ⟨closedₛ[cg] g⟩
  have read (x : S.Domain) : ψ.denote η x ↔
      Formula.satisfies ((image_env_l (N := M) Subtype.val ρ).push x.val) f := by
    have h := (UnarySchema.read_open g cg η x).trans
      ((spred_core_sat_l ((kp_pair_l (ZF.modelsKP Z))) (ZF.modelsKP Z) spec ne q (ρ.push x)).trans
        (source_core_sat_l f (ρ.push x)))
    exact h.trans (by
      rw [← image_env_push_l (N := M) Subtype.val ρ x]
      exact rt_model_delta_l tr ne delta (ρ.push x))
  exact jpdef_formula_mem_l Z hw tr step spec ψ η fun x =>
    (cut x).trans (exists_congr fun hx => (read ⟨x, hx⟩).symm)

end YesMetaZFC.SetTheory.InnerModel
