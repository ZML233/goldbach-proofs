import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstReduct
import Conjectures.YesMetaSetTheory.PredicateHullSharedFirstMasterCode.PredicateCoreHeight
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterTruth
import Conjectures.YesMetaSetTheory.PredicateHullSharedFirstMasterCode.PredicateDefSuccessor

/-! # 第一主码在带谓词 Def 和 Jensen 后继中的位置 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 投影与标准参数属于原层时，原层的实际谓词迹解释第一主码的定义式。
同一个主码属于该结构的 Def，也属于原谓词的紧邻 Jensen 后继。 -/
theoremₛ Ra_r1_d.master_code_in_successors_l (Z : M.Models ZF)
    {ω A α c C T S ρ p β B Q d R D b W : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (trace : Ra_cut_d A C T) (source : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C T S)
    (ρC : M.mem ρ C) (pC : M.mem p C)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d R)
    (hD : Jpdef_step_d (kp_pair_l (ZF.modelsKP Z)) ω C T D)
    (ob : M.IsOrdinal b) (next : M.SuccessorOf b α) (hW : Ja_value_d A b W) :
    M.mem Q D ∧ M.mem Q W := by
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l (ZF.modelsKP Z)
  let N := smdl_structure_l I (R := S) source.1.2.1
  have restricted : Ja_value_d T α C := ja_value_trace_l K oa hC trace
  obtain_dep ⟨f, _, closed, sat⟩ := h.code.definable_l Z hw oa restricted source ρC pC
  let ψ : UnarySchema 2 := ⟨closedₛ[closed] f⟩
  let r : N.Domain := ⟨ρ, ρC⟩
  let t : N.Domain := ⟨p, pC⟩
  let η : Env N 2 := ⟨Fin.cases r (fun _ => t), fun _ => t⟩
  have read (x : N.Domain) : ψ.denote η x ↔ M.mem x.val Q := by
    refine (UnarySchema.read_open f closed η x).trans ?_
    refine (Formula.closed_env_l f closed ?_).trans (sat x)
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i
  have cut (x : M.Domain) : M.mem x Q ↔ ∃ hx : M.mem x C, ψ.denote η ⟨x, hx⟩ := by
    constructor
    · intro hx
      have xC := h.initial x (h.model.2.1 x hx)
      exact ⟨xC, (read ⟨x, xC⟩).mpr hx⟩
    · rintro ⟨hx, truth⟩
      exact (read ⟨x, hx⟩).mp truth
  have qD := jpdef_formula_mem_l Z hw (ja_value_trans_l K hC) hD source ψ η cut
  have step := ja_successor_l K oa next hC hW
  have cW := (ja_step_spec_l K step).2.2
  have tW := (ja_value_closed_l K ob hW).2 C cW T trace
  obtain_dep ⟨V, vW, members⟩ := ja_predicate_definable_l Z ob hW cW tW source ψ η
  have eq : V = Q := Z.1.eq_of_same_members V Q fun x => (members x).trans (cut x).symm
  exact ⟨qD, eq ▸ vW⟩

end YesMetaZFC.SetTheory.InnerModel
