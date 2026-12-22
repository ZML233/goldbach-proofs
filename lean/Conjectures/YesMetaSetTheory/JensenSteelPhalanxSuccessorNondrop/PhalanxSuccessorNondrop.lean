import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorNondrop.PhalanxDegreeRepresentativeBound
import Conjectures.YesMetaSetTheory.JensenSteelJensenUltrapowerLowHeight.PredicateHeightCardinal
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ActivityRead

/-! # 溢出的原后继没有模型下降

Jensen–Steel 引理 4.8。原前驱的真 Jensen 初段在其前驱中拥有实际序数截面，
该截面和原扩张子长度共用一个背景基数以下的无限基数界。同一原度数的
代表数界控制实际坍塌目标。CMIP 6.6 的模型下降条款随后给出原前驱等于
施加源，以及后继节点不属于模型下降集。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_phalanx_ordinal_below_l (theory : M.Models ZF) {Ω P x : M.Domain}
    (oΩ : M.IsOrdinal Ω) (tr : M.TransitiveSet P) (lower : ¬ M.mem Ω P)
    (ox : M.IsOrdinal x) (hx : M.mem x P) : M.mem x Ω := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP theory) ox oΩ with eq | lt | gt
  · exact (lower (eq ▸ hx)).elim
  · exact lt
  · exact (lower (tr x hx Ω gt)).elim

/-- 真初段的序数截面和原扩张子长度均低于 Ω，因此实际原度数超幂的
    序数高度也低于 Ω。 -/
theoremₛ js_phalanx_proper_successor_height_l
    {ω κ L F degree X P A a β Ω Y N p T R q C W e : M.Domain}
    (hw : M.IsOmega ω) (background : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω Ω)
    (oα : M.IsOrdinal a) (parent : Ja_value_d A a P)
    (βa : M.mem β a) (properLayer : Ja_value_d A β X)
    (predecessorBound : ¬ M.mem Ω P) (supportBound : M.mem L Ω)
    (reps : Js_degree_representatives_d (ZF.modelsKP Z) ω κ L F X degree N)
    (limit : Di_limit_d N p T R q C W)
    (collapse : Wc_graph_d C W e) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y) :
    ∃ δ, M.IsOrdinal δ ∧ M.mem δ Ω ∧ Ra_height_d δ Y := by
  let K := ZF.models_kpi_l Z
  have parentTrans := ja_value_trans_l K parent
  have oβ := oα.mem βa
  have prefixMem := ja_value_mem_l K βa properLayer parent
  obtain_dep ⟨η, ηP, sectionRead⟩ := ja_ordinal_part_l Z oα parent prefixMem
  obtain_dep ⟨θ, oθ, readθ⟩ := KP.ordinal_part_l (ZF.modelsKP Z) (ja_value_trans_l K properLayer)
  have same := Z.1.eq_of_same_members η θ (fun x => (sectionRead x).trans (readθ x).symm)
  have oη : M.IsOrdinal η := same.symm ▸ oθ
  have ηΩ := js_phalanx_ordinal_below_l Z background.1.1 parentTrans predecessorBound oη ηP
  obtain_dep ⟨χ, χΩ, inf, heightSize, supportSize⟩ :=
    ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z background.1.1 background.2 ηΩ supportBound
  have sourceSize := ja_cardinal_bound_by_height_l Z hw oβ properLayer sectionRead inf heightSize
  obtain_dep ⟨f, inj⟩ := js_phalanx_degree_ultrapower_size_l Z hw inf supportSize sourceSize reps limit bij
  have targetTrans : M.TransitiveSet Y := by
    intro x hx y hy
    obtain_dep ⟨D, _, Dx⟩ := bij.2 x hx
    obtain_dep ⟨v, _, _, vy⟩ := ((collapse.2 D x Dx).2.2 y).mp hy
    exact bij.1.1.output_mem_of_pairMember vy
  obtain_dep ⟨δ, od, height⟩ := KP.ordinal_part_l (ZF.modelsKP Z) targetTrans
  obtain_dep ⟨g, inclusion⟩ := ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z))
    (show M.MemberSubset δ Y from fun x hx => ((height x).mp hx).1)
  have small := ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) inclusion inj
  refine ⟨δ, od, ?_, height⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) od background.1.1 with eq | lt | gt
  · exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP Z)) Z background.1 χΩ (eq ▸ small)).elim
  · exact lt
  · obtain_dep ⟨h, start⟩ := ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (od.transitive Ω gt)
    obtain_dep ⟨_, injectOrdinalSection⟩ := small
    exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP Z)) Z background.1 χΩ
      (ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) start injectOrdinalSection)).elim

/-- CMIP 6.6 的同一活动后继所用记录。施加源、度数和模型下降读自
    同一个后继；原扩张子的拥有者是该后继的序数前项。 -/
structure Js_phalanx_applied_step_d
    (T Q E Applied Degrees D i s k c b b₀ d p κ L F degree : M.Domain) : Prop where
  successor : M.SuccessorOf s i
  predecessor : It_pred_d T k s
  owner_row : Rd_entry_d i c Q
  predecessor_row : Rd_entry_d k b Q
  applied_row : Rd_entry_d s b₀ Applied
  target_row : Rd_entry_d s d Q
  operation_row : Rd_entry_d i p E
  payload : LargeCardinal.It_payload_d p κ L F
  degree_row : Rd_entry_d s degree Degrees
  drop_iff : M.mem s D ↔ b₀ ≠ b

/-- 溢出排除模型下降。施加源和整个原前驱的载体、关系码都相同，
    供后继归纳使用同一原超幂。 -/
theoremₛ js_phalanx_successor_overflow_nondrop_l
    {ω Ω T Q E Applied Degrees D i s k c b b₀ d p κ L F degree
      P V X U O R Y S N ix maps rel q C W e : M.Domain}
    (hw : M.IsOmega ω) (background : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω Ω)
    (step : Js_phalanx_applied_step_d T Q E Applied Degrees D i s k c b b₀ d p κ L F degree)
    (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) c O R) (ownerTrans : M.TransitiveSet O)
    (predecessor : Smem_d (kp_pair_l (ZF.modelsKP Z)) b P V) (applied : Smem_d (kp_pair_l (ZF.modelsKP Z)) b₀ X U) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω O R κ L F)
    (earlier : ∀ h c X R, M.mem h s → Rd_entry_d h c Q → Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → ¬ M.mem Ω X)
    (proper : b₀ ≠ b → ∃ A a β, M.IsOrdinal a ∧ M.mem β a ∧ Ja_value_d A a P ∧ Ja_value_d A β X)
    (reps : Js_degree_representatives_d (ZF.modelsKP Z) ω κ L F X degree N)
    (limit : Di_limit_d N ix maps rel q C W)
    (collapse : Wc_graph_d C W e) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y)
    (overflow : M.mem Ω Y) : b₀ = b ∧ ¬ M.mem s D ∧ X = P ∧ U = V := by
  have ownerBound := earlier i c O R step.successor.predecessor_mem step.owner_row owner
  have predecessorBound := earlier k b P V step.predecessor.1 step.predecessor_row predecessor
  have ownerCode : ∃ code, Smem_d (kp_pair_l (ZF.modelsKP Z)) code O R := ⟨c, owner⟩
  have oL := (It_local_d.ordinals_l (ZF.modelsKP Z) ownerTrans ownerCode locality).2
  obtain_dep ⟨_, _, LO, _, _⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) ownerCode).mp locality
  have LΩ := js_phalanx_ordinal_below_l Z background.1.1 ownerTrans ownerBound oL LO
  have same : b₀ = b := by
    apply Classical.byContradiction
    intro different
    obtain_dep ⟨A, a, β, oa, βa, parent, properLayer⟩ := proper different
    obtain_dep ⟨δ, _, δΩ, height⟩ := js_phalanx_proper_successor_height_l Z hw background oa parent
      βa properLayer predecessorBound LΩ reps limit collapse bij
    have Ωδ := (height Ω).mpr ⟨overflow, background.1.1⟩
    exact KP.mem_irrefl_d (ZF.modelsKP Z) Ω (background.1.1.transitive δ δΩ Ω Ωδ)
  have appliedAsPredecessor : Smem_d (kp_pair_l (ZF.modelsKP Z)) b X U := same ▸ applied
  obtain ⟨carrier, relation⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) appliedAsPredecessor.1 predecessor.1
  exact ⟨same, fun drop => (step.drop_iff.mp drop) same, carrier, relation⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
