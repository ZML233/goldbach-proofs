import Conjectures.YesMetaSetTheory.PredicateFirstMasterCodeAmenability.MasterCodeLimitAmenability
import YesMetaZFC.SetTheory.CumulativeOmega

/-! # 真投影初段上的第一主码可顺从性

序数高度为 ω 的层中，截口是已知内部有限集的子集。较高的真投影界
排除后继宏索引，否则有限尾部压缩会给出原层内的反例单射。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 序数高度为 ω 的相对 Jensen 层允许任意谓词取迹。 -/
theoremₛ ja_omega_predicate_amenable_l (Z : M.Models ZF) {ω A β B D}
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (hB : Ja_value_d A β B)
    (mul : M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) ω ω β) :
    Ra_closed_d D B := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  obtain_dep ⟨V,rank⟩ := ZF.v_exists_l I Z (hw.isOrdinal k)
  have inV := (ja_rank_bound_l Z hw ob mul hB rank).1
  have tr := ja_value_trans_l K hB
  have cl := (ja_value_closed_l K ob hB).1
  refine ⟨cl,?_⟩
  intro W wB U cut
  have finite := ZF.v_omega_member_finite_l Z hw rank (inV W wB)
  have sub : M.MemberSubset U W := fun x xU => (cut.1 x xU).1
  exact rd_finite_mem_l Z hw cl wB (ZF.finite_subset_l I Z finite sub) (fun x xU => tr W wB x (sub x xU))

/-- 真投影界等于 ω，或者第一归约的宏索引为极限。 -/
theoremₛ Ra_r1_d.proper_index_cases_l (Z : M.Models ZF) {ω A α c C R ρ p β B Q d S}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (ρC : M.mem ρ C) :
    ρ = ω ∨ M.IsLimitOrdinal β := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let ow := hw.isOrdinal k
  obtain_dep ⟨e,empty,ew⟩ := hw.1.1
  rcases h.index.1.classify k.1 with z | ⟨γ,og,s⟩ | lim
  · exact (((ZF.ordinalMultiplication_zero_iff Z I ow z).mp h.index.2.2) e
      (ja_pr1_omega_l Z hw oa hC hρ e ew)).elim
  · obtain_dep ⟨θ,mul,add⟩ := (ZF.ordinalMultiplication_successor_iff Z I ow og s).mp h.index.2.2
    have θρ : M.mem θ ρ := (ZF.ordinalAddition_mem_iff Z I ow add).mpr
      (.inr ⟨e,ew,(ZF.ordinalAddition_zero_iff Z I empty).mpr rfl⟩)
    have bad (lt : M.IsLimitOrdinal θ) : False := by
      obtain_dep ⟨f,fC,inj⟩ := ja_tail_into_l Z hw oa hC lt ρC add
      exact hρ.no_small_injection_l Z hw oa hC hs (fun _ _ => Iff.rfl) θρ fC inj
    rcases og.classify k.1 with z | ⟨δ,od,t⟩ | lg
    · have et := (ZF.ordinalMultiplication_zero_iff Z I ow z).mp mul
      exact .inl (ZF.ordinalAddition_empty_left Z I et ω ow ρ add)
    · obtain_dep ⟨η,prod,sum⟩ := (ZF.ordinalMultiplication_successor_iff Z I ow od t).mp mul
      have oη := ZF.ordinalMultiplication_isOrdinal Z I ow od prod
      exact (bad ((ZF.ordinalAddition_isNormalOrdinalFunction Z I oη).limit_value (hw.isLimitOrdinal k) sum)).elim
    · exact (bad ((ZF.ordinalMultiplication_isNormalOrdinalFunction Z I ow ⟨e,ew⟩).limit_value lg mul)).elim
  · exact .inr lim

/-- 真投影时，第一主码对其载体的每个集合都可在载体内截取。 -/
theoremₛ Ra_r1_d.master_amenable_of_proper_l (Z : M.Models ZF) {ω A α c C R ρ p β B Q d S}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (pC : M.mem p C) (ρC : M.mem ρ C) :
    Ra_closed_d Q B := by
  obtain eq | lim := h.proper_index_cases_l Z hw oa hC hs hρ ρC
  · exact ja_omega_predicate_amenable_l Z hw h.index.1 h.level (eq ▸ h.index.2.2)
  · exact h.master_amenable_at_limit_l Z hw oa hC hs hρ acc pC lim

end YesMetaZFC.SetTheory.InnerModel
