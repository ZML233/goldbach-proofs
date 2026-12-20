import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule.RhoMaximalBranch
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial

/-! # Neeman 定义 4.1.3

见证值、扩展器与初等嵌入都从原树的集合图中读取。对极限节点，
要求原枝上同时满足严格临界点界和 drop 条件的节点共尾。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 每个节点的见证值是其模型内的不可达基数，并限制该节点的扩展器秩。 -/
structure It_drop_witness_d (ω α Q G E Θ : M.Domain) : Prop where
  function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Θ
  domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α Θ
  inaccessible : ∀ i c X R θ, Rd_entry_d i c Q →
    Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → Rd_entry_d i θ Θ →
    Sc_inaccessible_d ω X θ
  rank_bound : ∀ i c X R θ p κ L F, Rd_entry_d i c Q →
    Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → Rd_entry_d i θ Θ →
    Rd_entry_d i p E → It_payload_d p κ L F →
    ∃ V, M.mem V X ∧ Vr_d X θ V ∧ M.mem p V
  nondecreasing : ∀ i j θᵢ θⱼ f y, It_map_d G i j f →
    Rd_entry_d i θᵢ Θ → Rd_entry_d j θⱼ Θ → Rd_entry_d θᵢ y f →
    θⱼ = y ∨ M.mem θⱼ y

/-- 若原树的一条边跨过不在两端之间的节点，见证值严格下降。 -/
noncomputable def It_drop_point_d (T G Θ β ι : M.Domain) : Prop :=
  ∀ i j θᵢ θⱼ f y, Rd_entry_d i j T →
    M.mem i ι → M.mem ι j → M.mem j β →
    ¬ (Rd_entry_d i ι T ∧ Rd_entry_d ι j T) →
    Rd_entry_d i θᵢ Θ → Rd_entry_d j θⱼ Θ →
    It_map_d G i j f → Rd_entry_d θᵢ y f → M.mem θⱼ y

/-- 在每个极限，沿实际末端入腿读出临界点，并要求满足 drop 条件的
严格临界点阶段共尾。 -/
noncomputable def It_self_justifying_d (ω α T Q G E H : M.Domain) : Prop :=
  ∃ Θ, It_drop_witness_d Z ω α Q G E Θ ∧
    ∀ β, M.mem β α → M.IsLimitOrdinal β → ∀ b, M.mem b β →
      ∃ i, M.mem i β ∧ M.mem b i ∧ Rd_entry_d i β T ∧ It_drop_point_d T G Θ β i ∧
        ∃ c X R f r κ κ', Rd_entry_d i c Q ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧
          It_map_d G i β f ∧ It_rho_floor_d H i r ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f κ κ' ∧ M.mem r κ

end YesMetaZFC.SetTheory.LargeCardinal
