import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOwnerMeasure.PhalanxOwnerMeasure
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOverflow.PhalanxSuccessorNode

/-! # 原后继溢出时的所属模型正规测度

临界点等于施加前驱中的共尾数。回到同一原迭代树和同一扩张子所属模型，
以原载荷的临界点分量证明该共尾数在拥有者中可测。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 读取实际后继及其原拥有者，给出同一临界点上的正规测度。 -/
theoremₛ js_phalanx_successor_overflow_measure_l
    {ω Ω α T Q G E c₀ i s d Y S : M.Domain}
    (ωΩ : M.mem ω Ω) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω)
    (tree : It_tree_d Z ω c₀ α T Q G E) (hs : M.mem s α) (succ : M.SuccessorOf s i)
    (row : Rd_entry_d s d Q) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (ty : M.TransitiveSet Y)
    (literal : ∀ h c, Rd_entry_d h c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (earlier : ∀ h c X R, M.mem h s → Rd_entry_d h c Q → Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → ¬ M.mem Ω X)
    (powers : ∀ c P R κ L F, Rd_entry_d i c Q → Smem_d (kp_pair_l (ZF.modelsKP Z)) c P R → It_local_d (kp_pair_l (ZF.modelsKP Z)) ω P R κ L F →
      ∀ n D, M.mem n ω → M.mem D P → Ep_space_d κ n D → ∃ H, M.mem H P ∧ Source_d P D H)
    (classify : ∀ k c X R K κ, It_pred_d T k s → Rd_entry_d k c Q → Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R →
      Js_successor_source_d (ZF.modelsKP Z) X K Ω) (overflow : M.mem Ω Y) :
    ∃ k c b P R X V j p κ L F γ H U, It_pred_d T k s ∧ Rd_entry_d i c Q ∧ Rd_entry_d k b Q ∧
      It_map_d G k s j ∧ Rd_entry_d i p E ∧ It_payload_d p κ L F ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c P R ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) b X V ∧
      It_local_d (kp_pair_l (ZF.modelsKP Z)) ω P R κ L F ∧ Ea_agree_d ω κ P X ∧ It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F b d j ∧
      M.mem γ X ∧ Js_internal_cofinality_d X κ γ ∧ Js_owner_measure_d Z ω P κ L F H U := by
  obtain_dep ⟨k, c, b, P, R, X, V, j, p, κ, L, F, γ, pred, hc, hb, hj, hp, payload, mp, mx,
    loc, agree, actual, hγ, cf⟩ := js_phalanx_successor_overflow_l Z ωΩ regular tree hs succ row my ty
      literal earlier powers classify overflow
  obtain_dep ⟨P', R', K, mp', owner⟩ := (tree.sources i c hc).mem_l Z (literal i c hc)
  obtain ⟨eqP, eqR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mp'.1 mp.1
  subst P' R'
  obtain_dep ⟨H, U, measure⟩ := js_phalanx_owner_normal_measure_l Z owner loc (powers c P R κ L F hc mp loc)
  exact_pack ⟨k, c, b, P, R, X, V, j, p, κ, L, F, γ, H, U, pred, hc, hb, hj, hp, payload, mp, mx,
    loc, agree, actual, hγ, cf, measure⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
