import Conjectures.YesMetaSetTheory.StackingRegularCoveringChainCollapseCertification.RegularCollapseFromHull
import Conjectures.YesMetaSetTheory.StackingRegularCoveringChainCollapseCertification.RegularHullChainClosure

/-! # Stacking 定理 3.4 在原壳链上的坍塌认证 -/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 对原连续初等壳链中属于 `E₀` 的阶段，从同一链行推出可数闭性，
    再由该壳的逆坍塌构造折叠栈与认证算子。 -/
theoremₛ stacking_regular_collapse_from_chain_l
    {ω θ T X γ κ targetStack targetE c R d S family levels stage : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ)
    (γθ : M.mem γ θ) (hT : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ T)
    (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c T R) (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c d T R X S) (elem : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω c d)
    (γX : M.mem γ X) (moved : M.mem κ γ) (wκ : M.mem ω κ)
    (cap : ∀ a, M.mem a κ ↔ M.mem a γ ∧ M.mem a X)
    (chain : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) family γ levels)
    (mono : Cc_increasing_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) family) (atStage : Rd_entry_d stage X family)
    (continuous : ∀ i A, Rd_entry_d i A family → M.IsLimitOrdinal i →
      ∀ x, M.mem x A ↔ ∃ j B, M.mem j i ∧ Rd_entry_d j B family ∧ M.mem x B)
    (closedSuccessor : ∀ i j B, M.SuccessorOf j i → Rd_entry_d j B family →
      ∀ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) g ω B → M.mem g B)
    (index : (∃ i, M.SuccessorOf stage i) ∨ (∃ ν, M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ν stage ∧ M.mem ω ν))
    (smallX : ∃ μ, M.mem μ γ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) X μ)
    (stackX : M.mem targetStack X) (trTargetStack : M.TransitiveSet targetStack)
    (γStack : M.mem γ targetStack) (eX : M.mem targetE X)
    (smallE : ∃ Q, M.TransitiveSet Q ∧ M.mem targetE Q ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Q γ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) γ)
    (powers : ∀ α U, M.mem α γ → M.IsPowerSetOf U α → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U γ)
    (countable : ∀ η W, M.mem η γ → M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) W ω η →
      ∃ μ, M.mem μ γ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) W μ)
    (largeTarget : ∃ U μ, M.IsPowerSetOf U γ ∧ M.mem μ θ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U μ) :
    ∃ P f k p Rp Stack E lam F D U, M.TransitiveSet P ∧ Mc_iso_d X P f ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) p P Rp ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω p c P T k ∧
      (∀ x a, Rd_entry_d a x k ↔ Rd_entry_d x a f) ∧
      Rd_entry_d κ γ k ∧ (∀ a, M.mem a κ → Rd_entry_d a a k) ∧
      Rd_entry_d Stack targetStack k ∧ Rd_entry_d E targetE k ∧
      M.IsOrdinal lam ∧ Ra_height_d lam Stack ∧ M.mem lam γ ∧
      Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ lam Stack E F ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F D U ∧
      (∀ x, M.mem x D ↔ M.mem x Stack ∧ M.MemberSubset x κ) ∧ M.IsPowerSetOf U lam ∧
      ∀ x z, Rd_entry_d x z F ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
        ∃ y, Rd_entry_d x y k ∧ ∀ a, M.mem a z ↔ M.mem a y ∧ M.mem a lam := by
  have closedX : ∀ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) g ω X → M.mem g X :=
    stacking_hull_chain_omega_closed_l C regular.isCardinal.1 chain mono atStage
      continuous closedSuccessor index
  exact stacking_regular_collapse_from_hull_l C wf hw lim γθ hT dst sub elem γX moved
    wκ cap closedX smallX stackX trTargetStack γStack eX smallE regular powers countable largeTarget

end YesMetaZFC.SetTheory.InnerModel.Stacking
