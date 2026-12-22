import Conjectures.YesMetaSetTheory.StackingCollapsedStackCofinality.RegularCollapseCofinality
import Conjectures.YesMetaSetTheory.StackingConstructedCoveringTowerCollapseCertification.RegularHullTowerCollapse

/-! # Stacking 定理 3.4 的同一折叠栈认证与共尾数

在连续壳链的一个指定阶段，认证算子与拉回的栈共尾图来自同一个逆坍塌。
因此后续证明可对同一实际序数高度同时调用坍塌认证和背景共尾数。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 原短共尾族、栈和扩张子序列放在初始种子中。在 `E₀` 行同时产生折叠
    栈的认证和由原族拉回的同长背景共尾见证。 -/
theoremₛ stacking_regular_covering_tower_collapse_cofinality_l
    {ω γ θ T c R A₀ B Q towerGraph stage X targetStack targetE η δ rows heights : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ)
    (γθ : M.mem γ θ) (hT : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ T) (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c T R)
    (wγ : M.mem ω γ) (tower : Stacking_regular_covering_tower_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω γ c T R A₀ B Q towerGraph)
    (wA : M.mem ω A₀) (γA : M.mem γ A₀) (stackA : M.mem targetStack A₀) (eA : M.mem targetE A₀)
    (ηA : M.mem η A₀) (rowsA : M.mem rows A₀) (short : M.mem η γ)
    (atStage : Rd_entry_d stage X towerGraph)
    (index : (∃ i, M.SuccessorOf stage i) ∨ (∃ ν, M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ν stage ∧ M.mem ω ν))
    (trTargetStack : M.TransitiveSet targetStack) (γStack : M.mem γ targetStack)
    (targetHeight : Ra_height_d δ targetStack) (cf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) η δ)
    (family : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) rows η T) (cofinal : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) heights η δ)
    (row : ∀ i A, Rd_entry_d i A rows → M.TransitiveSet A ∧
      ∀ a, Rd_entry_d i a heights → Ra_height_d a A)
    (smallE : ∃ S, M.TransitiveSet S ∧ M.mem targetE S ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) S γ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) γ)
    (powers : ∀ a U, M.mem a γ → M.IsPowerSetOf U a → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U γ)
    (countable : ∀ a U, M.mem a γ → M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U ω a →
      ∃ b, M.mem b γ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U b)
    (largeTarget : ∃ U μ, M.IsPowerSetOf U γ ∧ M.mem μ θ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U μ) :
    ∃ κ P f k p Rp Stack E lam certGraph F G, M.mem κ γ ∧
      (∀ a, M.mem a κ ↔ M.mem a γ ∧ M.mem a X) ∧ M.TransitiveSet P ∧ Mc_iso_d X P f ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) p P Rp ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω p c P T k ∧
      (∀ x a, Rd_entry_d a x k ↔ Rd_entry_d x a f) ∧
      Rd_entry_d κ γ k ∧ (∀ a, M.mem a κ → Rd_entry_d a a k) ∧
      Rd_entry_d Stack targetStack k ∧ Rd_entry_d E targetE k ∧
      M.IsOrdinal lam ∧ Ra_height_d lam Stack ∧ M.mem lam γ ∧
      Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ lam Stack E certGraph ∧
      (∀ x z, Rd_entry_d x z certGraph ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
        ∃ y, Rd_entry_d x y k ∧ ∀ a, M.mem a z ↔ M.mem a y ∧ M.mem a lam) ∧
      Rd_entry_d F rows k ∧ M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F η ∧
      (∀ i A, Rd_entry_d i A F ↔ ∃ D, Rd_entry_d i D rows ∧ Rd_entry_d A D k) ∧
      (∀ i a, Rd_entry_d i a G ↔ M.mem i η ∧ ∃ A, Rd_entry_d i A F ∧ Ra_height_d a A) ∧
      M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G η lam ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) η lam := by
  obtain_dep ⟨_, _, _, _, _, _, includes, _, _, _, _⟩ := tower.stages stage X atStage
  obtain_dep ⟨κ, P, f, k, p, Rp, Stack, E, lam, certGraph, _, _, κγ, cap, trP, collapse,
    src, map, reverse, κγEdge, fixed, stackEdge, eEdge, olam, stackHeight, lamγ, cert, _, _, _, certRead⟩ :=
    stacking_regular_covering_tower_collapse_l C wf hw lim γθ hT dst wγ tower wA γA stackA eA
      atStage index trTargetStack γStack smallE regular powers countable largeTarget
  have ηκ := (cap η).mpr ⟨short, includes η ηA⟩
  have seq : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) rows η := ⟨cf.isCardinal.1, family.1, family.2.1⟩
  obtain_dep ⟨F, G, fRows, fSeq, fRead, gRead, gCofinal, lamCf⟩ :=
    stacking_regular_collapse_cofinality_l C hw trP (ZF.h_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hT) src dst map
      collapse reverse (regular.isCardinal.1.mem κγ) ηκ fixed stackEdge olam stackHeight
      targetHeight cf (includes rows rowsA) seq cofinal row
  exact_pack ⟨κ, P, f, k, p, Rp, Stack, E, lam, certGraph, F, G, κγ, cap, trP, collapse, src, map,
    reverse, κγEdge, fixed, stackEdge, eEdge, olam, stackHeight, lamγ, cert, certRead, fRows, fSeq,
    fRead, gRead, gCofinal, lamCf⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
