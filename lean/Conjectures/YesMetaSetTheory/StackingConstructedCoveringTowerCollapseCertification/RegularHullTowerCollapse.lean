import Conjectures.YesMetaSetTheory.StackingConstructedCoveringTowerCollapseCertification.RegularHullTower
import Conjectures.YesMetaSetTheory.StackingRegularCoveringChainCollapseCertification.RegularCollapseFromChain

/-! # 原栈短共尾族的初等壳链与坍塌

将短共尾图的整个值域和固定参数收入同一个实际种子。链在每个指定行上提供
原 κ 截迹和真实初等性。从其中一行的原逆坍塌产生认证图，供排除等高分支。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 原短共尾族的函数图、长度及其实际值域连同栈与扩张子序列限制进入全部壳行。 -/
theoremₛ stacking_regular_covering_tower_from_family_l
    {ω γ θ T c R η mice targetStack targetE δ : M.Domain}
    (hw : M.IsOmega ω) (wγ : M.mem ω γ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) γ)
    (regθ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ) (γθ : M.mem γ θ) (hT : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ T)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c T R) (short : M.mem η γ)
    (family : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) mice η T)
    (stackT : M.mem targetStack T) (extendersT : M.mem targetE T)
    (hδ : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ ω) (δγ : M.mem δ γ)
    (countable : ∀ a U, M.mem a γ → M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U ω a →
      ∃ b, M.mem b γ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U b) :
    ∃ A B Q F, M.mem ω A ∧ M.mem γ A ∧ M.mem targetStack A ∧ M.mem targetE A ∧
      M.mem η A ∧ M.mem mice A ∧
      (∀ i m, Rd_entry_d i m mice → M.mem m A) ∧ Stacking_regular_covering_tower_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω γ c T R A B Q F := by
  let ordγ := regular.isCardinal.1
  let ordθ := regθ.isCardinal.1
  have γT := ZF.h_ordinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) regθ.isLimitOrdinal hT γθ
  have wT := (ZF.h_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hT) γ γT ω wγ
  have ηT := ZF.h_ordinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) regθ.isLimitOrdinal hT (ordθ.transitive γ γθ η short)
  have miceT := ZFC.h_function_l C hw regθ (ordθ.transitive γ γθ ω wγ) hT ηT family
  obtainₛ E, range := ⟪ranₛ(mice)⟫
  have onto : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) mice η E :=
    ⟨family.1, family.2.1, fun i hi => (family.2.2 i hi).imp fun x hx => ⟨(range x).mpr ⟨i, hx.2⟩, hx.2⟩⟩
  have sizeE := ZF.ordinal_image_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) (ordγ.mem short)
    (ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (fun _ h => h)) onto
    (fun x hx => ((range x).mp hx).imp fun i ix => ⟨family.input_mem_of_pairMember ix, ix⟩)
  obtain_dep ⟨μ, μγ, inf, etaSmall, _⟩ := ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) ordγ wγ short short
  obtain ⟨p, hp⟩ := sizeE
  obtain ⟨q, hq⟩ := etaSmall
  have emu := ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) hp hq
  obtainₛ A₀, addω := ⟪E ∪ {ω}⟫
  obtainₛ A₁, addγ := ⟪A₀ ∪ {γ}⟫
  obtainₛ A₂, addStack := ⟪A₁ ∪ {targetStack}⟫
  obtainₛ A₃, addExtenders := ⟪A₂ ∪ {targetE}⟫
  obtainₛ A₄, addLength := ⟪A₃ ∪ {η}⟫
  obtainₛ A, addRows := ⟪A₄ ∪ {mice}⟫
  have sizeA₀ := ZF.infinite_insert_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw inf emu addω
  have sizeA₁ := ZF.infinite_insert_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw inf sizeA₀ addγ
  have sizeA₂ := ZF.infinite_insert_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw inf sizeA₁ addStack
  have sizeA₃ := ZF.infinite_insert_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw inf sizeA₂ addExtenders
  have sizeA₄ := ZF.infinite_insert_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw inf sizeA₃ addLength
  have sizeA := ZF.infinite_insert_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw inf sizeA₄ addRows
  have eSub : M.MemberSubset E T := fun x hx => ((range x).mp hx).elim fun _ edge => family.output_mem_of_pairMember edge
  have subA₀ : M.MemberSubset A₀ T := fun x hx => ((addω x).mp hx).elim (eSub x) (fun eq => eq.symm ▸ wT)
  have subA₁ : M.MemberSubset A₁ T := fun x hx => ((addγ x).mp hx).elim (subA₀ x) (fun eq => eq.symm ▸ γT)
  have subA₂ : M.MemberSubset A₂ T := fun x hx => ((addStack x).mp hx).elim (subA₁ x) (fun eq => eq.symm ▸ stackT)
  have subA₃ : M.MemberSubset A₃ T := fun x hx => ((addExtenders x).mp hx).elim (subA₂ x) (fun eq => eq.symm ▸ extendersT)
  have subA₄ : M.MemberSubset A₄ T := fun x hx => ((addLength x).mp hx).elim (subA₃ x) (fun eq => eq.symm ▸ ηT)
  have subA : M.MemberSubset A T := fun x hx => ((addRows x).mp hx).elim (subA₄ x) (fun eq => eq.symm ▸ miceT)
  obtain_dep ⟨B, Q, F, tower⟩ := stacking_regular_covering_tower_l C hw wγ regular regθ γθ hT
    model subA μγ sizeA hδ δγ countable
  have include₄ : M.MemberSubset A₄ A := fun x hx => (addRows x).mpr (.inl hx)
  have include₃ : M.MemberSubset A₃ A := fun x hx => include₄ x ((addLength x).mpr (.inl hx))
  have include₂ : M.MemberSubset A₂ A := fun x hx => include₃ x ((addExtenders x).mpr (.inl hx))
  have include₁ : M.MemberSubset A₁ A := fun x hx => include₂ x ((addStack x).mpr (.inl hx))
  have include₀ : M.MemberSubset A₀ A := fun x hx => include₁ x ((addγ x).mpr (.inl hx))
  exact ⟨A, B, Q, F, include₀ ω ((addω ω).mpr (.inr rfl)), include₁ γ ((addγ γ).mpr (.inr rfl)),
    include₂ targetStack ((addStack targetStack).mpr (.inr rfl)),
    include₃ targetE ((addExtenders targetE).mpr (.inr rfl)),
    include₄ η ((addLength η).mpr (.inr rfl)), (addRows mice).mpr (.inr rfl),
    fun i m edge => include₀ m ((addω m).mpr (.inl ((range m).mpr ⟨i, edge⟩))), tower⟩

/-- 原连续链的一行经原逆坍塌给出折叠栈和可供 §3.4 使用的同一认证算子。 -/
theoremₛ stacking_regular_covering_tower_collapse_l
    {ω γ θ T c R A₀ B Q F stage X targetStack targetE : M.Domain}
    (Cwf : WellFounded M.mem) (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ)
    (γθ : M.mem γ θ) (hT : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ T) (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c T R)
    (wγ : M.mem ω γ) (tower : Stacking_regular_covering_tower_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω γ c T R A₀ B Q F)
    (wA : M.mem ω A₀) (γA : M.mem γ A₀) (stackA : M.mem targetStack A₀) (eA : M.mem targetE A₀)
    (atStage : Rd_entry_d stage X F)
    (index : (∃ i, M.SuccessorOf stage i) ∨ (∃ ν, M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ν stage ∧ M.mem ω ν))
    (trTargetStack : M.TransitiveSet targetStack) (γStack : M.mem γ targetStack)
    (smallE : ∃ S, M.TransitiveSet S ∧ M.mem targetE S ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) S γ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) γ)
    (powers : ∀ a U, M.mem a γ → M.IsPowerSetOf U a → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U γ)
    (countable : ∀ η U, M.mem η γ → M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U ω η →
      ∃ μ, M.mem μ γ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U μ)
    (largeTarget : ∃ U μ, M.IsPowerSetOf U γ ∧ M.mem μ θ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U μ) :
    ∃ κ P f k p Rp Stack E lam G D U, M.mem κ γ ∧
      (∀ a, M.mem a κ ↔ M.mem a γ ∧ M.mem a X) ∧ M.TransitiveSet P ∧ Mc_iso_d X P f ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) p P Rp ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω p c P T k ∧
      (∀ x a, Rd_entry_d a x k ↔ Rd_entry_d x a f) ∧
      Rd_entry_d κ γ k ∧ (∀ a, M.mem a κ → Rd_entry_d a a k) ∧
      Rd_entry_d Stack targetStack k ∧ Rd_entry_d E targetE k ∧
      M.IsOrdinal lam ∧ Ra_height_d lam Stack ∧ M.mem lam γ ∧
      Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ lam Stack E G ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G D U ∧
      (∀ x, M.mem x D ↔ M.mem x Stack ∧ M.MemberSubset x κ) ∧ M.IsPowerSetOf U lam ∧
      ∀ x z, Rd_entry_d x z G ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
        ∃ y, Rd_entry_d x y k ∧ ∀ a, M.mem a z ↔ M.mem a y ∧ M.mem a lam := by
  obtain_dep ⟨d, S, μ, κ, sub, elem, includes, μγ, small, κγ, cap⟩ := tower.stages stage X atStage
  have wκ := (cap ω).mpr ⟨wγ, includes ω wA⟩
  obtain_dep ⟨P, f, k, p, Rp, Stack, E, lam, G, D, U, result⟩ :=
    stacking_regular_collapse_from_chain_l C Cwf hw lim γθ hT dst sub elem (includes γ γA)
      κγ wκ cap tower.function tower.increasing atStage tower.continuous tower.closedSuccessor index
      ⟨μ, μγ, small⟩ (includes targetStack stackA) trTargetStack γStack (includes targetE eA) smallE
      regular powers countable largeTarget
  exact ⟨κ, P, f, k, p, Rp, Stack, E, lam, G, D, U, κγ, cap, result⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
