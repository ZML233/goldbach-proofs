import Conjectures.YesMetaSetTheory.StackingKunenSourceHeight.WeakCompactTarget
import YesMetaZFC.SetTheory.Card.PowerFunction
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity

/-! # Stacking mice，Lemma 5.1 的大遗传层高度

在源对象模型内令 θ 为 2^κ 的基数后继。用实际函数空间的序数界证明
θ 的正则性和短幂闭性，同时准备沿弱紧致嵌入搬运的幂集界。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenSourceHeight
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 选取 (2^κ)⁺ 并构造相应的遗传层。每个 θ 以下的底数取
    小于 κ 的幂后仍可注入 θ 以下的同一个幂集基数。 -/
theoremₛ stacking_kunen_source_height_l {ω κ : M.Domain}
    (hw : M.IsOmega ω) (above : M.mem ω κ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) :
    ∃ θ H, Stacking_target_inputs_d (ZF.modelsKP (ZFC.models_zf_l C)) ω κ θ H ∧
      ∀ δ η F, M.mem δ κ → M.mem η θ → M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F δ η →
        ∃ μ, M.mem μ θ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F μ := by
  obtainₛ P,power := ⟪𝒫(κ)⟫
  obtain_dep ⟨μ,card⟩ := ZFC.cardinal_rep_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C P
  obtain_dep ⟨b,bb⟩ := card.2
  obtain_dep ⟨g,gg⟩ := card.2.symm (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  obtain_dep ⟨s,ss⟩ := ZF.exists_singletonInjectionToPowerSet (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) power
  have sizeκ : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ μ := ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ss gg.1
  have sizeω : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ :=
    ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (strong.1.1.transitive ω above)
  have infκ : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ := ⟨strong.1,sizeω⟩
  have infμ : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω μ := by
    obtain_dep ⟨i,ii⟩ := sizeω
    obtain_dep ⟨j,jj⟩ := sizeκ
    exact ⟨card.1,ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ii jj⟩
  obtain_dep ⟨θ,next⟩ := ZF.exists_hartogsNumber (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) μ
  have regularθ := ZFC.hartogs_regular_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C hw infμ next
  have μθ := (next.2 μ card.1.1).mpr
    (ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (fun _ h => h))
  have κθ := (next.2 κ strong.1.1).mpr sizeκ
  obtain_dep ⟨H,hH⟩ := ZF.h_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) regularθ.isCardinal
  refine ⟨θ,H,⟨⟨above,regular,strong⟩,κθ,regularθ,hH,P,μ,power,μθ,g,gg.1⟩,?_⟩
  intro δ η F δκ ηθ space
  have smallδ : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ κ :=
    ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (strong.1.1.transitive δ δκ)
  obtain_dep ⟨f,ff⟩ := (next.2 η (next.1.mem ηθ)).mp ηθ
  obtain_dep ⟨a,aa⟩ := ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ff bb.1
  obtain_dep ⟨e,ee⟩ := ZF.exists_identityBijection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ
  obtainₛ U,u := ⟪δ ⟶ P⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  obtain_dep ⟨j,jj⟩ := ZF.exists_functionSpaceTransportInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) space u ee aa
  obtain_dep ⟨t,tt⟩ := ZF.power_function_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw infκ smallδ power u
  obtain_dep ⟨i,ii⟩ := ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) jj tt
  exact ⟨μ,μθ,ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ii gg.1⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenSourceHeight
