import YesMetaZFC.SetTheory.Card.PowerBound
import YesMetaZFC.SetTheory.Card.Cantor
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph

/-! # Stacking mice，Definition 2.2 的基数条件

在同一模型中，强不可达的 γ 具有可数闭性，且 γ 是较小幂集基数的上确界。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThree
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 用 ω × η 的子集编码模型内的函数空间。强极限性把代码的基数压到 γ 以下。 -/
theoremₛ stacking_countable_power_below_l
    {ω γ η F : M.Domain} (hw : M.IsOmega ω) (above : M.mem ω γ)
    (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP Z)) γ) (ηγ : M.mem η γ)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) F ω η) :
    ∃ μ, M.mem μ γ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) F μ := by
  obtain_dep ⟨ν,νγ,inf,wν,ην⟩ := ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z strong.1.1 above above ηγ
  obtainₛ D, prod := ⟪ω × η⟫ using (kp_pair_l (ZF.modelsKP Z))
  have dν := ZF.infinite_product_l (kp_pair_l (ZF.modelsKP Z)) Z hw inf wν ην prod
  obtainₛ P, pow := ⟪𝒫(D)⟫
  have fP : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) F P :=
    ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (fun f hf => (pow f).mpr (fun p hp =>
      (prod p).mpr ((fn0_of_function_l (ZF.modelsKP Z) ((space f).mp hf)).1 p hp)))
  obtain_dep ⟨μ,μγ,pμ⟩ := ZF.strong_power_bound_l (kp_pair_l (ZF.modelsKP Z)) Z strong νγ dν pow
  obtain_dep ⟨f,ff⟩ := fP
  obtain_dep ⟨g,gg⟩ := pμ
  exact ⟨μ,μγ,ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) ff gg⟩

/-- 上界与共尾性共同给出 2^{<γ} = γ。每个 β < γ 都有一个实际的
    幂集基数 2^β 超过它，由 Cantor 定理给出严格性。 -/
theoremₛ stacking_binary_power_sup_l
    {γ : M.Domain} (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP Z)) γ) :
    (∀ α P δ, M.mem α γ → M.IsPowerSetOf P α → M.IsCardinalOf (kp_pair_l (ZF.modelsKP Z)) δ P → M.mem δ γ) ∧
    (∀ β, M.mem β γ → ∃ P δ, M.IsPowerSetOf P β ∧ M.IsCardinalOf (kp_pair_l (ZF.modelsKP Z)) δ P ∧ M.mem β δ) := by
  let kp := ZF.modelsKP Z
  constructor
  · intro α P δ αγ pow card
    obtain_dep ⟨μ,μγ,g,gg⟩ := ZF.ordinal_small_bound_l (kp_pair_l (ZF.modelsKP Z)) Z strong.1.1 (strong.2 α αγ P pow)
    obtain_dep ⟨f,ff⟩ := card.2
    have count := ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) ff.1 gg
    rcases KP.ordinal_trichotomy_l kp card.1.1 (strong.1.1.mem μγ) with same | below | above
    · exact same.symm ▸ μγ
    · exact strong.1.1.transitive μ μγ δ below
    · exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP Z)) Z card.1 above count).elim
  · intro β βγ
    obtainₛ P,pow := ⟪𝒫(β)⟫
    obtain_dep ⟨μ,μγ,count⟩ := ZF.ordinal_small_bound_l (kp_pair_l (ZF.modelsKP Z)) Z strong.1.1 (strong.2 β βγ P pow)
    obtain_dep ⟨δ,f,card,ff⟩ := ZF.bounded_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z (strong.1.1.mem μγ) count
    have eq : M.Equinumerous (kp_pair_l (ZF.modelsKP Z)) δ P := ⟨f,ff⟩
    have cantor := ZF.cardinalLess_powerSet Z (kp_pair_l (ZF.modelsKP Z)) pow
    have no : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) P β := fun back =>
      cantor.2 (ZF.equinumerous_of_cardinalLessOrEqual Z (kp_pair_l (ZF.modelsKP Z)) cantor.1 back)
    have comparison : M.mem β δ := by
      obtain_dep ⟨g,gg⟩ := eq.symm Z (kp_pair_l (ZF.modelsKP Z))
      rcases KP.ordinal_trichotomy_l kp (strong.1.1.mem βγ) card.1 with same | below | above
      · exact (no ⟨g,same.symm ▸ gg.1⟩).elim
      · exact below
      · obtainₛ h,hh := ⟪δ ↪ β⟫ using (kp_pair_l (ZF.modelsKP Z)) via ((strong.1.1.mem βγ).transitive δ above)
        exact (no (ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) gg.1 hh)).elim
    exact ⟨P,δ,pow,⟨card,eq⟩,comparison⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThree
