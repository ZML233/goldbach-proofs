import Conjectures.YesMetaSetTheory.LevyPairOrderExists
import YesMetaZFC.Model.Forcing.Distributive.NoNewCountable

/-! # 二元 Lévy 坍缩的可数序列保持

从任意短链的并图取得可数闭性。可数分配性识别地模型中的整个函数空间
`ω → X` 在扩张中的像，并保持该空间原有的序数大小上界。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel

universe u
variable {M : Structure.{u}}

theoremₛ levy_pair_countable_distributive_l (hZFC : M.Models ZFC) {ω κ Y B R : M.Domain}
    (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ)
    (conditions : ∀ p, M.mem p B ↔ ∃ μ, M.mem μ κ ∧
      Coll_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) μ κ Y p)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    (O : Cond_order_d M B R B) : Distributive_d (M := M) B R B ω := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kp_pair_l (ZF.modelsKP hZF)
  have closed : Closed_d I B R B ω := by
    intro f hf
    obtain_dep ⟨q, hq, lower⟩ := levy_pair_chain_l hZF hZFC hw wk reg conditions order wk hf.1
      (chain_lower_l O hZF hw hf)
    exact ⟨q, hq, fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) B (eq ▸ hq), lower⟩
  exact closed_distributive_l O hZF (ZFC.dc_l I hZFC hw) hw closed

/-- 任意旧 `ω → X` 函数空间在坍缩扩张中仍是全空间，且保留给定的小序数上界。 -/
theoremₛ levy_pair_countable_power_l (hZFC : M.Models ZFC) {ω κ Y B R X S μ : M.Domain}
    (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ)
    (conditions : ∀ p, M.mem p B ↔ ∃ ν, M.mem ν κ ∧
      Coll_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ν κ Y p)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    (O : Cond_order_d M B R B) {U : M.Domain → Prop} (generic : Generic_d M B R B U)
    {b : M.Domain} (hb : U b)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) S ω X)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) S μ)
    (mk : M.mem μ κ) :
    let hZF := ZFC.models_zf_l hZFC
    let E := extension_l M hZF B R B U
    let J := kpair_interpretation_l E (extension_ext_l O hZF generic) (internal_pair_l O hZF generic)
    ∀ (e : M.Domain → E.Domain) (_ : Function.Injective e)
      (_ : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
      (_ : ∀ a s, Check_d M b a s → Qval_d M B R B U s (e a)),
      E.IsFunctionSpace J (e S) (e ω) (e X) ∧ E.mem (e μ) (e κ) ∧
        E.CardinalLessOrEqual J (e S) (e μ) := by
  dsimp only
  intro e injective full checks
  let hZF := ZFC.models_zf_l hZFC
  let E := extension_l M hZF B R B U
  have distrib := levy_pair_countable_distributive_l hZFC hw wk reg conditions order O
  have memBound : E.mem (e μ) (e κ) := (full κ (e μ)).mpr ⟨μ, mk, rfl⟩
  obtain ⟨F, hF⟩ := small
  refine ⟨fun t => ⟨?_, ?_⟩, memBound, e F,
    image_injection_l (N := E) (hEN := extension_ext_l O hZF generic)
      (hPN := internal_pair_l O hZF generic) e injective full hF⟩
  · intro ht
    obtain ⟨f, hf, rfl⟩ := (full S t).mp ht
    exact image_function_l (N := E) (hEN := extension_ext_l O hZF generic)
      (hPN := internal_pair_l O hZF generic) e injective full ((space f).mp hf)
  · intro ht
    obtain_dep ⟨f, hf, rfl⟩ := no_new_functions_l O hZF generic distrib hb e checks full ht
    exact (full S (e f)).mpr ⟨f, (space f).mpr hf, rfl⟩

end YesMetaZFC.Model.Forcing.Internal
