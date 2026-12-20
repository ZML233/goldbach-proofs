import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Value
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.Card.OrdinalImage

/-! # 小源超幂的高度界

Jensen–Steel Claim 5.12 的低高度分支所需的代表计数。有限支撑和实际源内
代表构成小集合，坍塌图将这些代表满射到整个目标。对象理论只用 ZF。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Js_carrier_rep_value_d / js_carrier_rep_value_m (q e Y u y) in M :=
  ⟪y ∈ Y ∧ ∃ a f, kpair0_sat_l(u, a, f) ∧ Ep_value_d(q, e, a, f, y)⟫

/-- 由原超幂的商及其坍塌双射数出目标载体。全部有效代表都从同一个
    有限列空间与源载体的积中取得。 -/
theoremₛ js_ultrapower_carrier_size_l
    {ω μ L X R F J O B A p maps rel q C W e Y χ : M.Domain}
    (hw : M.IsOmega ω) (family : Em_source_d ω μ L X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X R F J O B A p maps rel)
    (limit : Di_limit_d A p maps rel q C W)
    (bijection : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y)
    (infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω χ)
    (supports : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) L χ) (source : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) X χ) :
    M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) Y χ := by
  obtain ⟨S, finite⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw L
  have smallSupports := ZF.fseq_bound_l (kp_pair_l (ZF.modelsKP Z)) Z hw infinite supports finite
  obtainₛ P, product := ⟪S × X⟫ using (kp_pair_l (ZF.modelsKP Z))
  have smallProduct := ZF.infinite_product_l (kp_pair_l (ZF.modelsKP Z)) Z hw infinite smallSupports source product
  obtainₛ Q, read := ⟪u ∈ P | ∃ y ∈ Y, Js_carrier_rep_value_d(q, e, Y, u, y)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ h, fn, graph := ⟪u ∈ Q ↦ y ∈ Y | Js_carrier_rep_value_d(q, e, Y, u, y)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro u hu
    obtain ⟨_, y, _, value⟩ := (read u).mp hu
    exact ⟨y, value⟩
  case unique =>
    intro u _ y z hy hz
    obtain ⟨_, a₁, f₁, left, hy⟩ := hy
    obtain ⟨_, a₂, f₂, right, hz⟩ := hz
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M left right
    exact Ep_value_d.unique_l Z family system limit (fn0_of_function_l (ZF.modelsKP Z) bijection.1.1) hy hz
  case bound => exact fun _ _ _ value => value.1
  have onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) h Q Y := by
    intro y hy
    obtain ⟨E, hE, Ey⟩ := bijection.2 y hy
    obtain ⟨n, a, D, f, hn, _, ha, _, hf, _, repr⟩ := ep_repr_surjective_l Z family system limit hE
    obtain ⟨u, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total a f
    have inProduct := (product u).mpr ⟨a, (finite a).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) ha⟩, f, hf, pair⟩
    have value : Js_carrier_rep_value_d q e Y u y := ⟨hy, a, f, pair, E, repr, Ey⟩
    have inDomain := (read u).mpr ⟨inProduct, y, hy, value⟩
    exact ⟨u, inDomain, (graph u y).mpr ⟨inDomain, value⟩⟩
  obtainₛ g, inclusion := ⟪Q ↪ P⟫ using (kp_pair_l (ZF.modelsKP Z)) via (fun u hu => ((read u).mp hu).1)
  obtain ⟨h, injection⟩ := smallProduct
  exact ZF.ordinal_image_bound_l (kp_pair_l (ZF.modelsKP Z)) Z infinite.1.1 (ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) inclusion injection) fn onto

/-- 当源载体和支撑均小于背景基数时，实际坍塌超幂的序数高度严格小于该基数。 -/
theoremₛ js_ultrapower_low_height_l
    {ω μ L X R F c d Y S j Ω χ : M.Domain}
    (hw : M.IsOmega ω) (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d j) (family : Em_source_d ω μ L X F)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (χΩ : M.mem χ Ω) (infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω χ)
    (supports : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) L χ) (source : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) X χ) :
    ∃ height, M.IsOrdinal height ∧ M.mem height Ω ∧
      ∀ a, M.mem a height ↔ M.mem a Y ∧ M.IsOrdinal a := by
  obtain ⟨height, ord, read⟩ := KP.ordinal_part_l (ZF.modelsKP Z) (actual.transitive_l Z targetCode.1)
  obtain ⟨X', R', Y', S', J, O, B, A, p, maps, rel, q, b, C, W, i, e,
    codeX, codeY, system, limit, model, collapse, bijection, he, hi, constants, hj, comp⟩ := actual
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) codeX.1 sourceCode.1
  obtain ⟨carrierEq, relationEq⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) codeY.1 targetCode.1
  subst Y'
  subst S'
  obtain ⟨f, injection⟩ := js_ultrapower_carrier_size_l Z hw family system limit bijection
    infinite supports source
  obtainₛ g, inclusion := ⟪height ↪ Y⟫ using (kp_pair_l (ZF.modelsKP Z)) via (fun a ha => ((read a).mp ha).1)
  have small := ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) inclusion injection
  refine ⟨height, ord, ?_, read⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ord card.1 with eq | lt | gt
  · exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP Z)) Z card χΩ (eq ▸ small)).elim
  · exact lt
  · obtainₛ k, restrict := ⟪Ω ↪ height⟫ using (kp_pair_l (ZF.modelsKP Z)) via (ord.transitive Ω gt)
    obtain ⟨t, graph⟩ := small
    exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP Z)) Z card χΩ (ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) restrict graph)).elim

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
