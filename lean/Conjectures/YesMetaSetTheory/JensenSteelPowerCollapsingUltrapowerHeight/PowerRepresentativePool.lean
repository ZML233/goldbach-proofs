import YesMetaZFC.SetTheory.LargeCardinal.Extender.Trace
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchVectorCardinal
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable

/-! # 幂集后继高度下的有界超幂代表

把所有有限幂的定义域放入同一个有限列空间。每个局部函数由幂集值函数
编码，补全时保留一个与真实值域不交的默认值。这个计数适用于
`Ω = (2^θ)^+` 且有限幂的字母表大小不超过 `θ` 的背景选取。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Js_bounded_function_d / js_bounded_function_m (ω μ b f) in M :=
  ⟪∃ n ∈ ω, ∃ D, Ep_space_d(μ, n, D) ∧ Fn0_d(D, b, f)⟫

/-- 在实际源载体中收集全部有限幂到 `b` 的函数。即使 `b` 的大小超过
    `θ`，代表池也有 `2^θ` 的大小界。 -/
theoremₛ js_power_representative_pool_l
    {ω μ K X R μ' L γ Ω θ P χ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (limit : M.IsLimitOrdinal Ω)
    (har : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP Z)) Ω χ)
    (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω θ) (pow : M.IsPowerSetOf P θ)
    (card : M.IsCardinalOf (kp_pair_l (ZF.modelsKP Z)) χ P) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) μ θ)
    (μ'Ω : M.mem μ' Ω) (supports : M.MemberSubset L μ') (γΩ : M.mem γ Ω) :
    ∀ b, M.mem b γ → ∃ G, M.mem χ Ω ∧ M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω χ ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) L χ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) G χ ∧
      ∀ n D f, M.mem n ω → Ep_space_d μ n D → M.mem f X →
        Fn0_d D b f → M.mem f G := by
  have χΩ := (har.2 χ card.1.1).mpr
    (ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (fun _ h => h))
  obtain ⟨j, intoPower⟩ := ZF.exists_singletonInjectionToPowerSet Z (kp_pair_l (ZF.modelsKP Z)) pow
  obtain ⟨k, toCardinal⟩ := card.2.symm Z (kp_pair_l (ZF.modelsKP Z))
  obtain ⟨i, fromOmega⟩ := inf.2
  obtain ⟨l, intoCardinal⟩ := ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) intoPower toCardinal.1
  have chiInf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω χ :=
    ⟨card.1, ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) fromOmega intoCardinal⟩
  obtain ⟨e, ordinalBound⟩ := (har.2 μ' (har.1.mem μ'Ω)).mp μ'Ω
  obtainₛ d, inclusion := ⟪L ↪ μ'⟫ using (kp_pair_l (ZF.modelsKP Z)) via supports
  have supportBound := ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) inclusion ordinalBound
  have letters := source.finite_l (ZF.modelsKP Z)
  have finiteBound := ZF.fseq_bound_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega inf small letters
  intro b bγ
  obtainₛ G, graph := ⟪f ∈ X | Js_bounded_function_d(ω, μ, b, f)⟫
  have domain : ∀ f, M.mem f G → ∃ D, M.MemberSubset D K ∧ Fn0_d D b f := by
    intro f hf
    obtain ⟨_, n, hn, D, space, fn⟩ := (graph f).mp hf
    have sub : M.MemberSubset D K := fun s hs =>
      (letters s).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) ((space s).mp hs)⟩
    exact ⟨D, sub, fn⟩
  have bΩ := har.1.transitive γ γΩ b bγ
  have poolBound := it_partial_function_size_l Z source.omega bΩ limit inf pow card har
    finiteBound domain
  exact ⟨G, χΩ, chiInf, supportBound, poolBound, fun n D f hn space hf fn =>
    (graph f).mpr ⟨hf, n, hn, D, space, fn⟩⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
