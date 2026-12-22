import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.FunctionSpaceConstruction
import YesMetaZFC.SetTheory.HereditaryFunction
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChainStep

/-! # Stacking §3.4 的可数序列扩壳

在正则且可数闭的 κ 以下，将旧壳、它的全部内部 ω 序列和其 κ 截迹的严格上界
同时加入一个实际小初等壳。上界的所有前驱也进入新壳，供连续链产生序数截迹。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule stacking_regular_hull_fn := Formula.satisfies_isFunctionFromTo_iff

set_predicate Stacking_omega_closed_d / stacking_omega_closed_m (ω X) in M using I :=
  ⟪∀ f, stacking_regular_hull_fn(f, ω, X) → f ∈ X⟫

set_predicate Stacking_regular_hull_trace_down_d / stacking_regular_hull_trace_down_m (κ X Y) in M :=
  ⟪∀ a ∈ X, a ∈ κ → a ⊆ Y⟫

set_predicate Stacking_regular_hull_extension_d / stacking_regular_hull_extension_m (ω κ X Y) in M using I :=
  ⟪Mc_growth_d(κ, X, Y) ∧ X ∈ Y ∧ Stacking_regular_hull_trace_down_d(κ, X, Y) ∧
    (∀ f, stacking_regular_hull_fn(f, ω, X) → f ∈ Y)⟫

end YesMetaZFC.SetTheory.InnerModel.Stacking

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

private theoremₛ stacking_relative_size_trans_l {A B D : M.Domain}
    (left : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) A B) (right : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) B D) :
    M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) A D := by
  obtain ⟨f, hf⟩ := left
  obtain ⟨g, hg⟩ := right
  exact ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) hf hg

/-- 原可数闭基数条件直接限制 ω 序列数。新壳还能读回旧壳实际集合与更高的 κ 点。 -/
theoremₛ stacking_regular_hull_successor_l
    {ω κ θ T c R X μ : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ)
    (regθ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ) (κθ : M.mem κ θ) (hT : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ T)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c T R) (subX : M.MemberSubset X T)
    (hμ : M.mem μ κ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) X μ)
    (countable : ∀ a U, M.mem a κ → M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U ω a →
      ∃ b, M.mem b κ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U b) :
    ∃ Y d S ν, Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c d T R Y S ∧ Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω c d ∧ M.mem ν κ ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Y ν ∧ Stacking_regular_hull_extension_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ X Y := by
  let ordκ := regular.isCardinal.1
  let ordθ := regθ.isCardinal.1
  have wθ := ordθ.transitive κ κθ ω wκ
  have wT := ZF.h_ordinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) regθ.isLimitOrdinal hT wθ
  have xT := ZFC.h_small_closed_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C hw regθ wθ hT subX (ordθ.transitive κ κθ μ hμ) small
  obtainₛ U, space := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  obtainₛ V, larger := ⟪ω ⟶ μ⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  obtainₛ id, ident := ⟪idₛ(ω)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  have sizeUV : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U V := by
    obtain ⟨inj, injSpec⟩ := small
    exact ZF.exists_functionSpaceTransportInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) space larger ident injSpec
  obtain_dep ⟨q, qκ, vq⟩ := countable μ V hμ larger
  have sizeU := stacking_relative_size_trans_l C sizeUV vq
  have subU : M.MemberSubset U T := by
    intro f hf
    have function := (space f).mp hf
    exact ZFC.h_function_l C hw regθ wθ hT wT ⟨function.1, function.2.1,
      fun n hn => (function.2.2 n hn).imp fun y hy => ⟨subX y hy.1, hy.2⟩⟩
  obtainₛ trace, describe := ⟪a ∈ X | a ∈ κ⟫
  have sizeTrace := stacking_relative_size_trans_l C
    (ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (fun a ha => ((describe a).mp ha).1)) small
  obtain_dep ⟨a, aκ, upper⟩ := (ZF.small_subset_bounded_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) regular
    (fun v hv => ((describe v).mp hv).2) hμ sizeTrace).exists_bound
  obtain_dep ⟨β, bκ, aβ⟩ := regular.isLimitOrdinal.2.2 a aκ
  have strict {v : M.Domain} (vx : M.mem v X) (vκ : M.mem v κ) : M.mem v β :=
    (upper v ((describe v).mpr ⟨vx, vκ⟩)).elim (fun eq => eq.symm ▸ aβ)
      (fun va => (ordκ.mem bκ).transitive a aβ v va)
  have bT := ZF.h_ordinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) regθ.isLimitOrdinal hT (ordθ.transitive κ κθ β bκ)
  have subβ : M.MemberSubset β T := (ZF.h_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hT) β bT
  obtain_dep ⟨s, sκ, _, μs, qs⟩ := ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) ordκ wκ hμ qκ
  obtain_dep ⟨ν, νκ, inf, sν, bν⟩ := ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) ordκ wκ sκ bκ
  obtainₛ D, join := ⟪X ∪ U⟫
  have sizeD := ZF.infinite_union_two_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) (κ := ν) hw inf
    (stacking_relative_size_trans_l C small (stacking_relative_size_trans_l C μs sν))
    (stacking_relative_size_trans_l C sizeU (stacking_relative_size_trans_l C qs sν)) join
  obtainₛ E, withTrace := ⟪D ∪ β⟫
  have sizeE := ZF.infinite_union_two_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw inf sizeD bν withTrace
  obtainₛ A, old := ⟪E ∪ {X}⟫
  obtainₛ B, new := ⟪A ∪ {β}⟫
  have sizeB := ZF.infinite_insert_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw inf (ZF.infinite_insert_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw inf sizeE old) new
  have subB : M.MemberSubset B T := by
    intro v hv
    rcases (new v).mp hv with vA | rfl
    · rcases (old v).mp vA with vE | rfl
      · exact ((withTrace v).mp vE).elim (fun vd => ((join v).mp vd).elim (subX v) (subU v)) (subβ v)
      · exact xT
    · exact bT
  obtain_dep ⟨Y, d, S, subY, includeB, sizeY, elem⟩ := selem_hull_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C hw inf model subB sizeB
  have includeE : M.MemberSubset E Y := fun v hv =>
    includeB v ((new v).mpr (.inl ((old v).mpr (.inl hv))))
  have oldMem : M.mem X Y := includeB X ((new X).mpr (.inl ((old X).mpr (.inr rfl))))
  have point : M.mem β Y := includeB β ((new β).mpr (.inr rfl))
  refine ⟨Y, d, S, ν, subY, elem, νκ, sizeY, ⟨?_, β, bκ, point, fun _ vx vk => strict vx vk⟩,
    oldMem, ?_, ?_⟩
  · exact fun v hv => includeE v ((withTrace v).mpr (.inl ((join v).mpr (.inl hv))))
  · exact fun a ax ak v va => includeE v ((withTrace v).mpr (.inr ((ordκ.mem bκ).transitive a (strict ax ak) v va)))
  · exact fun f hf => includeE f ((withTrace f).mpr (.inl ((join f).mpr (.inr ((space f).mpr hf)))))

end YesMetaZFC.SetTheory.InnerModel.Stacking
