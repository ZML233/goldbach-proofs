import Conjectures.YesMetaSetTheory.StackingConstructedCoveringTowerCollapseCertification.RegularHullSuccessor
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChain

/-! # 实际小初等壳的连续递归

在同一幂集上收集扩壳的选择图，再调用内部连续递归。空低迹使测度壳的
已有阶段不变量适用于本链。内层用普通扩壳，外层要求选出的后继壳可数闭。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule stacking_hull_same := Formula.satisfies_extensionalEq_iff_eq

private set_predicate Stacking_regular_hull_operation_d / stacking_regular_hull_operation_m
    (ω κ c T R e B tag X Y) in M using I :=
  ⟪(Mc_hull_d(ω, κ, c, T, R, e, B, X) ∧ Mc_hull_d(ω, κ, c, T, R, e, B, Y) ∧
    Stacking_regular_hull_extension_d(ω, κ, X, Y) ∧ (∀ a ∈ tag,
      Stacking_omega_closed_d(ω, Y) ∧ Stacking_regular_hull_trace_down_d(κ, Y, Y))) ∨
    (¬ Mc_hull_d(ω, κ, c, T, R, e, B, X) ∧ stacking_hull_same(Y, B))⟫

/-- 连续表按原条件增加后继。每一行带严格大小界、全内部初等性及真实基点包含性。 -/
structure Stacking_regular_hull_chain_d (ω κ c T R e B tag Q F : M.Domain) : Prop where
  power : M.IsPowerSetOf Q T
  function : M.IsSetFunctionFromTo I F κ Q
  first : ∀ o, (∀ x, ¬ M.mem x o) → M.mem o κ → Rd_entry_d o B F
  stages : ∀ i X, Rd_entry_d i X F → Mc_hull_d I ω κ c T R e B X
  increasing : Cc_increasing_d I F
  continuous : ∀ i X, Rd_entry_d i X F → M.IsLimitOrdinal i →
    ∀ x, M.mem x X ↔ ∃ j A, M.mem j i ∧ Rd_entry_d j A F ∧ M.mem x A
  step : ∀ i j X Y, M.SuccessorOf j i → Rd_entry_d i X F → Rd_entry_d j Y F →
    Stacking_regular_hull_extension_d I ω κ X Y ∧
      (∀ a, M.mem a tag → Stacking_omega_closed_d I ω Y ∧ Stacking_regular_hull_trace_down_d κ Y Y)

end YesMetaZFC.SetTheory.InnerModel.Stacking

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 空低迹的阶段证据由实际初等结构、小注入和同一基点包含关系组成。 -/
theoremₛ stacking_regular_hull_state_l {ω κ c T R e B X d S μ : M.Domain}
    (empty : ∀ x, ¬ M.mem x e) (seed : M.MemberSubset B X)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c d T R X S) (elem : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω c d)
    (μκ : M.mem μ κ) (size : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) X μ) : Mc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ c T R e B X :=
  ⟨seed, d, S, μ, sub, elem, μκ, size,
    fun x => ⟨fun hx => (empty x hx.2).elim, fun hx => (empty x hx.2).elim⟩⟩

/-- 从每个实际好壳的扩展构造内部选择图与全部 κ 行。阶段不变量在模型内归纳。 -/
theoremₛ stacking_regular_hull_chain_l {ω κ c T R e B tag : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c T R) (base : Mc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ c T R e B B)
    (produce : ∀ X, Mc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ c T R e B X →
      ∃ Y, Mc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ c T R e B Y ∧ Stacking_regular_hull_extension_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ X Y ∧
        ∀ a, M.mem a tag → Stacking_omega_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω Y ∧ Stacking_regular_hull_trace_down_d κ Y Y) :
    ∃ Q F, Stacking_regular_hull_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ c T R e B tag Q F := by
  classical
  let φ : BinarySchema 8 := {
    code := closedₛ stacking_regular_hull_operation_m (𝒞 := kpair_convention_l)
      (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ₀ : Env M 0 := ⟨Fin.elim0, fun _ => T⟩
  let ρ := (((((((ρ₀.push ω).push κ).push c).push T).push R).push e).push B).push tag
  have sat X Y : φ.denote ρ X Y ↔ Stacking_regular_hull_operation_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ c T R e B tag X Y :=
    readₛ stacking_regular_hull_operation_sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C).1 ..
  obtainₛ Q, power := ⟪𝒫(T)⟫
  have into X (state : Mc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ c T R e B X) : M.mem X Q := by
    obtain_dep ⟨_, d, S, μ, sub, _, _, _, _⟩ := state
    exact (power X).mpr sub.subset
  obtain_dep ⟨P, fp, choose⟩ := ZFC.uniformize_formula_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C φ ρ (X := Q) (Y := Q) (by
    intro X _
    by_cases state : Mc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ c T R e B X
    · obtain_dep ⟨Y, good, extension, closed⟩ := produce X state
      exact ⟨Y, into Y good, (sat X Y).mpr (.inl ⟨state, good, extension, closed⟩)⟩
    · exact ⟨B, into B base, (sat X B).mpr (.inr ⟨state, rfl⟩)⟩)
  have selected X Y (edge : Rd_entry_d X Y P) := (sat X Y).mp (choose X Y edge)
  let ordκ := regular.isCardinal.1
  obtain_dep ⟨F, ff, first, next, limit⟩ := mc_continuous_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) ordκ power (into B base) fp
  have advance i j X Y (succ : M.SuccessorOf j i) (iX : Rd_entry_d i X F) (jY : Rd_entry_d j Y F) :
      Mc_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ c T R e B X Y :=
    (selected X Y (next i j X Y succ iX jY)).elim
      (fun h => .inl ⟨h.1, h.2.1, h.2.2.1.1⟩) Or.inr
  have invariant := mc_chain_invariant_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C hw regular wκ model base ff first advance limit
  have stages i X (iX : Rd_entry_d i X F) := (invariant i (ff.input_mem_of_pairMember iX) X iX).1
  refine ⟨Q, F, power, ff, first, stages, ?_, fun i X edge lim => limit i X lim edge, ?_⟩
  · exact fun i j X Y ij iX jY => (invariant j (ff.input_mem_of_pairMember jY) Y jY).2 i X ij iX
  · intro i j X Y succ iX jY
    rcases selected X Y (next i j X Y succ iX jY) with enlarged | fallback
    · exact enlarged.2.2
    · exact (fallback.1 (stages i X iX)).elim

end YesMetaZFC.SetTheory.InnerModel.Stacking
