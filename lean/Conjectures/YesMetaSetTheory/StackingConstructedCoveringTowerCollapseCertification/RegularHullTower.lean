import Conjectures.YesMetaSetTheory.StackingConstructedCoveringTowerCollapseCertification.RegularHullCountable
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity

/-! # Stacking §3.4 的连续小初等壳链

从论文的原种子构造 κ 长连续图。内层壳在真实 ω₁ 行达到可数闭性，外层的每个
后继都使用这个构造。每个原壳的 κ 截迹是实际小序数，后继同时包含旧壳作为元素。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 论文的连续壳链及其逐行初等性、原种子和序数截迹。 -/
structure Stacking_regular_covering_tower_d (ω κ c T R A B Q F : M.Domain) : Prop where
  power : M.IsPowerSetOf Q T
  function : M.IsSetFunctionFromTo I F κ Q
  first : ∀ o, (∀ x, ¬ M.mem x o) → M.mem o κ → Rd_entry_d o B F
  increasing : Cc_increasing_d I F
  continuous : ∀ i X, Rd_entry_d i X F → M.IsLimitOrdinal i →
    ∀ x, M.mem x X ↔ ∃ j Y, M.mem j i ∧ Rd_entry_d j Y F ∧ M.mem x Y
  closedSuccessor : ∀ i j X, M.SuccessorOf j i → Rd_entry_d j X F → Stacking_omega_closed_d I ω X
  nextMem : ∀ i j X Y, M.SuccessorOf j i → Rd_entry_d i X F → Rd_entry_d j Y F → M.mem X Y
  nextGrowth : ∀ i j X Y, M.SuccessorOf j i → Rd_entry_d i X F → Rd_entry_d j Y F → Mc_growth_d κ X Y
  stages : ∀ i X, Rd_entry_d i X F →
    ∃ d S μ α, Ssub_d I c d T R X S ∧ Selem_d I ω c d ∧ M.MemberSubset A X ∧
      M.mem μ κ ∧ M.CardinalLessOrEqual I X μ ∧ M.mem α κ ∧
      ∀ a, M.mem a α ↔ M.mem a κ ∧ M.mem a X

end YesMetaZFC.SetTheory.InnerModel.Stacking

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 正则可数闭 κ 上的原连续初等壳链。由原 ω₁ 严格小于 κ 得到内层可数闭行。 -/
theoremₛ stacking_regular_covering_tower_l
    {ω κ θ T c R A μ δ : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ)
    (regθ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ) (κθ : M.mem κ θ) (hT : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ T)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c T R) (subA : M.MemberSubset A T)
    (μκ : M.mem μ κ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) A μ)
    (hδ : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ ω) (δκ : M.mem δ κ)
    (countable : ∀ a U, M.mem a κ → M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U ω a →
      ∃ b, M.mem b κ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U b) :
    ∃ B Q F, Stacking_regular_covering_tower_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ c T R A B Q F := by
  let ordκ := regular.isCardinal.1
  obtainₛ id, identity := ⟪idₛ(ω)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  have wδ := (hδ.2 ω (hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l C)))).mpr ⟨id, identity.1⟩
  have regδ := ZFC.hartogs_regular_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C hw ⟨ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw, id, identity.1⟩ hδ
  obtain_dep ⟨B, b, S, ν, subB, elemB, νκ, sizeB, extendB, _, downB⟩ :=
    stacking_countably_closed_hull_extension_l C hw wκ regular regθ κθ hT model subA μκ small
      regδ wδ δκ countable
  obtainₛ e, empty := ⟪∅[M]⟫
  have base := stacking_regular_hull_state_l C empty (fun _ h => h) subB elemB νκ sizeB
  obtain_dep ⟨Q, F, chain⟩ := stacking_regular_hull_chain_l C (tag := ω) hw wκ regular model base (by
    intro X state
    obtain_dep ⟨includes, d, U, ρ, subX, _, ρκ, sizeX, _⟩ := state
    obtain_dep ⟨Y, t, V, σ, subY, elemY, σκ, sizeY, extension, closed, down⟩ :=
      stacking_countably_closed_hull_extension_l C hw wκ regular regθ κθ hT model subX.subset ρκ sizeX
        regδ wδ δκ countable
    have good := stacking_regular_hull_state_l C empty
      (fun x hx => extension.1.1 x (includes x hx)) subY elemY σκ sizeY
    exact ⟨Y, good, extension, fun _ _ => ⟨closed, down⟩⟩)
  obtain ⟨zero, _, zω⟩ := hw.1.1
  have previous i j X (succ : M.SuccessorOf j i) (jX : Rd_entry_d j X F) :=
    chain.function.2.2 i (ordκ.transitive j (chain.function.input_mem_of_pairMember jX) i succ.predecessor_mem)
  refine ⟨B, Q, F, chain.power, chain.function, chain.first, chain.increasing, chain.continuous,
    ?_, ?_, ?_, ?_⟩
  · intro i j X succ jX
    obtain_dep ⟨Y, _, iY⟩ := previous i j X succ jX
    exact ((chain.step i j Y X succ iY jX).2 zero zω).1
  · exact fun i j X Y succ iX jY => (chain.step i j X Y succ iX jY).1.2.1
  · exact fun i j X Y succ iX jY => (chain.step i j X Y succ iX jY).1.1
  · intro i X iX
    have iκ := chain.function.input_mem_of_pairMember iX
    obtain_dep ⟨includes, d, U, ρ, subX, elemX, ρκ, sizeX, _⟩ := chain.stages i X iX
    have down : Stacking_regular_hull_trace_down_d κ X X := by
      rcases (ordκ.mem iκ).classify (ZFC.models_zf_l C).1 with emptyI | ⟨j, _, succ⟩ | lim
      · have eq := chain.function.1.2 i B X (chain.first i emptyI iκ) iX
        exact eq ▸ downB
      · obtain_dep ⟨Y, _, jY⟩ := previous j i X succ iX
        exact ((chain.step j i Y X succ jY iX).2 zero zω).2
      · exact stacking_regular_hull_limit_trace_down_l C chain ordκ lim iX
    obtain_dep ⟨a, aκ, cap⟩ := stacking_regular_hull_trace_l C regular ρκ sizeX down
    exact ⟨d, U, ρ, a, subX, elemX, fun x hx => includes x (extendB.1.1 x hx), ρκ, sizeX, aκ, cap⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
