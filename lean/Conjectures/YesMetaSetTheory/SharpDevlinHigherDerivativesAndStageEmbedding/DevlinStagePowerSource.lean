import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinSmallCondensation
import YesMetaZFC.Model.SetTheory.Reflection.SourceTransfer
import YesMetaZFC.Model.SetTheory.TransitiveImage
import YesMetaZFC.Model.SetTheory.ReducedPower.RelationNormalize
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound
import YesMetaZFC.SetTheory.HereditaryFunction

/-! # 正则 Jensen 层作为 Devlin V.4.5 的超幂定义域

在 L 中以凝聚和较早层的基数界识别 H(λ) 与 J_λ。由此得到全部
可构造代表的存在及 Łoś 所需的内部真值分离和见证统一化。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

private theoremₛ devlin_jensen_hereditary_l {ω α X : M.Domain}
    (hw : M.IsOmega ω) (all : ∀ x : M.Domain, L_d x)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α) (wα : M.mem ω α) (stage : Jh_value_d α X) :
    H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α X := by
  have inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω α :=
    ⟨card, ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (card.1.transitive ω wα)⟩
  have limit := ZF.infiniteCardinal_isLimitOrdinal (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hw (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw) inf
  intro x
  constructor
  · intro hx
    obtain_dep ⟨a, aα, U, hU, xU⟩ := (jh_limit_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) limit stage x).mp hx
    obtain_dep ⟨ν, νa, infinite, small, _⟩ := ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) card.1 wα aα aα
    have size := jh_cardinal_bound_l ZC hw infinite (card.1.mem aα) small hU
    exact ZF.hmem_of_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) (jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) hU) xU νa size
  · rintro ⟨T, μ, tc, μα, size⟩
    obtain_dep ⟨ν, να, infinite, small, _⟩ := ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) card.1 wα μα μα
    obtain ⟨f, hf⟩ := size
    obtain ⟨g, hg⟩ := small
    have smallT := ZF.exists_compositionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hf hg
    obtain_dep ⟨a, U, hU, TU⟩ := all T
    have sub : M.MemberSubset T U := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) hU.2 T TU
    obtain_dep ⟨Y, b, B, F, _, _, _, _, _, inY, bα, hB, iso, _, _, _, _, fixed⟩ :=
      sharp_devlin_small_condensation_l ZC hw infinite card.1
        (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) card να) hU ⟨T, TU⟩ sub smallT
    have xx := fixed T tc.1 inY x (inY x tc.2.1) (tc.1 x tc.2.1)
    exact jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage B (jh_value_mem_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) bα hB.2 stage) x
      (iso.function.bound_l xx).2

private theoremₛ devlin_l_member_full_l (a : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain) (x : M.Domain) :
    M.mem x a.val ↔ ∃ b : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain, ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).mem b a ∧ b.val = x :=
  ⟨fun hx => ⟨⟨x, l_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) a.property hx⟩, hx, rfl⟩,
    fun ⟨_, hx, eq⟩ => eq ▸ hx⟩

private theoremₛ devlin_l_regular_l {α : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain}
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α.val) : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).IsRegularCardinal (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) α := by
  have inj : Function.Injective ((Subtype.val : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain → M.Domain)) := fun _ _ h => Subtype.ext h
  have full := devlin_l_member_full_l ZC
  have card := KP.kp_cardinal_reflect_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC))) (ZF.modelsKP (ZFC.models_zf_l ZC)) ((Subtype.val : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain → M.Domain)) inj full (a := α) reg.isCardinal
  have lim := (KP.kp_limit_image_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC))) (ZF.modelsKP (ZFC.models_zf_l ZC)) ((Subtype.val : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain → M.Domain)) inj full (a := α)).mpr reg.isLimitOrdinal
  refine ⟨card, lim.hasCofinalOrdinalSequence_self (l_model_zf_l (ZFC.models_zf_l ZC)) (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))), ?_⟩
  rintro μ ⟨f, cf⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC))) card.1 cf.isIncreasing.1.1.1 with eq | lt | gt
  · exact Or.inl eq
  · exact Or.inr lt
  · have fn := KP.kp_function_from_to_image_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC))) (ZF.modelsKP (ZFC.models_zf_l ZC)) ((Subtype.val : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain → M.Domain)) inj full cf.isSetFunctionFromTo
    have leμ : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) μ.val μ.val :=
      ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (fun _ h => h)
    obtain_dep ⟨β, βα, bounded⟩ := ZF.ord_range_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) reg gt leμ fn
    let b : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨β, l_ordinal_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) (reg.isCardinal.1.mem βα)⟩
    obtain ⟨R, range, union⟩ := cf.isLimit.2.2
    obtain ⟨y, yR, by'⟩ := (union b).mp βα
    obtain ⟨i, iy⟩ := (range y).mp yR
    have yβ := bounded.output_mem_of_pairMember (KP.kp_edge_image_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC))) (ZF.modelsKP (ZFC.models_zf_l ZC)) ((Subtype.val : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain → M.Domain)) inj full iy)
    exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) β ((reg.isCardinal.1.mem βα).transitive y.val yβ β by')).elim

/-- 精确的 λ 层解释了相对超滤的容许子集和全部可构造代表。
    分离与统一化对背景中的实际公式码成立。 -/
theoremₛ sharp_devlin_stage_power_source_l {ω α X γ P c R : M.Domain}
    (hw : M.IsOmega ω) (stage : J_d α X) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α)
    (wα : M.mem ω α) (γX : M.mem γ X) (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R)
    (power : ∀ s, M.mem s P ↔ L_d s ∧ M.MemberSubset s γ) :
    Source_d X γ P ∧
    (∀ f, L_d f → Fn0_d γ X f → M.mem f X) ∧
    Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω X R ∧ Sc_uniform_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω X R γ := by
  let a : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨α, l_ordinal_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage.1⟩
  let H : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨X, l_layer_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage⟩
  let v : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨γ, ⟨α, X, stage, γX⟩⟩
  have vh : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).mem v H := γX
  have inj : Function.Injective ((Subtype.val : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain → M.Domain)) := fun _ _ h => Subtype.ext h
  have full := devlin_l_member_full_l ZC
  let CL := l_model_zfc_l (ZFC.models_zf_l ZC)
  obtainₛ w, wo := ⟪ωₛ[(l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))]⟫ via (l_model_zf_l (ZFC.models_zf_l ZC))
  have eq : w.val = ω := KP.kp_omega_image_eq_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC))) (ZF.modelsKP (ZFC.models_zf_l ZC)) ((Subtype.val : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain → M.Domain)) inj full wo hw
  have wa : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).mem w a := by
    change M.mem w.val α
    exact Eq.mp (congrArg (fun x : M.Domain => M.mem x α) eq.symm) wα
  have r := devlin_l_regular_l ZC (α := a) reg
  have layer := (l_jh_value_iff_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) a H).mpr stage.2
  have hereditary := devlin_jensen_hereditary_l CL wo (l_internal_constructible_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))
    r.isCardinal wa layer
  have hTheory (b S : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain) (m : Smem_d (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) b H S) :
      Sc_theory_d (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) w H S ∧ Sc_uniform_d (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) w H S v := by
    have trans := ZF.h_transitive_l (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) (l_model_zf_l (ZFC.models_zf_l ZC)) hereditary
    refine ⟨sc_h_theory_l CL wo r wa hereditary S m, ?_⟩
    apply (sc_uniform_mem_l (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) (l_model_zf_l (ZFC.models_zf_l ZC)).1 trans m vh).mpr
    exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hD _ total =>
      h_uniform_l CL wo r wa hereditary hD total
  obtain_dep ⟨b, S, raw⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) (l_model_zf_l (ZFC.models_zf_l ZC)) ⟨v, vh⟩
  have m : Smem_d (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) b H S := raw
  have ow : M.IsOmega w.val := eq.symm ▸ hw
  obtain ⟨nativeTheory, nativeUniform⟩ := hTheory b S m
  have theory := image_sc_theory_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain → M.Domain)) inj full (l_model_zf_l (ZFC.models_zf_l ZC)) (ZFC.models_zf_l ZC) wo ow m.1 nativeTheory
  have uniform := image_sc_uniform_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain → M.Domain)) inj full (l_model_zf_l (ZFC.models_zf_l ZC)) (ZFC.models_zf_l ZC) wo ow m
    (ZF.h_transitive_l (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) (l_model_zf_l (ZFC.models_zf_l ZC)) hereditary) vh nativeUniform
  have same := (smem_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC).1 (image_smem_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain → M.Domain)) inj full (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC))) (ZF.modelsKP (ZFC.models_zf_l ZC)) m) src).2
  rw [show ((Subtype.val : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain → M.Domain)) w = ω from eq, same] at theory uniform
  refine ⟨?_, ?_, theory, uniform⟩
  · intro s
    refine (power s).trans ⟨?_, fun ⟨hs, sub⟩ => ⟨⟨α, X, stage, hs⟩, sub⟩⟩
    rintro ⟨cs, sub⟩
    exact ⟨ZF.h_subsets_l (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) (l_model_zf_l (ZFC.models_zf_l ZC)) r.isLimitOrdinal hereditary vh ⟨s, cs⟩
      (fun x hx => sub x.val hx), sub⟩
  · intro f cf fn
    let F : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨f, cf⟩
    let ρ : Env ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))) 3 := ⟨Fin.cases v (Fin.cases H (fun _ => F)), fun _ => F⟩
    have read : Fn0_d v H F ↔ Fn0_d γ X f :=
      (fn0_sat_l (l_model_zf_l (ZFC.models_zf_l ZC)).1 ρ .newest (.bound 1) (.bound 2)).symm.trans
        ((l_model_delta_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) (fn0_delta_l .newest (.bound 1) (.bound 2)) ρ).trans
          (fn0_sat_l (ZFC.models_zf_l ZC).1 (image_env_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain → M.Domain)) ρ) .newest (.bound 1) (.bound 2)))
    exact ZFC.h_function_l CL wo r wa hereditary vh (fn0_function_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC))) (read.mpr fn))

end YesMetaZFC.SetTheory.InnerModel
