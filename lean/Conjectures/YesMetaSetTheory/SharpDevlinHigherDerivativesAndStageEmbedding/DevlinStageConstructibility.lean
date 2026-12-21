import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinSmallCondensation
import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.TransitiveConstructibility
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # 正则层的可构造见证及其沿超幂箭头的保持 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

private theoremₛ devlin_constructible_witness_l {ω α X x : M.Domain} (hw : M.IsOmega ω)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α) (wα : M.mem ω α) (stage : Jh_value_d α X)
    (xX : M.mem x X) : ∃ T, M.mem T X ∧ L0_d T x := by
  have inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω α :=
    ⟨card, ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (card.1.transitive ω wα)⟩
  have lim := ZF.infiniteCardinal_isLimitOrdinal (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hw (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw) inf
  obtain_dep ⟨a, aα, U, hU, xU⟩ := (jh_limit_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) lim stage x).mp xX
  obtain_dep ⟨ν, να, infinite, small, _⟩ := ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) card.1 wα aα aα
  have size := jh_cardinal_bound_l ZC hw infinite (card.1.mem aα) small hU
  let x₀ : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨x, ⟨a, U, ⟨card.1.mem aα, hU⟩, xU⟩⟩
  obtain ⟨T, hT⟩ := (l_witness_l (l_model_ext_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) x₀).mp (l_internal_constructible_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) x₀)
  let ρ : Env ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))) 2 := (⟨fun _ => x₀, fun _ => x₀⟩ : Env ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))) 1).push T
  let τ : Env M 2 := image_env_l (M := (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))) (N := M) Subtype.val ρ
  have bounded : Formula.satisfies τ (l0_m .newest (.bound 1)) :=
    (l_model_delta_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) (l0_delta_l .newest (.bound 1)) ρ).mp
      ((l0_sat_l (l_model_kp_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) ρ .newest (.bound 1)).mpr hT)
  have hT' : L0_d T.val x := (l0_sat_l (ZF.modelsKP (ZFC.models_zf_l ZC)) τ .newest (.bound 1)).mp bounded
  obtain_dep ⟨height, V, hV, covers⟩ := l_finite_bound_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) (n := 2)
    (Fin.cases U (fun _ => T.val)) (Fin.cases (l_layer_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) ⟨card.1.mem aα, hU⟩) (fun _ => T.property))
  have UV : M.MemberSubset U V := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) hV.2 U (covers 0)
  have TV : M.mem T.val V := covers 1
  obtain_dep ⟨Y, b, B, F, j, c, R, d, S, inY, bα, hB, _, source, target, map, rows, fixed⟩ :=
    sharp_devlin_small_condensation_l ZC hw infinite card.1
      (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) card να) hV ⟨T.val, TV⟩ UV size
  have xx := fixed U (jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) hU) inY x (inY x xU)
    (jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) hU x xU)
  have xB := map.1.1.input_mem_of_pairMember ((rows x x).mpr xx)
  have xV := UV x xU
  let η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := S) target.1.2.1) 1 := ⟨fun _ => ⟨x, xV⟩, fun _ => ⟨x, xV⟩⟩
  let ξ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := R) source.1.2.1) 1 := ⟨fun _ => ⟨x, xB⟩, fun _ => ⟨x, xB⟩⟩
  let φ : Formula 1 1 := .existsE (l0_m .newest (.bound 1))
  have closed : φ.FreeClosed := l0_m_freeClosed _ _ rfl rfl
  have hη : Formula.satisfies η φ := by
    apply (Formula.satisfies_exists_iff η (l0_m .newest (.bound 1))).mpr
    refine ⟨⟨T.val, TV⟩, (smem_delta_image_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) target (jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) hV.2)
      (l0_delta_l .newest (.bound 1)) _).mpr ?_⟩
    exact (l0_sat_l (ZF.modelsKP (ZFC.models_zf_l ZC)) _ .newest (.bound 1)).mpr hT'
  have move := smap_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw source.1 target.1 map φ closed ξ η (fun _ => (rows x x).mpr xx)
  obtain ⟨t, ht⟩ := (Formula.satisfies_exists_iff ξ (l0_m .newest (.bound 1))).mp (move.mpr hη)
  exact ⟨t.val, jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage B (jh_value_mem_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) bα hB.2 stage) t.val t.property,
    (l0_sat_l (ZF.modelsKP (ZFC.models_zf_l ZC)) _ .newest (.bound 1)).mp
      ((smem_delta_image_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) source (jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) hB.2) (l0_delta_l .newest (.bound 1))
        (ξ.push t)).mp ht)⟩

/-- 每个 x 的有界构造见证可放入同一个实际不可数基数层。 -/
theoremₛ sharp_devlin_stage_vl_l {ω α X : M.Domain} (hw : M.IsOmega ω)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) α) (wα : M.mem ω α) (stage : Jh_value_d α X)
    (nx : Nonempty {x // M.mem x X}) : (rt_model_l X nx).SatisfiesSentence Axioms.vl_axiom := by
  let N := rt_model_l X nx
  let tr := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage
  apply (Structure.satisfiesSentence_iff N Axioms.vl_axiom).mpr
  intro free
  let ρ : Env N 0 := ⟨Fin.elim0, free⟩
  change Formula.satisfies ρ (.forallE (l_m .newest))
  apply (Formula.satisfies_forall_iff ρ (l_m .newest)).mpr
  intro x
  apply (Formula.satisfies_exists_iff (ρ.push x) _).mpr
  obtain ⟨T, TX, cert⟩ := devlin_constructible_witness_l ZC hw card wα stage x.property
  refine ⟨⟨T, TX⟩, (rt_model_delta_l tr nx (l0_delta_l .newest (.bound 1))
    ((ρ.push x).push ⟨T, TX⟩)).mpr ?_⟩
  exact (l0_sat_l (ZF.modelsKP (ZFC.models_zf_l ZC)) _ .newest (.bound 1)).mpr cert

/-- 初等常值箭头把 V=(l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) 送到实际坍塌后的传递载体，识别后者为 Jensen 层。 -/
theoremₛ sharp_devlin_stage_map_jensen_l {ω c d X R Y S j : M.Domain}
    (hw : M.IsOmega ω) (hX : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (hY : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c d X Y j) (ny : Nonempty {y // M.mem y Y}) (tr : M.TransitiveSet Y)
    (nx : Nonempty {x // M.mem x X}) (vl : (rt_model_l X nx).SatisfiesSentence Axioms.vl_axiom) :
    ∃ a, J_d a Y := by
  let s := Axioms.vl_axiom
  apply rt_jensen_of_vl_l (ZFC.models_zf_l ZC) ny tr
  apply (Structure.satisfiesSentence_iff _ s).mpr
  intro free
  obtain ⟨x⟩ := nx
  let ξ : Env (rt_model_l X ⟨x⟩) 0 := ⟨Fin.elim0, fun _ => x⟩
  let η : Env (rt_model_l Y ny) 0 := ⟨Fin.elim0, free⟩
  have hξ := (Structure.satisfiesSentence_iff _ s).mp vl ξ.free
  have native := (smem_formula_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hX ⟨x⟩ s.formula ξ).mp hξ
  have move := smap_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw hX.1 hY.1 map s.formula s.freeClosed
    ⟨ξ.bound, ξ.free⟩ ⟨η.bound, η.free⟩ (fun i => Fin.elim0 i)
  exact (smem_formula_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hY ny s.formula η).mpr (move.mp native)

end YesMetaZFC.SetTheory.InnerModel
