import Conjectures.YesMetaSetTheory.SharpFiniteSuccessorDiagonalElementarity.PureFormulaReal
import Conjectures.YesMetaSetTheory.SharpFiniteSuccessorDiagonalElementarity.LayerPredicateTransport
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTrace

/-! # 有限后继锐锋的实数谓词

把上一层的公式实数作为实际集合谓词。原初等图固定它及全部自然数；
其 Jensen 层限制保留一个指定的移动坐标，并读取任意层内扩张公式。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)

/-- 用已构造的纯语言锐锋实数命名同一实际层嵌入的谓词，并保留其非平凡边。 -/
theoremₛ Sharp_pure_real_d.relative_step_l
    {ω P R₀ H D c C R d X S j a b x y V : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP z)) ω P R₀ H D)
    (hw : M.IsOmega ω) (trC : M.TransitiveSet C) (trX : M.TransitiveSet X)
    {nc : Nonempty {t // M.mem t C}} (zC : (rt_model_l C nc).Models ZF)
    (src : Smem_d (kp_pair_l (ZF.modelsKP z)) c C R) (dst : Smem_d (kp_pair_l (ZF.modelsKP z)) d X S) (map : Smap_d (kp_pair_l (ZF.modelsKP z)) ω c d C X j)
    (ωC : M.mem ω C) (dC : M.mem D C) (oa : M.IsOrdinal a) (ωa : M.mem ω a)
    (ab : Rd_entry_d a b j) (xy : Rd_entry_d x y j) (xa : M.mem x a) (moved : M.mem x y)
    (level : Ja_value_d D b V) :
    ∃ U G, Ja_value_d D a U ∧ Rd_entry_d U V j ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP z)) G U V ∧
      (∀ s t, Rd_entry_d s t G ↔ M.mem s U ∧ Rd_entry_d s t j) ∧
      M.mem D U ∧ M.mem D V ∧ Rd_entry_d D D G ∧
      (∀ v, M.mem v ω → Rd_entry_d v v G) ∧ (Rd_entry_d x y G ∧ M.mem x y) ∧
      ∃ (nu : Nonempty {t // M.mem t U}) (nv : Nonempty {t // M.mem t V}),
        ∀ {n} (f : LpExpandedFormula n), f.FreeClosed →
          ∀ (ρ : Env (rt_model_l U nu) n) (η : Env (rt_model_l V nv) n),
            (∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val G) →
            (lp_expanded_satisfies_l (fun t : (rt_model_l U nu).Domain => M.mem t.val D) ρ f ↔
              lp_expanded_satisfies_l (fun t : (rt_model_l V nv).Domain => M.mem t.val D) η f) := by
  let K := ZF.models_kpi_l z
  have real : M.MemberSubset D ω := fun v hv => ((code v).mp hv).1
  have ωfix := map.omega_l (kp_pair_l (ZF.modelsKP z)) z hw trC trX src dst ωC
  have naturals := map.natural_l z hw trC trX src dst ωC
  have fix := map.fixed_subset_l z hw trC trX src dst ωfix naturals dC real
  obtain_dep ⟨U, levU, uv⟩ := sharp_predicate_layer_image_l z hw trC trX zC src dst map fix ab level
  have ob := map.ordinal_l z hw trC trX src dst ab oa
  have ωb := (map.member_l (kp_pair_l (ZF.modelsKP z)) z hw src dst ωfix ab).mp ωa
  have ωU := ja_value_ordinals_l K oa levU ω ωa
  have ωV := ja_value_ordinals_l K ob level ω ωb
  have trU := ja_value_trans_l K levU
  have trV := ja_value_trans_l K level
  have du := sharp_predicate_real_mem_l z oa levU ωU real
  have dv := sharp_predicate_real_mem_l z ob level ωV real
  let nu : Nonempty {t // M.mem t U} := ⟨⟨D, du⟩⟩
  let nv : Nonempty {t // M.mem t V} := ⟨⟨D, dv⟩⟩
  obtain_dep ⟨G, inj, graph⟩ := sharp_layer_graph_restrict_l z hw trC src dst map uv
  have dG := (graph D D).mpr ⟨du, fix⟩
  have natG v (hv : M.mem v ω) := (graph v v).mpr ⟨trU ω ωU v hv, naturals v hv⟩
  have moveG := (graph x y).mpr ⟨ja_value_ordinals_l K oa levU x xa, xy⟩
  refine ⟨U, G, levU, uv, inj, graph, du, dv, dG, natG, ⟨moveG, moved⟩, nu, nv, ?_⟩
  intro n f hf ρ η points
  exact sharp_named_layer_truth_l z hw trC trX src dst map fix uv trU trV du dv f hf ρ η
    (fun i => ((graph _ _).mp (points i)).2)

end YesMetaZFC.SetTheory.InnerModel
