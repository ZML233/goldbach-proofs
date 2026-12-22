import YesMetaZFC.SetTheory.Card.Aleph.Recursion
import Conjectures.YesMetaSetTheory.SharpDevlinOriginalCondensationNotConstructible.DevlinConstructibleGenerators
import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.RemarkableJensenGenerators
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.Uniqueness

/-! # Devlin V.3.2 的凝聚源不可构造性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ZC : M.Models ZFC}

private theoremₛ sharp_l_first_uncountable_fixed_l {j : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain → ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain}
    (elem : Pe_d (M := (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))) (N := (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))) j) {w δ : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain}
    (hw : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).IsOmega w) (first : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).IsCardinalSuccessor (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) δ w) : j δ = δ := by
  let φ : Formula 1 1 := .existsE (.conj (Formula.isOmega .newest)
    (Formula.isCardinalSuccessor kpair_convention_l (.bound 1) .newest))
  have closed : φ.FreeClosed :=
    ⟨Formula.isOmega_freeClosed _ rfl, Formula.isCardinalSuccessor_freeClosed _ _ _ rfl rfl⟩
  let env (x : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain) : Env (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) 1 := ⟨fun _ => x, fun _ => x⟩
  have read (x : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain) : Formula.satisfies (env x) φ ↔
      ∃ z, ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).IsOmega z ∧ ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).IsCardinalSuccessor (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) x z := by
    simp only [φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_isOmega_iff, Formula.satisfies_isCardinalSuccessor_iff (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) (l_model_zf_l (ZFC.models_zf_l ZC)).1,
      Definitional.Term.eval_newest, Term.eval_bound_one_push] <;> rfl
  obtain ⟨z, hz, image⟩ := (read (j δ)).mp
    ((elem φ closed (env δ)).mp ((read δ).mpr ⟨w, hw, first⟩))
  have sameOmega := hz.eq_l (l_model_zf_l (ZFC.models_zf_l ZC)).1 hw
  exact Structure.IsCardinalSuccessor.eq (sameOmega ▸ image) first

/-- 若同一凝聚实数属于 (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))，原生成元图在 (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) 内有极限坐标基数界。因此 (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) 的首个
    不可数基数正是同指标的生成元，原移位严格移动它，初等性却固定它。 -/
theoremₛ Sharp_remarkable_source_m.pure_real_not_constructible_l
    {ω κ : M.Domain} (source : Sharp_remarkable_source_m ZC ω κ)
    (wf : WellFounded M.mem) : ¬ L_d source.real := by
  intro hreal
  obtain_dep ⟨w, hw, _⟩ := KPi.exists_omega_l (ZF.models_kpi_l (l_model_zf_l (ZFC.models_zf_l ZC)))
  obtain_dep ⟨δ, first, _⟩ := ZF.cardinalSuccessor_existsUnique (l_model_zf_l (ZFC.models_zf_l ZC)) (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) (hw.isOrdinal (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC))))
  have ordinal := (l_ordinal_iff_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) δ).mp first.1.1
  obtain ⟨shift⟩ := Sharp_remarkable_source_m.full_l_successor_l ZC source wf
  obtain_dep ⟨a, above⟩ := sharp_remarkable_stage_cardinal_above_l source ordinal
  let α : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨a.val, l_ordinal_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) a.property.1.1⟩
  obtain_dep ⟨E, H, fn, normal, graph, size⟩ :=
    (shift.stages a).constructible_generator_prefix_size_l (α := α) wf hreal w hw
  have card : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).IsUncountableCardinal (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) w δ := ⟨first.1, first.2.1⟩
  have entry := sharp_uncountable_coordinate_fixed_l (l_model_zf_l (ZFC.models_zf_l ZC)) hw fn normal size card
    (show ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).mem δ α from above)
  have row : Rd_entry_d δ.val δ.val (shift.stages a).generator_graph :=
    graph ▸ (sharp_l_entry_iff_l (ZFC.models_zf_l ZC) δ δ E).mp entry
  obtain ⟨_, oi, same⟩ := (shift.generator_graph_read_l a δ.val δ.val).mp row
  let i : ({x : M.Domain // M.IsOrdinal x}) := ⟨δ.val, oi⟩
  have atGenerator : shift.generator i = δ := Subtype.ext same
  obtain_dep ⟨β, oβ, step⟩ := KP.ordinal_successor_l (ZF.modelsKP (ZFC.models_zf_l ZC)) ordinal
  let next : ({x : M.Domain // M.IsOrdinal x}) := ⟨β, oβ⟩
  have moves : M.mem δ.val (shift.map δ).val := by
    have grows := shift.generator_increasing i next step.predecessor_mem
    rw [← shift.successor i next step, atGenerator] at grows
    exact grows
  have fixed := sharp_l_first_uncountable_fixed_l (ZC := ZC) shift.elementary hw first
  rw [fixed] at moves
  exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) δ.val moves

end YesMetaZFC.SetTheory.InnerModel
