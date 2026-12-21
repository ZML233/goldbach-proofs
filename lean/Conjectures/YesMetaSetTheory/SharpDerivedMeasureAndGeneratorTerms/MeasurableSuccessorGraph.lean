import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.BlueprintSuccessorSquare
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.InternalSuccessorGraph
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.PureFormulaMeasurable

/-! # 同一正规测度源的实际 Jensen 坍塌与后继图 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 极限目标上的后继移位、Jensen 坍塌与实际局部图共用同一个测度蓝图。 -/
theoremₛ Sharp_measurable_source_m.stretch_internal_successor_graph_l {ω κ α : M.Domain}
    (source : Sharp_measurable_source_m ZC ω κ) (wf : WellFounded M.mem)
    (limit : M.IsLimitOrdinal α) (infinite : M.MemberSubset ω α) :
    ∃ qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T source.Δ),
      Sharp_em_diagram_d (ZFC.models_zf_l ZC) (real := source.real) qM ∧
      ∃ b o p B₀ A W F eqs classes rel U q f g,
        J_d b U ∧ (∀ x, M.mem x B₀ ↔ M.mem x source.B ∨ x = source.B) ∧
        Ep_alphabet_d α B₀ A o p ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω A W ∧
        M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) F source.T W ∧ Qt_map_d F eqs q classes ∧
        Wc_iso_d classes rel U f ∧ Fn0_d F U g ∧
        (∀ a x, Rd_entry_d a x g ↔ ∃ d, Rd_entry_d a d q ∧ Rd_entry_d d x f) ∧
        ∃ nu : Nonempty {x // M.mem x U},
        ∃ j : qM.model.Domain → (rt_model_l U nu).Domain,
          (Function.Injective j ∧ Function.Surjective j) ∧
          (∀ x y, qM.model.mem x y ↔ (rt_model_l U nu).mem (j x) (j y)) ∧
          (∀ a l w t, M.mem a F → KPair_d M a l w → Bl_code_d (ZFC.models_zf_l ZC) o p l w t →
            Rd_entry_d a (j (qM.term t)).val g) ∧
          (∀ (φ : Sharp_formula_instance_m (M := M) α) (z : (rt_model_l U nu).Domain),
            Sharp_formula_truth_d (ZFC.models_zf_l ZC) ω source.real φ.formula ↔
            (Definitional.Semantics.satisfies Semantics.interpretation) (⟨fun i => j (qM.term (.gen (.inr (φ.names i)))), fun _ => z⟩ :
              Env (rt_model_l U nu) φ.arity) φ.formula) ∧
          ∃ (s : {x // M.mem x α} → {x // M.mem x α})
            (shift : qM.model.Domain → qM.model.Domain) (G : M.Domain),
            (∀ i, M.SuccessorOf (s i).val i.val) ∧ Pe_d shift ∧
            (∀ t, shift (qM.term t) = qM.term (bl_rename_m (ZFC.models_zf_l ZC) s t)) ∧
            M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G U U ∧
            ∀ x : qM.model.Domain, Rd_entry_d (j x).val (j (shift x)).val G := by
  obtain_dep ⟨C, S, D, K, weak⟩ := source.weak
  obtain_dep ⟨Cf, Q, S₀, P, Tf, A₀, Ff, family⟩ := source.family
  have cap : M.MemberSubset source.H κ := source.measure.ultra.1.1 source.H source.large
  have HX : M.MemberSubset source.H source.X := fun x hx => source.ordinals x (cap x hx)
  have BX : M.MemberSubset source.B source.X := fun x hx => (source.empty x hx).elim
  have tr := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) source.layer.2
  have cover : M.MemberSubset ω κ := source.cardinal.1.transitive ω source.above
  obtain_dep ⟨qM, diagram, b, o, p, B₀, A, W, F, eqs, classes, rel, U, q, f, g,
    layer, base, alphabet, words, terms, quot, iso, values, graph,
    nu, j, bij, mem, rows, truth⟩ :=
    Sharp_pure_real_d.stretch_internal_collapse_rows_l ZC (θ := κ) (κ := κ)
      source.code source.omega wf source.cardinal source.above source.layer.1 source.layer.2 source.cardinal.1
      limit.1 infinite source.enumeration.1.1 source.increasing source.src weak BX HX
      source.ordinals cap family source.blueprint source.indiscernible
  let witness : Bl_witness_d (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := source.R) source.src.1.2.1) :=
    jh_smem_bl_witness_l (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) source.layer.1 source.layer.2 source.src
  obtain_dep ⟨zero, hz⟩ := num_exists_l (ZF.modelsKP (ZFC.models_zf_l ZC)) 0
  let seed : Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T :=
    .gen (.inr ⟨zero, infinite zero (num_mem_l (ZFC.models_zf_l ZC).1 source.omega hz)⟩)
  obtain_dep ⟨s, _, _, shift, _, next, _, _, _, elementary, _, _, action, _, _⟩ :=
    bl_stretch_successor_square_l (ZFC.models_zf_l ZC) source.src tr weak BX source.omega limit limit
      (fun _ h => h) source.cardinal.1 source.ordinals HX cap source.indiscernible family
      source.blueprint cover source.enumeration.1.1 source.increasing witness seed seed qM qM
  have standard := (std_omega_acc_iff_l (ZF.modelsKP (ZFC.models_zf_l ZC)) source.omega).mp (wf.apply ω)
  obtain_dep ⟨G, Gf, edges⟩ := sharp_em_internal_successor_graph_l (ZFC.models_zf_l ZC) source.omega standard
    source.src tr weak BX HX base alphabet words terms qM j s next shift action rows
    limit.1 bij.1 bij.2 values
  have codeRows a l w t (ha : M.mem a F) (al : KPair_d M a l w) (code : Bl_code_d (ZFC.models_zf_l ZC) o p l w t) :=
    rows a l w t ha al (code.row_read_l (ZFC.models_zf_l ZC) source.omega alphabet.distinct source.src tr weak BX HX)
  exact ⟨qM, diagram, b, o, p, B₀, A, W, F, eqs, classes, rel, U, q, f, g,
    layer, base, alphabet, words, terms, quot, iso, values, graph,
    nu, j, bij, mem, codeRows, truth, s, shift, G, next, elementary, action, Gf, edges⟩

end YesMetaZFC.SetTheory.InnerModel
