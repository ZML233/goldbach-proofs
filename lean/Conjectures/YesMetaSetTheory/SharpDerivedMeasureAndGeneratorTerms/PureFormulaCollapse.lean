import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.BlueprintLongSetCollapse
import YesMetaZFC.SetTheory.InnerModel.Condensation.Collapse
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.PureFormulaStretchJensen

/-! # 纯公式实数的实际 EM 商与 Jensen 层 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 用有限赋值的真值定理把源层的存在见证搬到原项商的实际传递像。 -/
private theoremₛ bl_collapse_witness_l {Γ : Type u} {A : Bool → Γ → Γ → Prop}
    {Place : Type v} {c X R U : M.Domain} (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    {nx : Nonempty {x // M.mem x X}} {nu : Nonempty {x // M.mem x U}}
    (F : Bl_finite_eval_m A (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1) Place)
    (qM : Bl_model_m A) (j : qM.model.Domain → (rt_model_l U nu).Domain)
    (onto : Function.Surjective j)
    (mem : ∀ x y, qM.model.mem x y ↔ (rt_model_l U nu).mem (j x) (j y))
    {n : Nat} (ψ : Delta0UnarySchema n) (η : Env (rt_model_l U nu) n)
    (total : ∀ τ : Env (rt_model_l X nx) n, ∃ y, ψ.toUnarySchema.denote τ y) :
    ∃ y, ψ.toUnarySchema.denote η y := by
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1
  obtain_dep ⟨ts, read⟩ := wt_collect_l (fun i : Fin n => by
    obtain ⟨x, hx⟩ := onto (η.bound i)
    obtain ⟨s, hs⟩ := qM.onto x
    exact show ∃ s : Γ, j (qM.term s) = η.bound i from ⟨s, (congrArg j hs).trans hx⟩)
  obtain ⟨p, hp⟩ := F.place (List.ofFn ts)
  let ρ : Env qM.model n := ⟨qM.term ∘ ts, fun _ => qM.term F.base⟩
  let τ : Env N n := ⟨F.value p ∘ ts, fun _ => F.default⟩
  let τX : Env (rt_model_l X nx) n := ⟨τ.bound, τ.free⟩
  let sentence : Definitional.ClosedFormula coreSignature 1 n := .existsE ψ.code
  have source := (smem_formula_l (kp_pair_l (ZF.modelsKP Z)) src nx sentence.erase τX).mp
    ((Definitional.ClosedFormula.denote_iff sentence τX).mp (total τX))
  have qTruth : Formula.satisfies ρ sentence.erase :=
    (source_core_sat_l sentence.erase ρ).mp
      ((qM.truth_l F (source_core_l sentence.erase) (source_core_closed_l _ sentence.closed) ts hp).mpr
        ((source_core_sat_l sentence.erase τ).mpr source))
  have target := (formula_image_l j onto mem sentence.erase ρ).mp qTruth
  exact (Definitional.ClosedFormula.denote_iff sentence η).mpr
    ((Formula.closed_env_l sentence.erase sentence.closed (funext read)).mp target)

/-- 与实际 Jensen 源层有相同有限项真值的传递坍塌满足 rud 闭性和微层覆盖。
    由规范微层截口识别其整个载体。 -/
private theoremₛ bl_collapse_jensen_l {Γ : Type u} {A : Bool → Γ → Γ → Prop}
    {Place : Type v} {a c X R U : M.Domain} (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (oa : M.IsOrdinal a) (layer : Jh_value_d a X)
    {nu : Nonempty {x // M.mem x U}} (tr : M.TransitiveSet U)
    (F : Bl_finite_eval_m A (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1) Place)
    (qM : Bl_model_m A) (j : qM.model.Domain → (rt_model_l U nu).Domain)
    (onto : Function.Surjective j)
    (mem : ∀ x y, qM.model.mem x y ↔ (rt_model_l U nu).mem (j x) (j y)) :
    ∃ b, J_d b U := by
  let K := ZF.models_kpi_l Z
  let nx : Nonempty {x // M.mem x X} :=
    (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1).nonempty
  have sourceTr := jh_value_transitive_l K layer
  have sourceRud := jh_value_closed_l K oa layer
  have rud := jc_rud_closed_l (ZF.modelsKP Z) tr nu (fun k η =>
    bl_collapse_witness_l Z src (nx := nx) F qM j onto mem (jc_rud_s k) η
      (jc_rud_total_l (ZF.modelsKP Z) sourceTr sourceRud nx k))
  have cover := jc_cover_sound_l (ZF.modelsKP Z) tr nu (fun η =>
    bl_collapse_witness_l Z src (nx := nx) F qM j onto mem jc_cover_s η
      (jc_cover_total_l K oa layer nx))
  exact jc_cut_l K rud tr cover

variable (ZC : M.Models ZFC)

/-- 同一个纯公式实数在任意无限目标序型的实际传递坍塌中读出真值。
    传递载体是源宇宙中的 Jensen 层，项类、坍塌及逐项复合均为实际集合图。 -/
theoremₛ Sharp_pure_real_d.stretch_internal_collapse_rows_l
    {a ω θ κ α B H E c X R C S T D K J Δ Cf Q S₀ P Tf A Ff real : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω X R H real)
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ) (above : M.mem ω θ)
    (ha : M.IsOrdinal a) (layer : Jh_value_d a X)
    (ord : M.IsOrdinal κ) (oa : M.IsOrdinal α) (infinite : M.MemberSubset ω α)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (weak : Wsk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B C S T D K)
    (BX : M.MemberSubset B X) (HX : M.MemberSubset H X)
    (κX : M.MemberSubset κ X) (cap : M.MemberSubset H κ)
    (family : Mc_family_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ c X B B Cf Q S₀ P Tf J A Ff)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H J Δ) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H) :
    ∃ qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T Δ),
      Sharp_em_diagram_d (ZFC.models_zf_l ZC) (real := real) qM ∧
      ∃ b o p B₀ A W F eqs classes rel U q f g,
        J_d b U ∧ (∀ x, M.mem x B₀ ↔ M.mem x B ∨ x = B) ∧
        Ep_alphabet_d α B₀ A o p ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω A W ∧
        M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) F T W ∧ Qt_map_d F eqs q classes ∧
        Wc_iso_d classes rel U f ∧ Fn0_d F U g ∧
        (∀ a x, Rd_entry_d a x g ↔ ∃ d, Rd_entry_d a d q ∧ Rd_entry_d d x f) ∧
        ∃ nu : Nonempty {x // M.mem x U},
        ∃ j : qM.model.Domain → (rt_model_l U nu).Domain,
          (Function.Injective j ∧ Function.Surjective j) ∧
          (∀ x y, qM.model.mem x y ↔ (rt_model_l U nu).mem (j x) (j y)) ∧
          (∀ a l w s, M.mem a F → KPair_d M a l w → Bl_row_read_d (ZFC.models_zf_l ZC) ω c X B α T K H o p l w s →
            Rd_entry_d a (j (qM.term s)).val g) ∧
          ∀ (φ : Sharp_formula_instance_m (M := M) α) (z : (rt_model_l U nu).Domain),
            Sharp_formula_truth_d (ZFC.models_zf_l ZC) ω real φ.formula ↔
            (Definitional.Semantics.satisfies Semantics.interpretation) (⟨fun i => j (qM.term (.gen (.inr (φ.names i)))), fun _ => z⟩ :
              Env (rt_model_l U nu) φ.arity) φ.formula := by
  have tr := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) layer
  have witness : Bl_witness_d (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := R) src.1.2.1) :=
    jh_smem_bl_witness_l (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ha layer src
  have cover : M.MemberSubset ω θ := fun x hx => card.1.transitive ω above x hx
  obtain_dep ⟨zero, hz⟩ := num_exists_l (ZF.modelsKP (ZFC.models_zf_l ZC)) 0
  let seed : Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T := .gen (.inr ⟨zero, infinite _ (num_mem_l (ZFC.models_zf_l ZC).1 hw hz)⟩)
  let F₀ := bl_finite_source_l (ZFC.models_zf_l ZC) src tr weak BX HX hw oa ord κX cap ind family bp cover en inc witness seed
  have types : Bl_types_d (ZFC.models_zf_l ZC) ω B α T (fun x => M.mem x Δ) := F₀.blueprint_types_l (ZFC.models_zf_l ZC)
  obtain ⟨qM⟩ := types.model_l (ZFC.models_zf_l ZC) ⟨seed⟩
  have ext := qM.extensional_l F₀ (smem_ext_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) src.1 src.2 tr (ZFC.models_zf_l ZC).1)
  have diagram : Sharp_em_diagram_d (ZFC.models_zf_l ZC) (real := real) qM :=
    code.stretch_diagram_l (ZFC.models_zf_l ZC) src tr weak BX HX hw oa ord κX cap ind
      family bp cover en inc witness seed qM
  obtain_dep ⟨o, p, B₀, A, W, F, eqs, classes, rel, U, q, f, g, base, abc, words, terms,
      quot, iso, values, graph, nu, j, bij, mem, row⟩ :=
    Bl_model_m.long_internal_collapse_rows_l ZC hw wf card above ord oa en inc src tr weak BX HX cap
      family bp ind qM ext
  obtain_dep ⟨b, jb⟩ := bl_collapse_jensen_l (ZFC.models_zf_l ZC) src ha layer iso.transitive F₀ qM j bij.2 mem
  refine ⟨qM, diagram, b, o, p, B₀, A, W, F, eqs, classes, rel, U, q, f, g,
    jb, base, abc, words, terms, quot, iso, values, graph, nu, j, bij, mem, row, ?_⟩
  intro φ z
  obtain ⟨x⟩ := qM.model.nonempty
  let ρ : Env qM.model φ.arity := ⟨fun i => qM.term (.gen (.inr (φ.names i))), fun _ => x⟩
  let η : Env (rt_model_l U nu) φ.arity := ⟨fun i => j (ρ.bound i), fun _ => z⟩
  have moved : (Definitional.Semantics.satisfies Semantics.interpretation) ρ φ.formula ↔ (Definitional.Semantics.satisfies Semantics.interpretation) η φ.formula :=
    (pure_raise_sat_l φ.formula ρ).symm.trans
      ((formula_image_l j bij.2 mem (pure_raise_m φ.formula) ρ).trans
        ((Formula.closed_env_l _ (pure_raise_closed_l _ φ.closed)
          (show (image_env_l j ρ).bound = η.bound from rfl)).trans (pure_raise_sat_l _ η)))
  exact (diagram (fun _ : Fin 1 => φ) 0 x).trans moved

/-- 编译行和纯公式实例在同一个实际 Jensen 坍塌中读取。 -/
theoremₛ Sharp_pure_real_d.stretch_internal_collapse_l
    {a ω θ κ α B H E c X R C S T D K J Δ Cf Q S₀ P Tf A Ff real : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω X R H real)
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ) (above : M.mem ω θ)
    (ha : M.IsOrdinal a) (layer : Jh_value_d a X)
    (ord : M.IsOrdinal κ) (oa : M.IsOrdinal α) (infinite : M.MemberSubset ω α)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (weak : Wsk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B C S T D K)
    (BX : M.MemberSubset B X) (HX : M.MemberSubset H X)
    (κX : M.MemberSubset κ X) (cap : M.MemberSubset H κ)
    (family : Mc_family_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ c X B B Cf Q S₀ P Tf J A Ff)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H J Δ) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H) :
    ∃ qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T Δ),
      Sharp_em_diagram_d (ZFC.models_zf_l ZC) (real := real) qM ∧
      ∃ b o p B₀ A W F eqs classes rel U q f g,
        J_d b U ∧ (∀ x, M.mem x B₀ ↔ M.mem x B ∨ x = B) ∧
        Ep_alphabet_d α B₀ A o p ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω A W ∧
        M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) F T W ∧ Qt_map_d F eqs q classes ∧
        Wc_iso_d classes rel U f ∧ Fn0_d F U g ∧
        (∀ a x, Rd_entry_d a x g ↔ ∃ d, Rd_entry_d a d q ∧ Rd_entry_d d x f) ∧
        ∃ nu : Nonempty {x // M.mem x U},
        ∃ j : qM.model.Domain → (rt_model_l U nu).Domain,
          (Function.Injective j ∧ Function.Surjective j) ∧
          (∀ x y, qM.model.mem x y ↔ (rt_model_l U nu).mem (j x) (j y)) ∧
          (∀ a l w s, M.mem a F → KPair_d M a l w → Bl_code_d (ZFC.models_zf_l ZC) o p l w s →
            Rd_entry_d a (j (qM.term s)).val g) ∧
          ∀ (φ : Sharp_formula_instance_m (M := M) α) (z : (rt_model_l U nu).Domain),
            Sharp_formula_truth_d (ZFC.models_zf_l ZC) ω real φ.formula ↔
            (Definitional.Semantics.satisfies Semantics.interpretation) (⟨fun i => j (qM.term (.gen (.inr (φ.names i)))), fun _ => z⟩ :
              Env (rt_model_l U nu) φ.arity) φ.formula := by
  obtain_dep ⟨qM, diagram, b, o, p, B₀, A, W, F, eqs, classes, rel, U, q, f, g,
    layer', base, abc, words, terms, quotient, iso, values, graph,
    nu, j, bij, mem, rows, truth⟩ :=
    Sharp_pure_real_d.stretch_internal_collapse_rows_l ZC code hw wf card above ha layer ord oa infinite
      en inc src weak BX HX κX cap family bp ind
  have tr := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) layer
  exact ⟨qM, diagram, b, o, p, B₀, A, W, F, eqs, classes, rel, U, q, f, g,
    layer', base, abc, words, terms, quotient, iso, values, graph, nu, j, bij, mem,
    fun a l w s ha pair hc => rows a l w s ha pair (hc.row_read_l (ZFC.models_zf_l ZC) hw abc.distinct src tr weak BX HX),
    truth⟩

end YesMetaZFC.SetTheory.InnerModel
