import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax
import YesMetaZFC.SetTheory.Card.CountableUnion
import YesMetaZFC.SetTheory.MembershipInduction

/-! # 可数关系树核心的模型载体

极限节点由较早箭头的实际值域覆盖。沿内部指标作成员归纳时，活动步
直接使用原超幂的可数代表码，包括可能尚待证明良基的最后一个节点。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)

private theoremₛ it_countable_limit_core_l {ω α T Q G δ c X R}
    (hw : M.IsOmega ω) (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω α T Q G)
    (node : Rd_entry_d δ c Q) (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) c X R) (cover : It_limit_d T Q G δ)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) δ ω)
    (earlier : ∀ i d Y S, M.mem i δ → Rd_entry_d i d Q → KPair_d M d Y S →
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) Y ω) : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) X ω := by
  classical
  let φ : BinarySchema 2 := { code := closedₛ it_image_m (.bound 2) (.bound 1) (.bound 3) .newest }
  let ρ : Env M 2 := ⟨Fin.cases G (fun _ => δ), fun _ => G⟩
  have sat i y : φ.denote ρ i y ↔ It_image_d G i δ y := readₛ it_image_sat_l (ZFC.models_zf_l CM).1 ..
  refine ZFC.countable_cover_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) CM hw φ ρ small ?_ ?_
  · intro i hi D spec
    by_cases hasMap : ∃ f, It_map_d G i δ f
    · obtain ⟨f, hf⟩ := hasMap
      have hiα := (diagram.order.bound i δ (diagram.map_bound_l (ZFC.models_zf_l CM) hf)).1
      obtain_dep ⟨d, Y, S, hd, source⟩ := diagram.model_l (ZFC.models_zf_l CM) hiα
      have map := diagram.elementary i δ f d Y S c X R hf hd node source model
      have output : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) f Y D := ⟨map.1.1.1, map.1.1.2.1, fun y hy => by
        obtain_dep ⟨x, hx, yx⟩ := map.1.1.2.2 y hy
        exact ⟨x, (spec x).mpr ⟨hx, (sat i x).mpr ⟨f, hf, y, yx⟩⟩, yx⟩⟩
      refine ZF.ordinal_image_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (ZFC.models_zf_l CM) (hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l CM))) (earlier i d Y S hi hd source.1) output ?_
      intro x hx
      obtain_dep ⟨g, hg, y, yx⟩ := (sat i x).mp ((spec x).mp hx).2
      have edge := diagram.map_unique_l (ZFC.models_zf_l CM) hg hf ▸ yx
      exact ⟨y, map.1.1.input_mem_of_pairMember edge, edge⟩
    · exact ZF.exists_inclusionInjection (ZFC.models_zf_l CM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (fun x hx => by
        obtain_dep ⟨f, hf, _, _⟩ := (sat i x).mp ((spec x).mp hx).2
        exact (hasMap ⟨f, hf⟩).elim)
  · intro y hy
    obtain_dep ⟨i, hi, _, f, hf, x, xy⟩ := cover c X R node model.1 y hy
    exact ⟨i, hi, (sat i y).mpr ⟨f, hf, x, xy⟩⟩

/-- 可数根及可数指标给出每个阶段的内部可数界。 -/
theoremₛ It_tree_core_d.countable_models_l {ω α c₀ T Q G E X₀ R₀}
    (tree : It_tree_core_d (ZFC.models_zf_l CM) ω c₀ α T Q G E) (length : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) α ω)
    (root : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) c₀ X₀ R₀) (countRoot : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) X₀ ω) :
    ∀ i c X R, Rd_entry_d i c Q → KPair_d M c X R → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) X ω := by
  let φ : UnarySchema 3 := { code := closedₛ set[4] ⟪
    ⌜(Term.newest : Term 4)⌝ₛ ∈ ⌜(Term.bound 3 : Term 4)⌝ₛ → ∀ c X R,
    ⌜rd_entry0_m⌝ₚ(⌜(Term.newest : Term 4)⌝ₛ, c, ⌜(Term.bound 1 : Term 4)⌝ₛ) →
    ⌜kpair_m⌝ₚ(c, X, R) →
    ∃ f, ⌜Formula.isInjectionFromTo kpair_convention_l⌝ₚ(f, X, ⌜(Term.bound 2 : Term 4)⌝ₛ)⟫ }
  let ρ : Env M 3 := ⟨Fin.cases Q (Fin.cases ω (fun _ => α)), fun _ => ω⟩
  have sat i : φ.denote ρ i ↔ M.mem i α → ∀ c X R,
      Rd_entry_d i c Q → KPair_d M c X R → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) X ω := by
    simp only [φ, schema_eval, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_mem_iff, rd_entry0_sat_l (ZFC.models_zf_l CM).1, kpair_sat_l M (ZFC.models_zf_l CM).1, Formula.satisfies_exists_iff,
      Formula.satisfies_isInjectionFromTo_iff (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (ZFC.models_zf_l CM).1, Definitional.Term.eval_weaken]; rfl
  have ordinal := tree.diagram.order.ordinal
  have all := ZF.mem_ind_l M (ZFC.models_zf_l CM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) φ ρ (by
    intro i previous
    apply (sat i).mpr
    intro hi c X R hc pair
    have earlier j d Y S (hj : M.mem j i) :=
      (sat j).mp (previous j hj) (ordinal.transitive i hi j hj) d Y S
    rcases (ordinal.mem hi).classify (ZFC.models_zf_l CM).1 with empty | ⟨j, _, succ⟩ | limit
    · have same := tree.diagram.model_function.2 i c c₀ hc (tree.root i empty)
      exact (kpair_injective_l M (same ▸ pair) root.1).1.symm ▸ countRoot
    · obtain_dep ⟨k, a, d, b, f, p, pred, ha, hd, hb, _, _, step⟩ := tree.steps j i hi succ
      have same := tree.diagram.model_function.2 i b c hb hc
      subst b
      rcases step with ⟨_, _, same, _⟩ | active
      · exact earlier j a X R succ.predecessor_mem ha (same ▸ pair)
      · obtain_dep ⟨N, W, owner⟩ := tree.diagram.models j a ha
        obtain_dep ⟨Y, S, parent⟩ := tree.diagram.models k d hd
        obtain_dep ⟨X', R', target⟩ := tree.diagram.models i c hc
        obtain ⟨rfl, rfl⟩ := kpair_injective_l M target.1 pair
        exact active.countable_l (ZFC.models_zf_l CM) tree.omega (earlier j a N W succ.predecessor_mem ha owner.1)
          (earlier k d Y S pred.1 hd parent.1) owner parent target
    · obtain_dep ⟨Y, S, model⟩ := tree.diagram.models i c hc
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M model.1 pair
      obtain ⟨inj, injective⟩ := length
      have inside : M.MemberSubset i α := fun j hj => ordinal.transitive i hi j hj
      obtain ⟨inc, inclusion⟩ := ZF.exists_inclusionInjection (ZFC.models_zf_l CM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) inside
      have countI := ZF.exists_compositionInjection (ZFC.models_zf_l CM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) inclusion injective
      exact it_countable_limit_core_l CM tree.omega tree.diagram hc model (tree.limits i hi limit)
        countI earlier)
  intro i c X R hc pair
  exact (sat i).mp (all i) ((tree.diagram.model_domain i).mpr ⟨c, hc⟩) c X R hc pair

end YesMetaZFC.SetTheory.LargeCardinal
