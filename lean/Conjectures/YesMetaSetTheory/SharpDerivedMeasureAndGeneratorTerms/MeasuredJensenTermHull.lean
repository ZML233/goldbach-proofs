import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.MeasuredJensenCompare

/-! # 实际测度 Jensen 阶段的有限序数项 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ZC : M.Models ZFC} {ω κ α : M.Domain}

namespace Sharp_measurable_jensen_stage_m

variable {source : Sharp_measurable_source_m ZC ω κ}

/-- 标准项的有限位置逐一放回原阶段的生成元，再经原项商和坍塌取值。 -/
noncomputable def generator_term_value (stage : (Sharp_measurable_jensen_stage_m ZC source α)) {n : Nat} (names : Fin n → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α)
    (t : Wt_term_m (Fin n) (St_label_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.T)) : stage.model.Domain :=
  stage.collapse (stage.quotient.term (t.subst (fun i => .gen (.inr (names i)))))

/-- 每个实际 Jensen 对象都有原项代表；对原支撑升序去重，只留下序数位置。 -/
theoremₛ generator_term_exists_l (stage : (Sharp_measurable_jensen_stage_m ZC source α)) (x : stage.model.Domain) :
    ∃ (b : List ((fun a : M.Domain => {x : M.Domain // M.mem x a}) α)) (t : Wt_term_m (Fin b.length) (St_label_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.T)),
      b.Pairwise (fun i j => M.mem i.val j.val) ∧ stage.generator_term_value b.get t = x := by
  obtain ⟨q, hq⟩ := stage.onto x
  obtain ⟨s, rfl⟩ := stage.quotient.onto q
  obtain_dep ⟨b, sorted, support⟩ := wt_ordinal_sort_l (ZFC.models_zf_l ZC).1 stage.cardinal.1.1 s.ord_support
  let r : List ((fun a : M.Domain => {x : M.Domain // M.mem x a}) source.B) := []
  obtain ⟨t, ht⟩ := wt_parameters_reindex_l b r s
    (fun i hi => (support i).mpr hi) (fun i _ => (source.empty i.val i.property).elim)
  have positions : wt_parameter_gen_l b r = fun i : Fin b.length => Sum.inr (b.get i) := by
    funext i
    change Fin.addCases (fun j => Sum.inr (b.get j)) (fun j => Sum.inl (r.get j))
      (i.castAdd 0) = Sum.inr (b.get i)
    rw [Fin.addCases_left]
  change t.subst (fun i => .gen (wt_parameter_gen_l b r i)) = s at ht
  rw [positions] at ht
  exact ⟨b, t, sorted, (congrArg (stage.collapse ∘ stage.quotient.term) ht).trans hq⟩

/-- 用纯公式绑定空集默认值，参数槽只保留有限个序数生成元。 -/
private noncomputable def empty_generator_term_m {T : M.Domain} {n : Nat}
    (t : Wt_term_m (Fin n) (St_label_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T)) : Formula 0 (n + 1) :=
  .existsE (.conj (source_core_l (Formula.isEmpty .newest))
    (st_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) t (fun i => (.bound i.castSucc : Term (n + 1)).weaken)
      .newest (.bound (Fin.last n) : Term (n + 1)).weaken))

private theoremₛ empty_generator_term_closed_l {T : M.Domain} {n : Nat}
    (t : Wt_term_m (Fin n) (St_label_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T)) :
    (empty_generator_term_m (ZC := ZC) t).FreeClosed :=
  ⟨source_core_closed_l _ (Formula.isEmpty_freeClosed _ rfl),
    st_term_closed_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) t _ _ _ (fun _ => rfl) rfl rfl⟩

private theoremₛ empty_generator_term_source_l {c X R B C S T D G : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (tr : M.TransitiveSet X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B C S T D G) (empty : ∀ z, ¬ M.mem z B)
    {n : Nat} (t : Wt_term_m (Fin n) (St_label_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T))
    (e : FreeVarId → (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := R) src.1.2.1).Domain)
    (v : Fin n → (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := R) src.1.2.1).Domain)
    (x : (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := R) src.1.2.1).Domain) :
    St_pred_d (empty_generator_term_m (ZC := ZC) t) e v x ↔
      Wt_eval_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G (fun i => (v i).val) (St_realize_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) t) x.val := by
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := R) src.1.2.1
  let ρ : Env N (n + 1) := St_env_m e v x
  let b : N.Domain := ⟨B, weak.point⟩
  have ext := smem_ext_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) src.1 src.2 tr (ZFC.models_zf_l ZC).1
  have noMember (y : N.Domain) : ¬ N.mem y b :=
    fun h => empty y.val ((smem_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) src.1 src.2 y b).mp h)
  have default (z : N.Domain) :
      (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push z) (source_core_l (Formula.isEmpty .newest)) ↔ z = b := by
    refine (source_core_sat_l _ (ρ.push z)).trans
      ((Formula.satisfies_isEmpty_iff (ρ.push z) .newest).trans ?_)
    change (∀ y, ¬ N.mem y z) ↔ z = b
    exact ⟨fun hz => ext.eq_of_same_members z b (fun y => iff_of_false (hz y) (noMember y)),
      fun hz => hz.symm ▸ noMember⟩
  have value : (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push b) (st_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) t
        (fun i => (.bound i.castSucc : Term (n + 1)).weaken)
        .newest (.bound (Fin.last n) : Term (n + 1)).weaken) ↔
      Wt_eval_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G (fun i => (v i).val) (St_realize_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) t) x.val := by
    simpa only [Definitional.Term.eval_weaken, Term.eval_bound, ρ, St_env_m,
      Fin.lastCases_castSucc, Fin.lastCases_last] using
      (st_term_sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw src.1 b weak ext t (ρ.push b)
        (fun i => (.bound i.castSucc : Term (n + 1)).weaken)
        .newest (.bound (Fin.last n) : Term (n + 1)).weaken rfl)
  change (∃ z : N.Domain, (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push z) (source_core_l (Formula.isEmpty .newest)) ∧
    (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push z) (st_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) t (fun i => (.bound i.castSucc : Term (n + 1)).weaken)
      .newest (.bound (Fin.last n) : Term (n + 1)).weaken)) ↔ _
  constructor
  · rintro ⟨z, hz, eval⟩
    exact value.mp ((default z).mp hz ▸ eval)
  · intro eval
    exact ⟨b, (default b).mpr rfl, value.mpr eval⟩

/-- 实际坍塌的原项值由纯公式唯一确定。源有限赋值保留所用标签和同一默认空集。 -/
theoremₛ generator_term_unique_formula_l (stage : (Sharp_measurable_jensen_stage_m ZC source α)) {n : Nat} (names : Fin n → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α)
    (t : Wt_term_m (Fin n) (St_label_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.T)) :
    ∃ φ : Formula 0 (n + 1), φ.FreeClosed ∧
      St_unique_d φ (fun _ => stage.generator_term_value names t)
        (fun i => stage.generator (names i)) (stage.generator_term_value names t) := by
  obtain_dep ⟨C, S, D, G, weak⟩ := source.weak
  obtain_dep ⟨Cf, Q, S₀, P, Tf, A₀, Ff, family⟩ := source.family
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := source.R) source.src.1.2.1
  have cap : M.MemberSubset source.H κ := source.measure.ultra.1.1 source.H source.large
  have HX : M.MemberSubset source.H source.X := fun x hx => source.ordinals x (cap x hx)
  have BX : M.MemberSubset source.B source.X := fun x hx => (source.empty x hx).elim
  have tr := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) source.layer.2
  have witness : Bl_witness_d N := jh_smem_bl_witness_l (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) source.layer.1 source.layer.2 source.src
  let namesIn (i : Fin n) : (fun a : M.Domain => {x : M.Domain // M.mem x a}) source.B ⊕ (fun a : M.Domain => {x : M.Domain // M.mem x a}) α := .inr (names i)
  let s : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) := t.subst (fun i => .gen (namesIn i))
  let ts : Fin (n + 1) → (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) := Fin.lastCases s (fun i => .gen (namesIn i))
  let F := bl_finite_source_l (ZFC.models_zf_l ZC) source.src tr weak BX HX source.omega stage.cardinal.1.1
    source.cardinal.1 source.ordinals cap source.indiscernible family source.blueprint
    (source.cardinal.1.transitive ω source.above) source.enumeration.1.1 source.increasing witness s
  obtain ⟨p, hp⟩ := F.place (List.ofFn ts)
  let σ : Env N (n + 1) := ⟨F.value p ∘ ts, fun _ => F.default⟩
  let a (i : Fin n) := p (names i)
  let args (i : Fin n) : Term (n + 1) := .bound i.castSucc
  let out : Term (n + 1) := .bound (Fin.last n)
  let φ := empty_generator_term_m (ZC := ZC) t
  let ψ := st_unique_m φ args out
  have closed := empty_generator_term_closed_l (ZC := ZC) t
  have uniqueClosed : ψ.FreeClosed := st_unique_closed_l φ closed args (fun _ => rfl) out rfl
  have sourceArgs : (fun i => (args i).eval σ) = a := by
    funext i
    have slot : ts i.castSucc = .gen (.inr (names i)) :=
      Fin.lastCases_castSucc (motive := fun _ => (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T)) (last := s)
        (cast := fun j => .gen (namesIn j)) i
    exact (congrArg (F.value p) slot).trans
      (bl_value_gen_l (ZFC.models_zf_l ZC) source.src weak BX source.omega p (names i))
  have sourceOut : out.eval σ = F.value p s :=
    congrArg (F.value p) (Fin.lastCases_last (motive := fun _ => (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T)) (last := s)
      (cast := fun i => .gen (namesIn i)))
  have value : Wt_eval_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G (fun i => (a i).val) (St_realize_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) t) (F.value p s).val :=
    (st_eval_rename_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC).1 weak.graph.1 namesIn
      (Subtype.val ∘ bl_seed_value_l (ZFC.models_zf_l ZC) source.src BX p) t _).mp
        (bl_value_spec_l (ZFC.models_zf_l ZC) source.src weak BX source.omega p s)
  have read (y : N.Domain) := empty_generator_term_source_l (ZC := ZC) source.omega
    source.src tr weak source.empty t σ.free a y
  have inSource : (Definitional.Semantics.satisfies Semantics.interpretation) σ ψ := by
    apply (st_unique_sat_l (smem_ext_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) source.src.1 source.src.2 tr (ZFC.models_zf_l ZC).1) σ φ args out).mpr
    rw [sourceArgs, sourceOut]
    exact ⟨(read _).mpr value, fun y hy => Subtype.ext
      (wt_eval_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC).1 weak.graph.1 _ _ ((read y).mp hy) value)⟩
  let η : Env stage.quotient.model (n + 1) :=
    ⟨stage.quotient.term ∘ ts, fun _ => stage.quotient.term F.base⟩
  have inQuotient : (Definitional.Semantics.satisfies Semantics.interpretation) η ψ := (stage.quotient.truth_l F ψ uniqueClosed ts hp).mpr inSource
  have inStage := (pure_raise_sat_l ψ (image_env_l stage.collapse η)).mp
    ((formula_image_l stage.collapse stage.onto stage.member (pure_raise_m ψ) η).mp
      ((pure_raise_sat_l ψ η).mpr inQuotient))
  let x := stage.generator_term_value names t
  let τ : Env stage.model (n + 1) := St_env_m (fun _ => x) (stage.generator ∘ names) x
  have same : (image_env_l stage.collapse η).bound = τ.bound := by
    funext i
    change stage.collapse (stage.quotient.term (ts i)) = Fin.lastCases x (stage.generator ∘ names) i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [ts, Fin.lastCases_last] <;> rfl
    · simp only [ts, Fin.lastCases_castSucc] <;> rfl
  refine ⟨φ, closed, ?_⟩
  have ext := rt_model_ext_l (ZFC.models_zf_l ZC).1 (jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage.layer) stage.nonempty
  have unique := (st_unique_sat_l ext τ φ args out).mp
    ((pure_closed_env_l ψ uniqueClosed same).mp inStage)
  simpa only [args, out, τ, St_env_m, Term.eval_bound, Fin.lastCases_castSucc, Fin.lastCases_last,
    Function.comp_apply] using unique

end Sharp_measurable_jensen_stage_m
end YesMetaZFC.SetTheory.InnerModel
