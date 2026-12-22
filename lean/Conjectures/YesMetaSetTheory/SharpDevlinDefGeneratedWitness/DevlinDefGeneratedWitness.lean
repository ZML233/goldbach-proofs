import Conjectures.YesMetaSetTheory.SharpDevlinDefIndiscerniblesFullL.DevlinDefJensenLayer
import Conjectures.YesMetaSetTheory.SharpDevlinIndiscernibleCollapseCofinality.DevlinIndiscernibleTruth
import Conjectures.YesMetaSetTheory.SharpDevlinFullLRealUniqueness.DevlinPureRealExtensionality
import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.RemarkableJensenGenerators
import YesMetaZFC.SetTheory.Ideal.ClubNormal

/-! # Devlin V.2.16(i) → (ii) 的原生成元见证 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ZC : M.Models ZFC} {ω κ : M.Domain}
variable {source : Sharp_remarkable_source_m ZC ω κ}

/-- 在实际生成元图上反读一个递增元组的名字，保留每个位置的原值。 -/
private theoremₛ sharp_devlin_generated_stage_names_l {α : M.Domain} (stage : (Sharp_remarkable_jensen_stage_m ZC source) α)
    {n : Nat} (xs : Fin n → stage.model.Domain)
    (inside : ∀ i, M.mem (xs i).val stage.generator_range)
    (increasing : ∀ i j, i < j → stage.model.mem (xs i) (xs j)) :
    ∃ names : Fin n → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α, (∀ i, stage.generator (names i) = xs i) ∧
      ∀ i j, i < j → M.mem (names i).val (names j).val := by
  obtain_dep ⟨names, read⟩ := wt_collect_l
    (P := fun i (name : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) => stage.generator name = xs i) fun i => by
      obtain ⟨a, row⟩ := (stage.generator_graph_range (xs i).val).mp (inside i)
      obtain ⟨ha, value⟩ := (stage.generator_graph_read a (xs i).val).mp row
      exact ⟨⟨a, ha⟩, Subtype.ext value⟩
  refine ⟨names, read, ?_⟩
  intro i j ij
  have valueOrder : M.mem (xs i).val (xs j).val := increasing i j ij
  rcases stage.cardinal.1.1.compare_eq_l (ZFC.models_zf_l ZC).1 (names i).property (names j).property with eq | lt | gt
  · have same : xs i = xs j :=
      (read i).symm.trans ((congrArg stage.generator (Subtype.ext eq)).trans (read j))
    rw [same] at valueOrder
    exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) _ valueOrder).elim
  · exact lt
  · have back : M.mem (stage.generator (names j)).val (stage.generator (names i)).val :=
      stage.generator_inc (names j) (names i) gt
    have ord : M.IsOrdinal (xs i).val := by
      rw [← read i]
      exact stage.generator_ord (names i)
    rw [read j, read i] at back
    exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) _ (ord.transitive _ back _ valueOrder)).elim

/-- 全 ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))) 生成元的真值比较沿每个实际坍塌层的初等包含回读。 -/
private theoremₛ sharp_devlin_generated_stage_indiscernible_l (wf : WellFounded M.mem)
    (shift : (Sharp_remarkable_l_shift_m ZC source)) (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) :
    SharpTupleIndiscernible_d
      (fun x : (shift.stages a).model.Domain => M.mem x.val (shift.stages a).generator_range) := by
  let stage := shift.stages a
  intro n x y inX inY incX incY φ closed z
  obtain_dep ⟨nx, readX, growX⟩ := sharp_devlin_generated_stage_names_l stage x inX incX
  obtain_dep ⟨ny, readY, growY⟩ := sharp_devlin_generated_stage_names_l stage y inY incY
  let index (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val) : ({a : M.Domain // M.IsOrdinal a}) := ⟨i.val, a.property.1.1.mem i.property⟩
  have truth (xs : Fin n → stage.model.Domain) (names : Fin n → (fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val)
      (read : ∀ i, stage.generator (names i) = xs i) :
      Formula.satisfies (⟨xs, fun _ => z⟩ : Env stage.model n) φ ↔
        Formula.satisfies (⟨fun i => shift.generator (index (names i)), fun _ => stage.into_l z⟩ :
          Env (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) n) φ := by
    let ρ : Env stage.model n := ⟨xs, fun _ => z⟩
    let η : Env (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) n := ⟨fun i => shift.generator (index (names i)), fun _ => stage.into_l z⟩
    have same : (image_env_l stage.into_l ρ).bound = η.bound := by
      funext i
      change stage.into_l (xs i) = shift.generator (index (names i))
      exact (congrArg stage.into_l (read i).symm).trans (shift.generator_read a (names i)).symm
    exact (sharp_remarkable_jensen_union_elementary_l wf shift.stages φ closed a ρ).trans
      (Formula.closed_env_l φ closed same)
  have full := Sharp_remarkable_l_shift_m.indiscernible_l ZC shift
    (fun i : Fin n => index (nx i)) (fun i : Fin n => index (ny i))
    growX growY φ closed (stage.into_l z)
  exact (truth x nx readX).trans (full.trans (truth y ny readY).symm)

/-- 原坍塌层就是空谓词的 Def 层。它的原图枚举全类生成元的对应截面，
    值域在该基数中闭无界且不可数，内部不可分辨性恢复同一个纯公式实数。 -/
theoremₛ sharp_devlin_def_witness_of_full_l_l (wf : WellFounded M.mem)
    (shift : (Sharp_remarkable_l_shift_m ZC source)) (a : ({a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a})) :
    let stage := shift.stages a
    Jpdef_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) lp_set_membership_schema (lp_set_membership_env_l source.B) ω a.val stage.U ∧
    M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) stage.generator_graph a.val stage.generator_range ∧
    M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) stage.generator_graph a.val ∧
    Ideal.Oc_club_d a.val stage.generator_range ∧
    ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) stage.generator_range ω ∧
    M.MemberSubset stage.generator_range stage.U ∧
    (∀ x, M.mem x stage.generator_range → M.IsOrdinal x) ∧
    (∀ i x, Rd_entry_d i x stage.generator_graph ↔ M.mem i a.val ∧ shift.generator_relation i x) ∧
    (∀ x, M.mem x stage.generator_range ↔ M.mem x a.val ∧ ∃ i, shift.generator_relation i x) ∧
    ∃ c R, Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c stage.U R ∧ M.mem source.B stage.U ∧
      Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c stage.U source.B source.B stage.generator_range ∧
      Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω stage.U R stage.generator_range source.real := by
  let stage := shift.stages a
  have hw := source.omega
  have oa := a.property.1.1
  have cover := oa.transitive ω a.property.2
  have height := jh_uncountable_cardinal_height_l ZC hw a.property.1 a.property.2 stage.layer
  have tr := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage.layer
  have normal := stage.generator_graph_normal
  have seq := normal.1.1.1
  have range := stage.generator_graph_range
  have cofinal := stage.generator_range_cofinal
  have fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) stage.generator_graph a.val stage.generator_range := by
    refine ⟨seq.2.1, seq.2.2, ?_⟩
    intro i hi
    obtain ⟨x, row⟩ := (seq.2.2 i).mp hi
    exact ⟨x, (range x).mpr ⟨i, row⟩, row⟩
  have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) stage.generator_graph a.val stage.generator_range := by
    refine ⟨⟨fn, ?_⟩, ?_⟩
    · intro i j x ix jx
      have hi := fn.input_mem_of_pairMember ix
      have hj := fn.input_mem_of_pairMember jx
      rcases oa.compare_eq_l (ZFC.models_zf_l ZC).1 hi hj with same | ij | ji
      · exact same
      · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) _ (normal.1.2 i hi j hj ij x x ix jx)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) _ (normal.1.2 j hj i hi ji x x jx ix)).elim
    · intro x hx
      obtain ⟨i, row⟩ := (range x).mp hx
      exact ⟨i, fn.input_mem_of_pairMember row, row⟩
  have uncountable : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) stage.generator_range ω := by
    rintro ⟨f, hf⟩
    exact ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) a.property.1 a.property.2
      (ZF.exists_compositionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) bij.1 hf)
  have cf : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) stage.generator_graph a.val a.val :=
    ⟨cofinal.1, normal.1, ⟨oa, normal.1.1, stage.generator_range, range, cofinal.2.2⟩,
      fun i _ x row => cofinal.2.1 x ((range x).mpr ⟨i, row⟩)⟩
  have club := Ideal.oc_normal_range_club_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) cf normal.2 range
  have inside : M.MemberSubset stage.generator_range stage.U :=
    fun x hx => ((height x).mp (cofinal.2.1 x hx)).1
  have ordinals : ∀ x, M.mem x stage.generator_range → M.IsOrdinal x :=
    fun x hx => ((height x).mp (cofinal.2.1 x hx)).2
  obtain_dep ⟨e, empty, ew⟩ := hw.1.1
  have sameEmpty := (ZFC.models_zf_l ZC).1.eq_of_same_members source.B e
    (fun x => iff_of_false (source.empty x) (empty x))
  have bw : M.mem source.B ω := sameEmpty.symm ▸ ew
  have bU := ((height source.B).mp (cover source.B bw)).1
  obtain_dep ⟨c, R, model, membership⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) (X := stage.U) ⟨source.B, bU⟩
  have smem : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c stage.U R := ⟨model, membership⟩
  have standard := (std_omega_acc_iff_l (ZF.modelsKP (ZFC.models_zf_l ZC)) hw).mp (wf.apply ω)
  have ind := sharp_devlin_indiscernible_internal_l (hn := stage.nonempty)
    (ZFC.models_zf_l ZC) hw standard tr smem bU source.empty inside (sharp_devlin_generated_stage_indiscernible_l wf shift a)
  obtain_dep ⟨real, code⟩ := sharp_pure_real_exists_l (ZFC.models_zf_l ZC) ω stage.U R stage.generator_range
  have agrees {n : Nat} (φ : Formula 0 n) (closed : φ.FreeClosed) :
      Sharp_formula_truth_d (ZFC.models_zf_l ZC) ω real φ ↔ Sharp_formula_truth_d (ZFC.models_zf_l ZC) ω source.real φ := by
    obtain_dep ⟨nums, num⟩ := wt_collect_l (fun i : Fin n => num_exists_l (ZF.modelsKP (ZFC.models_zf_l ZC)) i.val)
    let names (i : Fin n) : (fun a : M.Domain => {x : M.Domain // M.mem x a}) a.val := ⟨nums i, cover _ (num_mem_l (ZFC.models_zf_l ZC).1 hw (num i))⟩
    have grow (i j : Fin n) (ij : i < j) : M.mem (names i).val (names j).val :=
      num_lt_l (ZFC.models_zf_l ZC).1 (num i) (num j) ij
    let instanceAt : Sharp_formula_instance_m (M := M) a.val := ⟨n, φ, closed, names, grow⟩
    let bottom : stage.model.Domain := ⟨source.B, bU⟩
    let ρ : Env stage.model n := ⟨fun i => stage.generator (names i), fun _ => bottom⟩
    have rows (i : Fin n) (j : M.Domain) (hj : Num_d i.val j) :
        Rd_entry_d j (ρ.bound i).val stage.generator_graph := by
      rw [num_unique_l (ZFC.models_zf_l ZC).1 hj (num i)]
      exact (stage.generator_graph_read _ _).mpr ⟨(names i).property, rfl⟩
    exact (code.formula_truth_l (hn := stage.nonempty) (ZFC.models_zf_l ZC) hw smem inside bU ind cover fn normal.1
      φ closed ρ rows).trans (stage.truth instanceAt bottom).symm
  have sourceTransitive := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) source.layer.2
  have sameReal := sharp_pure_real_eq_of_formula_truth_l (ZFC.models_zf_l ZC) hw wf code source.code smem source.src
    tr sourceTransitive inside source.inside bU source.weak.point ind source.indiscernible
    cover source.cover fn source.enumeration normal.1 source.increasing agrees
  obtain_dep ⟨A, defLayer⟩ := jpdef_value_exists_l (ZFC.models_zf_l ZC) lp_set_membership_schema
    (lp_set_membership_env_l source.B) ω oa
  have level := sharp_devlin_def_jensen_layer_l ZC hw wf a.property source.empty defLayer
  have sameLayer := jh_value_unique_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) level stage.layer
  exact ⟨sameLayer ▸ defLayer, bij, normal.1, club, uncountable, inside, ordinals,
    shift.generator_graph_read_l a, shift.generator_stage_range_l a,
    c, R, smem, bU, ind, sameReal ▸ code⟩

end YesMetaZFC.SetTheory.InnerModel
