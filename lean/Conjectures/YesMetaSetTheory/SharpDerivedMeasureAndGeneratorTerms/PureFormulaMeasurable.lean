import YesMetaZFC.SetTheory.InnerModel.Jensen.Separation
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.PureFormulaCollapse

/-! # 可测基数给出的零锐锋纯公式源 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 实际 Jensen 层中的空参数测度源。蓝图、弱 Skolem 图及纯公式实数共用同一源层。 -/
structure Sharp_measurable_source_m (ω κ : M.Domain) where
  a : M.Domain
  X : M.Domain
  B : M.Domain
  c : M.Domain
  R : M.Domain
  U : M.Domain
  H : M.Domain
  E : M.Domain
  T : M.Domain
  J : M.Domain
  Δ : M.Domain
  real : M.Domain
  omega : M.IsOmega ω
  cardinal : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ
  above : M.mem ω κ
  layer : J_d a X
  ordinals : M.MemberSubset κ X
  empty : ∀ x, ¬ M.mem x B
  src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R
  measure : Nm_measure_d κ U
  large : M.mem H U
  enumeration : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E κ H
  increasing : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E κ
  indiscernible : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H
  weak : ∃ C S D K, Wsk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B C S T D K
  family : ∃ C Q S P T' A F, Mc_family_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ c X B B C Q S P T' J A F
  blueprint : Bp_set_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H J Δ
  code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω X R H real

/-- 在包含 κ 的全部元素的指定 Jensen 层中，正规测度给出长度 κ 的不可分辨枚举，
    源公式真值给出空参数蓝图与纯公式实数。 -/
theoremₛ sharp_measurable_source_at_layer_l {ω κ a X : M.Domain}
    (hw : M.IsOmega ω) (meas : Measurable_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ)
    (layer : J_d a X) (ordinals : M.MemberSubset κ X) :
    ∃ source : Sharp_measurable_source_m ZC ω κ, source.a = a ∧ source.X = X := by
  obtain_dep ⟨ω', _, hw', wκ, _⟩ := meas.2
  have eq := hw'.eq_l (ZFC.models_zf_l ZC).1 hw
  have above : M.mem ω κ := eq ▸ wκ
  obtain_dep ⟨B, empty, bω⟩ := hw.1.1
  have bX : M.mem B X := ordinals B (meas.1.1.transitive ω above B bω)
  obtain_dep ⟨c, R, smdl, mem⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) ⟨B, bX⟩
  have self : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω := ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (fun _ h => h)
  have inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω := ⟨ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw, self⟩
  have small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) B ω :=
    ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (fun x hx => (empty x hx).elim)
  obtain_dep ⟨U, H, E, Cf, Q, Sf, P, Tf, J, A, Ff, Δ,
      ultra, nonprincipal, complete, normal, large, enumeration, increasing, ind, family, bp⟩ :=
    bp_measurable_exists_l (ZFC.models_zfdc_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hw meas above inf c X B B small
  obtain_dep ⟨C, S, T, D, K, weak⟩ := wsk_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw c bX
  obtain_dep ⟨real, code⟩ := sharp_pure_real_exists_l (ZFC.models_zf_l ZC) ω X R H
  exact ⟨{
    a := a
    X := X
    B := B
    c := c
    R := R
    U := U
    H := H
    E := E
    T := T
    J := J
    Δ := Δ
    real := real
    omega := hw
    cardinal := meas.1
    above := above
    layer := layer
    ordinals := ordinals
    empty := empty
    src := ⟨smdl, mem⟩
    measure := ⟨ultra, nonprincipal, complete, normal⟩
    large := large
    enumeration := enumeration
    increasing := increasing
    indiscernible := ind
    weak := ⟨C, S, D, K, weak⟩
    family := ⟨Cf, Q, Sf, P, Tf, A, Ff, family⟩
    blueprint := bp
    code := code
  }, rfl, rfl⟩

/-- 含 κ 的实际 Jensen 层也给出测度源，同时保留 κ 在该层中的成员见证。 -/
theoremₛ sharp_measurable_source_containing_l {ω κ : M.Domain}
    (hw : M.IsOmega ω) (meas : Measurable_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ) :
    ∃ source : Sharp_measurable_source_m ZC ω κ, M.mem κ source.X := by
  let kpi := ZF.models_kpi_l (ZFC.models_zf_l ZC)
  obtain_dep ⟨a, X, layer, κmem⟩ := l_ordinal_l kpi meas.1.1
  have ordinals := jh_value_transitive_l kpi layer.2 κ κmem
  obtain_dep ⟨source, _, same⟩ := sharp_measurable_source_at_layer_l ZC hw meas layer ordinals
  exact ⟨source, same.symm ▸ κmem⟩

theoremₛ sharp_measurable_source_exists_l {ω κ : M.Domain}
    (hw : M.IsOmega ω) (meas : Measurable_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ) :
    Nonempty (Sharp_measurable_source_m ZC ω κ) :=
  (sharp_measurable_source_containing_l ZC hw meas).elim fun source _ => ⟨source⟩

/-- 原测度一集在 κ 中严格共尾。 -/
theoremₛ Sharp_measurable_source_m.cofinal_l {ω κ : M.Domain}
    (source : Sharp_measurable_source_m ZC ω κ) : M.IsCofinalSubset source.H κ := by
  have cap := source.measure.ultra.1.1 source.H source.large
  have next := nm_large_unbounded_l (ZFC.models_zf_l ZC) source.cardinal.1 source.measure.ultra
    source.measure.nonprincipal source.measure.complete source.large
  have lim : M.IsLimitOrdinal κ := ⟨source.cardinal.1, ⟨ω, source.above⟩, fun x hx =>
    (next x hx).imp fun y hy => ⟨cap y hy.1, hy.2⟩⟩
  exact ⟨lim, cap, fun x => ⟨next x, fun ⟨y, hy, xy⟩ => source.cardinal.1.transitive y (cap y hy) x xy⟩⟩

/-- 原递增图的每个无限初段仍读取同一个纯公式实数。两次限制产生实际初段图，
    其中的 ω 长初段提供全部内部有限读码元组。 -/
theoremₛ Sharp_measurable_source_m.initial_real_l {ω κ α : M.Domain}
    (source : Sharp_measurable_source_m ZC ω κ) (oa : M.IsOrdinal α)
    (sub : M.MemberSubset α κ) (infinite : M.MemberSubset ω α) :
    ∃ L f, Bp_initial_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) source.E α L ∧ M.MemberSubset L source.H ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) f source.E α ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) f α L ∧
      M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) f α ∧ Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.X source.R L source.real := by
  obtain_dep ⟨L, f, initial, inside, restrict, enum, inc⟩ :=
    bp_initial_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) oa sub source.enumeration.1.1 source.increasing
  obtain_dep ⟨W, e, _, WL, _, eW, ei⟩ :=
    bp_initial_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) (source.omega.isOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC))) infinite enum.1.1 inc
  obtain_dep ⟨_, _, _, _, weak⟩ := source.weak
  have cap := source.measure.ultra.1.1 source.H source.large
  have HX : M.MemberSubset source.H source.X := fun x hx => source.ordinals x (cap x hx)
  have code := source.code.window_l (ZFC.models_zf_l ZC) source.omega source.src.1 HX weak.point
    source.indiscernible inside (eW.1.1.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) WL) ei
  exact ⟨L, f, initial, inside, restrict, enum, inc, code⟩

/-- 同一个实数读出任意无限目标序型的公式真值。实际商图、坍塌图及逐项复合
    随对应的 Jensen 传递载体一并给出。 -/
theoremₛ Sharp_measurable_source_m.stretch_internal_collapse_l {ω κ α : M.Domain}
    (source : Sharp_measurable_source_m ZC ω κ) (wf : WellFounded M.mem)
    (oa : M.IsOrdinal α) (infinite : M.MemberSubset ω α) :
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
          (∀ a l w s, M.mem a F → KPair_d M a l w → Bl_code_d (ZFC.models_zf_l ZC) o p l w s →
            Rd_entry_d a (j (qM.term s)).val g) ∧
          ∀ (φ : Sharp_formula_instance_m (M := M) α) (z : (rt_model_l U nu).Domain),
            Sharp_formula_truth_d (ZFC.models_zf_l ZC) ω source.real φ.formula ↔
            (Definitional.Semantics.satisfies Semantics.interpretation) (⟨fun i => j (qM.term (.gen (.inr (φ.names i)))), fun _ => z⟩ :
              Env (rt_model_l U nu) φ.arity) φ.formula := by
  obtain_dep ⟨C, S, D, K, weak⟩ := source.weak
  obtain_dep ⟨Cf, Q, Sf, P, Tf, Af, Ff, family⟩ := source.family
  have cap : M.MemberSubset source.H κ := source.measure.ultra.1.1 source.H source.large
  have HX : M.MemberSubset source.H source.X := fun x hx => source.ordinals x (cap x hx)
  have BX : M.MemberSubset source.B source.X := fun x hx => (source.empty x hx).elim
  exact Sharp_pure_real_d.stretch_internal_collapse_l ZC (θ := κ) (κ := κ)
    source.code source.omega wf source.cardinal source.above source.layer.1 source.layer.2
    source.cardinal.1 oa infinite source.enumeration.1.1 source.increasing
    source.src weak BX HX source.ordinals cap family source.blueprint source.indiscernible

end YesMetaZFC.SetTheory.InnerModel
