import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.NormalSupportClassTail
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.MeasuredNamedLongClass

/-! # 长支撑尾集的同一码位与全类真值 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} {C : M.Models ZFC}

private theorem sharp_named_window_retarget_l {X X' H a a' D D' bit bit' : M.Domain}
    {nx : Nonempty {x // M.mem x X}} {ny : Nonempty {x // M.mem x X'}}
    {ha : M.mem a X} {ha' : M.mem a' X'} {n : Nat} {p : LpExpandedFormula n}
    (carrier : X = X') (name : a = a') (code : D = D') (index : bit = bit')
    (read : Sharp_named_window_bit_d (nx := nx) H a D bit ha p) :
    Sharp_named_window_bit_d (nx := ny) H a' D' bit' ha' p := by
  cases carrier
  cases name
  cases code
  cases index
  exact read

/-- 每个长支撑尾元组都在同一完整相对类中读取原编号及原码位。
    同一个大集像包含每个支撑指标的正规种子。 -/
theoremₛ Sharp_relative_measured_long_layer_m.read_support_tail_class_l
    {ω κ U a ℓ : M.Domain} {source : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U a}
    (target : Sharp_relative_measured_long_layer_m C source ℓ)
    (above : M.mem ω κ) (lim : M.IsLimitOrdinal ℓ)
    {nx : Nonempty {x // M.mem x source.X}} {ny : Nonempty {x // M.mem x target.carrier}}
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed) :
    ∃ H len q l F r num bit, Nm_class_image_d C ω κ ℓ U source.H H ∧
      M.MemberSubset H target.carrier ∧
      (∀ i, M.mem i ℓ → ∃ x, M.mem x H ∧ ¬ M.mem x i) ∧
      Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q l F r ∧ Sc_num_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q num ∧
      Oc_pair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) num len bit ∧ M.mem bit ω ∧
      ∀ g : Fin n → (rt_model_l target.carrier ny).Domain,
        (∀ i, M.mem (g i).val H) → (∀ i j, i < j → M.mem (g i).val (g j).val) →
        (M.mem bit source.D ↔ lp_expanded_satisfies_l
          (fun x : (ja_model_l (ZFC.models_zf_l C) a).Domain => M.mem x.val a)
          (image_env_l (sharp_named_layer_class_map_l (ZFC.models_zf_l C) target.target_in_class_l (nx := ny))
            ⟨g, fun _ => ⟨a, target.name_mem⟩⟩) p) := by
  have card := ed_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) source.limit.1 source.measure.ultra
    source.measure.nonprincipal source.measure.complete
  obtain_dep ⟨V, rank⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) source.limit.1
  obtain_dep ⟨N, W, i, j, elementary, injective, full, _, fixed, _, graph⟩ :=
    nm_support_class_diagonal_l C source.omega card above lim source.measure rank
  let f (x : M.Domain) : M.Domain := i (j x)
  have delta {d : Nat} (φ : Formula 1 d) (cφ : φ.FreeClosed) (dφ : φ.IsDelta0) (ρ : Env M d) :
      Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l (M := M) (N := M) f ρ) φ :=
    (elementary φ cφ ρ).trans (delta0_image_l i injective full dφ (image_env_l j ρ))
  obtain_dep ⟨S, G, D, Q, c, space, funs, stage, diag, ground⟩ := target.support
  have xLive := target.elementary.1.1.input_mem_of_pairMember target.layer_row
  have carrier : f source.X = target.carrier :=
    nm_class_image_ground_agrees_l C source.omega card above lim source.measure
      space funs target.source_transitive target.target_transitive target.target_model
      diag stage ground xLive (graph source.X) target.layer_row
  have cap : M.MemberSubset source.H κ := source.measure.ultra.1.1 source.H source.large
  have sub : M.MemberSubset source.H source.X := fun x hx => ((source.height x).mp (cap x hx)).1
  have imageSub : M.MemberSubset (f source.H) (f source.X) := by
    let ρ : Env M 2 := ⟨Fin.cases source.H (fun _ => source.X), fun _ => source.H⟩
    let φ := Formula.subset (.newest : Term 2) (.bound 1)
    exact (Formula.satisfies_subset_iff (image_env_l (M := M) (N := M) f ρ) .newest (.bound 1)).mp
      ((delta φ (by simp [φ, Formula.subset, Definitional.Formula.FreeClosed]) (.atom ..) ρ).mp
        ((Formula.satisfies_subset_iff ρ .newest (.bound 1)).mpr sub))
  have lowOmega := ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) rank above
  have name : f a = a := fixed a (v_subset_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) rank lowOmega source.real)
  have code : f source.D = source.D :=
    fixed source.D (v_subset_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) rank lowOmega (fun x hx => ((source.code x).mp hx).1))
  have imageTrans : M.TransitiveSet (f source.X) := by
    rw [carrier]
    exact ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l C)) target.layer
  have imageName : M.mem (f a) (f source.X) := by
    rw [name, carrier]
    exact target.name_mem
  let nf : Nonempty {x // M.mem x (f source.X)} := ⟨⟨f a, imageName⟩⟩
  obtain_dep ⟨len, q, l, F, r, num, bit, arity, formulaCode, number, pair, nat, read⟩ :=
    source.read_expanded_l (ZFC.models_zf_l C) (nx := nx) p closed
  have index : f bit = bit := fixed bit (ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) rank (source.limit.1.transitive ω above bit nat))
  have moved := Sharp_named_window_bit_d.image_l (ZFC.models_zf_l C).1 (ZFC.models_zf_l C).1 f delta
    (ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l C)) source.layer) imageTrans sub imageSub (nx := nx) (ny := nf)
    source.name_mem imageName p closed read
  have targetRead : Sharp_named_window_bit_d (nx := ny) (f source.H) a source.D bit target.name_mem p :=
    sharp_named_window_retarget_l carrier name code index moved
  have image := graph source.H
  have seeds := nm_class_image_large_seed_l C source.omega source.limit.1 above lim.1
    source.measure source.large image
  have classElementary : Pe_d (sharp_named_layer_class_map_l (ZFC.models_zf_l C) target.target_in_class_l (nx := ny)) := by
    intro arity φ cφ ρ
    exact target.target_class_elementary_l above lim (ny := ny) (n := arity) φ cφ ρ
  refine ⟨f source.H, len, q, l, F, r, num, bit, image, carrier ▸ imageSub,
    seeds, arity, formulaCode, number, pair, nat, ?_⟩
  intro g inH ordered
  exact (targetRead g inH ordered).trans
    (sharp_named_elementary_layer_class_l (ZFC.models_zf_l C) target.target_in_class_l (ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l C)) target.layer)
      target.name_mem classElementary p closed ⟨g, fun _ => ⟨a, target.name_mem⟩⟩)

end YesMetaZFC.SetTheory.InnerModel
