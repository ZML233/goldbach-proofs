import Conjectures.YesMetaSetTheory.SharpRealPredicateNormalMeasure.MeasuredRealCriticalQuery
import Conjectures.YesMetaSetTheory.SharpRealPredicateNormalMeasure.MeasuredNamedSupportClass
import Conjectures.YesMetaSetTheory.SharpRealPredicateNormalMeasure.FiniteRelativeMeasuredOrbitTruth

/-! # 同一正规测度下的实数谓词锐锋实例 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (C : M.Models ZFC)

namespace Sharp_relative_measured_window_m

variable {ω κ U a : M.Domain} {source : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U a}
  (window : Sharp_relative_measured_window_m (ZFC.models_zf_l C) source)

/-- 原正规测度给出原窗的全类初等性。原公式的编号及码位在每个实际迭代
    尾窗中的递增元组上读取全 L[a] 的真值，并使用同一个实数迹名称。 -/
theoremₛ read_real_iterated_code_l (above : M.mem ω κ) (T : (ja_model_l (ZFC.models_zf_l C) a).Domain)
    (named : T.val = a) {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed) :
    let L := ja_model_l (ZFC.models_zf_l C) a
    ∃ len q l F r num bit, Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q l F r ∧
      Sc_num_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q num ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) num len bit ∧ M.mem bit ω ∧
      ∀ (k : Nat) (g : Fin n → L.Domain),
        (∀ i, M.mem (g i).val (window.image_iterate_l source.H k)) →
        (∀ i j, i < j → M.mem (g i).val (g j).val) →
        (M.mem bit source.D ↔ lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val a)
          ⟨g, fun _ => T⟩ p) := by
  let L := ja_model_l (ZFC.models_zf_l C) a
  let nx : Nonempty {x // M.mem x source.X} := ⟨⟨a, source.name_mem⟩⟩
  have elementary : Pe_d (sharp_named_layer_class_map_l (ZFC.models_zf_l C) (source.in_class_l (ZFC.models_zf_l C)) (nx := nx)) :=
    source.elementary_of_cofinal_images_l (ZFC.models_zf_l C) (nx := nx) (source.cofinal_self_maps_l C above)
  obtain ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, origin⟩ :=
    source.read_expanded_l (ZFC.models_zf_l C) (nx := nx) p closed
  have truth := window.read_iterated_tail_l elementary window.fixed_code nat p closed origin
  have same : (⟨a, sharp_relative_em_real_in_l (ZFC.models_zf_l C) source.omega source.real⟩ : L.Domain) = T :=
    Subtype.ext named.symm
  refine ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, ?_⟩
  simpa only [same] using truth

/-- 一元原码位由原正规测度对全 L[a] 内的实际真值集判定。
    查询的编号与元数沿用原公式码的编号与元数。 -/
theoremₛ read_real_critical_code_l (above : M.mem ω κ) (T : (ja_model_l (ZFC.models_zf_l C) a).Domain)
    (named : T.val = a) (fixed : window.shift T = T)
    (p : LpExpandedFormula 1) (closed : p.FreeClosed) :
    let L := ja_model_l (ZFC.models_zf_l C) a
    let c := window.critical_orbit_l 0
    let pred (x : L.Domain) := M.mem x.val a
    ∃ (len q l F r num bit : M.Domain) (B : L.Domain),
      Num_d 1 len ∧ Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q l F r ∧ Sc_num_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q num ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) num len bit ∧
      M.mem bit ω ∧
      (∀ x : L.Domain, M.mem x.val B.val ↔ M.mem x.val κ ∧
        lp_expanded_satisfies_l pred ⟨fun _ => x, fun _ => T⟩ p) ∧
      (M.mem bit source.D ↔ M.mem B.val U) ∧
      (M.mem B.val U ↔ lp_expanded_satisfies_l pred ⟨fun _ => c, fun _ => T⟩ p) := by
  let c := window.critical_orbit_l 0
  obtain ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, read⟩ :=
    window.read_real_iterated_code_l C above T named p closed
  obtain ⟨B, members, measureRead⟩ := window.real_critical_truth_set_l C above T named fixed p closed
  have atSeed := read 1 (fun _ => c) (fun _ => window.critical_in_window) (by
    intro i j ordered
    omega)
  exact ⟨len, q, l, F, r, num, bit, B, arity, form, number, pair, nat, members,
    atSeed.trans measureRead.symm, measureRead⟩

end Sharp_relative_measured_window_m

/-- 从给定实数和正规测度构造同一个命名源、原公式实数、实际全类移位与固定迹。
    扩充语言沿该移位保持，原码位解释临界轨道上的任意有限递增元组，且原正规
    测度从全类内分离出的一元真值集读回同一原码。 -/
theoremₛ sharp_relative_measured_real_exists_l {ω κ U a : M.Domain}
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) (above : M.mem ω κ)
    (measure : Nm_measure_d κ U) (real : M.MemberSubset a ω) :
    let L := ja_model_l (ZFC.models_zf_l C) a
    let pred (x : L.Domain) := M.mem x.val a
    ∃ (source : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U a)
      (window : Sharp_relative_measured_window_m (ZFC.models_zf_l C) source) (T : L.Domain),
      T.val = a ∧ (∀ x, M.mem x T.val ↔ M.mem x a ∧ Ja_member_d a x) ∧
      window.shift T = T ∧
      (∀ {n : Nat} (p : LpExpandedFormula n), p.FreeClosed → ∀ ρ : Env L n,
        lp_expanded_satisfies_l pred ρ p ↔ lp_expanded_satisfies_l pred (image_env_l window.shift ρ) p) ∧
      (∀ {n : Nat} (p : LpExpandedFormula n), p.FreeClosed →
        ∃ len q l F r num bit, Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q l F r ∧
          Sc_num_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q num ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) num len bit ∧ M.mem bit ω ∧
          ∀ (k : Nat) (s : Fin n → Fin k), (∀ i j, i < j → s i < s j) →
            (∀ i, M.mem (window.critical_orbit_l (s i).val).val (window.image_iterate_l source.H k)) ∧
            (M.mem bit source.D ↔ lp_expanded_satisfies_l pred
              ⟨fun i => window.critical_orbit_l (s i).val, fun _ => T⟩ p)) ∧
      ∀ (p : LpExpandedFormula 1), p.FreeClosed →
        ∃ (len q l F r num bit : M.Domain) (B : L.Domain),
          Num_d 1 len ∧ Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q l F r ∧ Sc_num_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q num ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) num len bit ∧
          M.mem bit ω ∧
          (∀ x : L.Domain, M.mem x.val B.val ↔ M.mem x.val κ ∧
            lp_expanded_satisfies_l pred ⟨fun _ => x, fun _ => T⟩ p) ∧
          (M.mem bit source.D ↔ M.mem B.val U) ∧
          (M.mem B.val U ↔ lp_expanded_satisfies_l pred
            ⟨fun _ => window.critical_orbit_l 0, fun _ => T⟩ p) := by
  let L := ja_model_l (ZFC.models_zf_l C) a
  obtain ⟨source⟩ := sharp_relative_measured_source_exists_l (ZFC.models_zf_l C) hw card above measure real
  obtain ⟨window⟩ := source.normal_window_l C above
  obtain ⟨V, rank⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) source.limit.1
  obtain ⟨T, named, trace, fixed, _⟩ := window.real_predicate_trace_l C above rank
  refine ⟨source, window, T, named, trace, fixed, ?_, ?_, ?_⟩
  · intro n p closed ρ
    have traceRead (x : L.Domain) : M.mem x.val a ↔ M.mem x.val T.val :=
      ⟨fun hx => (trace x.val).mpr ⟨hx, x.property⟩, fun hx => ((trace x.val).mp hx).1⟩
    exact sharp_ja_trace_truth_l (ZFC.models_zf_l C) T traceRead window.shift window.elementary fixed p closed ρ
  · intro n p closed
    obtain ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, read⟩ :=
      window.read_real_iterated_code_l C above T named p closed
    refine ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, ?_⟩
    intro k s ordered
    have inside (i : Fin n) : M.mem (window.critical_orbit_l (s i).val).val
        (window.image_iterate_l source.H k) := window.critical_orbit_mem_l (s i).isLt
    exact ⟨inside, read k (fun i => window.critical_orbit_l (s i).val) inside
      (fun i j ij => window.critical_orbit_increasing_l (ordered i j ij))⟩
  · exact window.read_real_critical_code_l C above T named fixed

end YesMetaZFC.SetTheory.InnerModel
