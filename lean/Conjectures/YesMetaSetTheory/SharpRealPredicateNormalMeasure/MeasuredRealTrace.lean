import Conjectures.YesMetaSetTheory.SharpBoundedPredicateTraceAndCode.BoundedPredicateShift
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorReadback.MeasuredNamedWindow

/-! # 实数谓词在原正规测度窗中就是全局迹 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (C : M.Models ZFC)

namespace Sharp_relative_measured_window_m

variable {ω κ U a : M.Domain} {source : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U a}
  (window : Sharp_relative_measured_window_m (ZFC.models_zf_l C) source)

/-- 原实数的每个成员已在全相对类中。由通用低秩迹定理得到的命名集合
    恰是原实数，且通用迹的映射与原窗里的正规对角逐点同一。 -/
theorem real_predicate_trace_l (above : M.mem ω κ) {V : M.Domain} (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ V) :
    let L := ja_model_l (ZFC.models_zf_l C) a
    ∃ T : L.Domain,
      T.val = a ∧
      (∀ x, M.mem x T.val ↔ M.mem x a ∧ Ja_member_d a x) ∧
      window.shift T = T ∧
      ∀ x : L.Domain, M.mem x.val V → window.shift x = x := by
  let L := ja_model_l (ZFC.models_zf_l C) a
  have below : M.mem a V := v_subset_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) rank (ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) rank above) source.real
  obtain ⟨T, e, trace, _, _, _, fixed, low, diagonal, _⟩ :=
    sharp_ja_bounded_measure_trace_l C source.omega above source.limit.1 source.measure rank below
  have sameName : T.val = a := (ZFC.models_zf_l C).1.eq_of_same_members T.val a fun x =>
    (trace x).trans ⟨And.left, fun hx => ⟨hx, ja_member_ordinal_l (ZFC.models_zf_l C) a
      (source.omega.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l C)) x (source.real x hx))⟩⟩
  have sameShift : window.shift = e := funext fun x =>
    Subtype.ext ((window.action x).trans
      (Nu_diagonal_value_d.unique_l (window.diagonal x.val) (diagonal x)))
  exact ⟨T, sameName, trace, sameShift.symm ▸ fixed, sameShift.symm ▸ low⟩

/-- 在原窗自己的正规对角上，临界种子恰好识别原测度的全部大集。
    反向利用原背景中的实际补集，并沿同一对角保存不交性。 -/
theoremₛ real_seed_measure_l (above : M.mem ω κ) {X : M.Domain}
    (subset : M.MemberSubset X κ) : M.mem X U ↔ M.mem κ (window.image X) := by
  obtain ⟨V, rank⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) source.limit.1
  obtain ⟨i, j, _, _, _, _, _, _, diagonal, seeded⟩ :=
    nu_normal_collapsed_diagonal_read_l C source.measure.ultra source.omega above source.limit.1
      source.measure.nonprincipal source.measure.complete source.measure.normal rank
  have largeSeed (A : M.Domain) (large : M.mem A U) : M.mem κ (window.image A) :=
    (Nu_diagonal_value_d.unique_l (diagonal A) (window.diagonal A)) ▸ seeded A large
  refine ⟨largeSeed X, ?_⟩
  intro hit
  obtainₛ P, power := ⟪𝒫(κ)⟫
  obtainₛ Y, complement := ⟪x ∈ κ | x ∉ X⟫
  rcases FilterZF.maximal_decides_d (ZF.modelsKP (ZFC.models_zf_l C)) power source.measure.ultra subset complement with inU | complementInU
  · exact inU
  · let ρ : Env M 2 := ⟨Fin.cases Y (fun _ => X), fun _ => Y⟩
    let φ : Formula 1 2 := Formula.forallMem .newest (.neg (.mem .newest (.bound 2)))
    have closed : φ.FreeClosed := (Formula.forallMem_freeClosed _ _).mpr ⟨rfl, rfl, rfl⟩
    have bounded : φ.IsDelta0 := .forallMem _ (.neg (.mem ..))
    have truth : Formula.satisfies ρ φ := by
      simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff]
      exact fun x hx => ((complement x).mp hx).2
    have transported := (window.delta φ closed bounded ρ).mp truth
    simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_neg_iff,
      Formula.satisfies_mem_iff] at transported
    exact (transported κ (largeSeed Y complementInU) hit).elim

/-- 在全 L[a] 中，原测度在可构造的 κ 子集上的限制由同一个全类自嵌入读取。 -/
theorem real_class_measure_l (above : M.mem ω κ) (X : (ja_model_l (ZFC.models_zf_l C) a).Domain)
    (subset : M.MemberSubset X.val κ) : M.mem X.val U ↔ M.mem κ (window.shift X).val := by
  rw [window.action]
  exact window.real_seed_measure_l C above subset

end Sharp_relative_measured_window_m
end YesMetaZFC.SetTheory.InnerModel
