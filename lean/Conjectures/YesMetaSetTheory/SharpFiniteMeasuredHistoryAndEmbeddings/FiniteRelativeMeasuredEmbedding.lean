import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredHistoryAndEmbeddings.FiniteRelativeMeasuredHistory
import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.PureFormulaReal
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredHistoryAndEmbeddings.NormalMeasureEmbedding

/-! # 两个实际有限后继及其命名 Jensen 类自嵌入 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}}

/-- 原测度基数是临界点，原实数固定，且保持命名谓词语言的真值。 -/
def Sharp_measured_real_embedding_d (Z : M.Models ZF) (κ a : M.Domain) : Prop :=
  let L := ja_model_l Z a
  ∃ (e : L.Domain → L.Domain) (critical named : L.Domain),
    critical.val = κ ∧ named.val = a ∧ Pe_d (M := L) (N := L) e ∧ M.mem κ (e critical).val ∧
    (∀ x : L.Domain, M.mem x.val κ → e x = x) ∧ e named = named ∧
    ∀ {n} (p : LpExpandedFormula n), p.FreeClosed → ∀ ρ : Env L n,
      lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val a) ρ p ↔
        lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val a) (image_env_l e ρ) p

variable (C : M.Models ZFC)

/-- 直接在测度源所命名的全 Jensen 类上取原测度自嵌入。 -/
theoremₛ Sharp_relative_measured_source_m.normal_embedding_l {ω κ U a : M.Domain}
    (source : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U a) (above : M.mem ω κ) :
    Sharp_measured_real_embedding_d (ZFC.models_zf_l C) κ a := by
  let L := ja_model_l (ZFC.models_zf_l C) a
  let critical : L.Domain := ⟨κ, ja_member_ordinal_l (ZFC.models_zf_l C) a source.limit.1⟩
  let named : L.Domain := ⟨a, sharp_relative_em_real_in_l (ZFC.models_zf_l C) source.omega source.real⟩
  obtain ⟨e, elem, moved, fixed, keepName, expanded⟩ :=
    sharp_ja_real_normal_measure_l C source.omega above source.limit.1 source.measure source.real
  exact ⟨e, critical, named, rfl, rfl, elem, moved, fixed, keepName, @expanded⟩

/-- 相邻两行给出同一个实际测度源、后继码及该源所命名的全类自嵌入。 -/
theoremₛ SharpMeasuredCodeHistory_d.normal_embedding_step_l
    {ω κ U zero A₀ length F s t a D : M.Domain}
    (history : SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ U zero A₀ length F)
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) (above : M.mem ω κ) (measure : Nm_measure_d κ U)
    (empty : ∀ x, ¬ M.mem x zero) (next : M.SuccessorOf t s)
    (prior : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) s a F) (row : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) t D F) :
    ∃ source : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U a,
      source.B = zero ∧ source.D = D ∧ Sharp_measured_real_embedding_d (ZFC.models_zf_l C) κ a := by
  obtain ⟨source, base, code⟩ := history.measured_step_l (ZFC.models_zf_l C) hw card above measure empty next prior row
  exact ⟨source, base, code, source.normal_embedding_l C above⟩

/-- 从一个实数开始的实际三行历史。每条后继边保留自己的源和命名自嵌入。 -/
theoremₛ sharp_measured_two_successors_l {ω κ U A₀ : M.Domain}
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) (above : M.mem ω κ) (measure : Nm_measure_d κ U)
    (real : M.MemberSubset A₀ ω) :
    ∃ zero one two length F A₁ A₂,
      (∀ x, ¬ M.mem x zero) ∧ M.SuccessorOf one zero ∧ M.SuccessorOf two one ∧ M.SuccessorOf length two ∧
      SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ U zero A₀ length F ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) one A₁ F ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) two A₂ F ∧
      ∃ (first : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U A₀)
        (second : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U A₁),
        first.B = zero ∧ second.B = zero ∧ first.D = A₁ ∧ second.D = A₂ ∧
        Sharp_measured_real_embedding_d (ZFC.models_zf_l C) κ A₀ ∧ Sharp_measured_real_embedding_d (ZFC.models_zf_l C) κ A₁ := by
  obtain ⟨zero, empty, zeroω⟩ := hw.1.1
  obtain ⟨one, nextOne, oneω⟩ := hw.1.2 zero zeroω
  obtain ⟨two, nextTwo, twoω⟩ := hw.1.2 one oneω
  obtain ⟨length, nextLength, lengthω⟩ := hw.1.2 two twoω
  have oneIn := (nextLength one).mpr (Or.inl nextTwo.predecessor_mem)
  have zeroIn := (nextLength zero).mpr (Or.inl ((nextTwo zero).mpr (Or.inl nextOne.predecessor_mem)))
  obtain ⟨F, history⟩ := sharp_measured_code_history_l (ZFC.models_zf_l C) hw card above measure empty lengthω zeroIn real
  obtain ⟨A₁, rowOne⟩ := (history.sequence.2.2 one).mp oneIn
  obtain ⟨A₂, rowTwo⟩ := (history.sequence.2.2 two).mp nextLength.predecessor_mem
  obtain ⟨first, baseOne, codeOne, embedOne⟩ :=
    history.normal_embedding_step_l C hw card above measure empty nextOne history.start rowOne
  obtain ⟨second, baseTwo, codeTwo, embedTwo⟩ :=
    history.normal_embedding_step_l C hw card above measure empty nextTwo rowOne rowTwo
  exact ⟨zero, one, two, length, F, A₁, A₂, empty, nextOne, nextTwo, nextLength, history, rowOne, rowTwo,
    first, second, baseOne, baseTwo, codeOne, codeTwo, embedOne, embedTwo⟩

/-- 已有纯公式锐锋码可直接作为三行内部历史的底行。 -/
theoremₛ Sharp_pure_real_d.measured_two_successors_l {ω κ U X R H A₀ : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω X R H A₀)
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) (above : M.mem ω κ) (measure : Nm_measure_d κ U) :
    ∃ zero one two length F A₁ A₂,
      (∀ x, ¬ M.mem x zero) ∧ M.SuccessorOf one zero ∧ M.SuccessorOf two one ∧ M.SuccessorOf length two ∧
      SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ U zero A₀ length F ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) one A₁ F ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) two A₂ F ∧
      ∃ (first : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U A₀)
        (second : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U A₁),
        first.B = zero ∧ second.B = zero ∧ first.D = A₁ ∧ second.D = A₂ ∧
        Sharp_measured_real_embedding_d (ZFC.models_zf_l C) κ A₀ ∧ Sharp_measured_real_embedding_d (ZFC.models_zf_l C) κ A₁ :=
  sharp_measured_two_successors_l C hw card above measure (fun v hv => ((code v).mp hv).1)

end YesMetaZFC.SetTheory.InnerModel
