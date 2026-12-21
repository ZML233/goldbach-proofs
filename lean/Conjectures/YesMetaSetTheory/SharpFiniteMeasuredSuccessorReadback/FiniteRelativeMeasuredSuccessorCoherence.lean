import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorReadback.FiniteRelativeMeasuredStepCoherence

/-! # 两个指定有限后继的独立历史比较 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 三行与四行历史独立生成。两条指定后继在两张图中使用相同实数码和实际全类对角。 -/
theoremₛ Sharp_pure_real_d.measured_two_successors_agree_l {ω κ U X R H A₀ : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω X R H A₀)
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) (above : M.mem ω κ) (measure : Nm_measure_d κ U) :
    ∃ zero one two n m F G A₁ A₂,
      (∀ x, ¬ M.mem x zero) ∧ M.SuccessorOf one zero ∧ M.SuccessorOf two one ∧
      M.SuccessorOf n two ∧ M.SuccessorOf m n ∧
      SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ U zero A₀ n F ∧
      SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ U zero A₀ m G ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F G n ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) one A₁ F ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) two A₂ F ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) one A₁ G ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) two A₂ G ∧
      Nonempty (Sharp_measured_step_agreement_m (ZFC.models_zf_l C) ω κ U zero A₀ A₁ measure) ∧
      Nonempty (Sharp_measured_step_agreement_m (ZFC.models_zf_l C) ω κ U zero A₁ A₂ measure) := by
  obtain ⟨zero, empty, zeroω⟩ := hw.1.1
  obtain ⟨one, nextOne, oneω⟩ := hw.1.2 zero zeroω
  obtain ⟨two, nextTwo, twoω⟩ := hw.1.2 one oneω
  obtain ⟨n, nextN, nω⟩ := hw.1.2 two twoω
  obtain ⟨m, nextM, mω⟩ := hw.1.2 n nω
  have oneIn := (nextN one).mpr (Or.inl nextTwo.predecessor_mem)
  have zeroIn := (nextN zero).mpr (Or.inl ((nextTwo zero).mpr (Or.inl nextOne.predecessor_mem)))
  have lengths : M.MemberSubset n m := fun x hx => (nextM x).mpr (Or.inl hx)
  obtain ⟨F, G, short, long, cut⟩ :=
    code.measured_history_restriction_l (ZFC.models_zf_l C) hw card above measure empty nω mω zeroIn lengths
  obtain ⟨A₁, rowOne⟩ := (short.sequence.2.2 one).mp oneIn
  obtain ⟨A₂, rowTwo⟩ := (short.sequence.2.2 two).mp nextN.predecessor_mem
  obtain ⟨_, rowOneG, first⟩ :=
    short.step_agree_l C long cut hw card above measure empty nextOne short.start rowOne
  obtain ⟨_, rowTwoG, second⟩ :=
    short.step_agree_l C long cut hw card above measure empty nextTwo rowOne rowTwo
  exact ⟨zero, one, two, n, m, F, G, A₁, A₂, empty, nextOne, nextTwo, nextN, nextM,
    short, long, cut, rowOne, rowTwo, rowOneG, rowTwoG, first, second⟩

end YesMetaZFC.SetTheory.InnerModel
