import YesMetaZFC.Model.SetTheory.EM.FormulaColoring
import Conjectures.YesMetaSetTheory.SharpFiniteRelativeCodeHistory.FiniteCodeHistory

theorem Conjectures.YesMetaSetTheory.SharpFiniteRelativeCodeHistory :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω zero A₀ length C Xs Bs Hs : M.Domain},
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let row := fun n c X B H =>
    M.PairMember I n c C ∧ M.PairMember I n X Xs ∧
    M.PairMember I n B Bs ∧ M.PairMember I n H Hs
  M.IsOmega ω →
  (∀ x, ¬ M.mem x zero) →
  M.mem length ω → M.mem zero length → M.MemberSubset A₀ ω →
  M.IsSetFunction I C → M.IsSetFunction I Xs → M.IsSetFunction I Bs → M.IsSetFunction I Hs →
  (∀ {s t}, M.mem t length → M.SuccessorOf t s → ∃ c X B H, row s c X B H) →
  ∃ G, M.IsSequenceOfLength I G length ∧ M.PairMember I zero A₀ G ∧
    (∀ {n A}, M.PairMember I n A G → M.MemberSubset A ω) ∧
    ∀ {s t A D c X B H}, M.SuccessorOf t s →
      M.PairMember I s A G → M.PairMember I t D G → row s c X B H →
      ∀ v, M.mem v D ↔ M.mem v ω ∧
        ∃ q n l F r i, M.mem n ω ∧ YesMetaZFC.SetTheory.Internal.Sc_num_d I ω q i ∧
          YesMetaZFC.SetTheory.Oc_pair_d I i n v ∧
          YesMetaZFC.SetTheory.Internal.Sformula_d I ω q l F r ∧
          ∀ p, YesMetaZFC.SetTheory.InnerModel.Fn0_d n H p →
            M.IsIncreasingOrdinalSequence I p n →
            YesMetaZFC.SetTheory.Internal.Mc_truth_d I ω c X B A n q zero p := by
  intro M Z ω zero A₀ length C Xs Bs Hs
  dsimp only
  intro hw empty lengthω zeroIn real funC funX funB funH sources
  obtain ⟨G, history⟩ := YesMetaZFC.SetTheory.InnerModel.sharp_finite_code_history_l Z hw empty lengthω zeroIn real funC funX funB funH sources
  exact ⟨G, history.sequence, history.start, @history.real_row, @history.step⟩
