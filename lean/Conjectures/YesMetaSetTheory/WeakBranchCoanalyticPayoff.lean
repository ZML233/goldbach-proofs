import YesMetaZFC.SetTheory.Descriptive.Analytic.Code
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Enumeration
import Conjectures.YesMetaSetTheory.WeakBranchCoanalyticPayoff.WeakPayoffCoanalytic
import Conjectures.YesMetaSetTheory.WeakBranchCoanalyticPayoff.WeakPayoffInnerModel
import Conjectures.YesMetaSetTheory.WeakBranchCoanalyticPayoff.WeakBranchPayoff

theorem Conjectures.YesMetaSetTheory.WeakBranchCoanalyticPayoff :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω B T F : M.Domain},
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
    YesMetaZFC.SetTheory.InnerModel.Relative.Lr_seed_d Z ω B T →
    YesMetaZFC.SetTheory.Fseq_space_d I ω ω F →
    M.CardinalLessOrEqual I F ω →
    ∃ J z o U, YesMetaZFC.SetTheory.Descriptive.Npair_d I ω J ∧
      M.mem z ω ∧ M.mem o ω ∧ o ≠ z ∧ YesMetaZFC.SetTheory.InnerModel.Relative.Lr_d Z U ∧
      YesMetaZFC.SetTheory.Descriptive.Coan_d I ω F B J U ∧
      (∀ w, M.mem w U → M.mem w B) ∧
      (∀ {X R : M.Domain}, M.CardinalLessOrEqual I X ω →
        ∃ e w, M.IsSetInjectionFromTo I e X ω ∧ M.mem w B ∧
          (∀ i, (∃ k, M.mem k ω ∧ YesMetaZFC.SetTheory.Descriptive.Np_d I J z i k ∧ M.PairMember I k o w) ↔
            ∃ x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x i e) ∧
          (∀ x y i j, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x i e → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y j e →
            ((∃ l, M.mem l ω ∧ YesMetaZFC.SetTheory.Descriptive.Np_d I J i j l ∧
                ∃ k, M.mem k ω ∧ YesMetaZFC.SetTheory.Descriptive.Np_d I J o l k ∧ M.PairMember I k o w) ↔
              YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y R)) ∧
          (YesMetaZFC.SetTheory.Wf_rel_d X R ↔ M.mem w U)) ∧
      ∀ {α τ Q G Cb E : M.Domain}, YesMetaZFC.SetTheory.LargeCardinal.It_diagram_d I ω α τ Q G → YesMetaZFC.SetTheory.LargeCardinal.It_branch_d α τ Cb →
        M.CardinalLessOrEqual I Cb ω → YesMetaZFC.SetTheory.LargeCardinal.Ja_enum_d I ω α Q E →
        ∃ L A p H R q C S e w, YesMetaZFC.SetTheory.LargeCardinal.It_system_d Cb L Q G A p H R ∧
          YesMetaZFC.SetTheory.Internal.Di_limit_d A p H R q C S ∧ YesMetaZFC.SetTheory.Internal.Di_classes_d A H q ∧
          M.IsSetInjectionFromTo I e C ω ∧ M.mem w B ∧
          (∀ i, (∃ k, M.mem k ω ∧ YesMetaZFC.SetTheory.Descriptive.Np_d I J z i k ∧ M.PairMember I k o w) ↔
            ∃ a c, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a c q ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d c i e) ∧
          (∀ a b c d i j, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a c q → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b d q →
            YesMetaZFC.SetTheory.InnerModel.Rd_entry_d c i e → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d d j e →
            ((∃ l, M.mem l ω ∧ YesMetaZFC.SetTheory.Descriptive.Np_d I J i j l ∧
                ∃ k, M.mem k ω ∧ YesMetaZFC.SetTheory.Descriptive.Np_d I J o l k ∧ M.PairMember I k o w) ↔
              YesMetaZFC.SetTheory.Internal.Di_rel_d p H R a b)) ∧
          (YesMetaZFC.SetTheory.Wf_rel_d C S ↔ M.mem w U) := by
  intro M Z ω B T F I seed words countWords
  obtain ⟨J, z, o, U, pair, hz, ho, distinct, inner, payoff, _⟩ :=
    YesMetaZFC.SetTheory.LargeCardinal.lr_di_limit_real_payoff_l Z seed
  refine ⟨J, z, o, U, pair, hz, ho, distinct, inner, ?_,
    fun w hw => ((payoff w).mp hw).1, ?_, ?_⟩
  · exact YesMetaZFC.SetTheory.LargeCardinal.wlp_payoff_coanalytic_l
      Z seed.1 words countWords pair hz ho payoff
  · intro X R countX
    exact YesMetaZFC.SetTheory.LargeCardinal.wlp_countable_rel_payoff_l
      Z seed.1 pair hz ho distinct (R := R) countX payoff
  · intro α τ Q G Cb E diagram branch count enum
    exact YesMetaZFC.SetTheory.LargeCardinal.it_branch_real_payoff_l
      Z seed.1 pair hz ho distinct diagram branch count enum payoff
