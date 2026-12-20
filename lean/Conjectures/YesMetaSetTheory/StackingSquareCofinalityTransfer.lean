import YesMetaZFC.SetTheory.Ideal.ClubNormal
import YesMetaZFC.SetTheory.Ideal.CardinalSquare
import Conjectures.YesMetaSetTheory.StackingSquareCofinalityTransfer.CofinalProjection
import Conjectures.YesMetaSetTheory.StackingSquareCofinalityTransfer.CofinalSquare
import Conjectures.YesMetaSetTheory.StackingSquareCofinalityTransfer.CofinalThread

theorem Conjectures.YesMetaSetTheory.StackingSquareCofinalityTransfer :
  ∀ {M : YesMetaZFC.SetTheory.Structure}
  {C : YesMetaZFC.SetTheory.Definitional.Project.OrderedPairConvention}
  (I : C.Interpretation M) (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω κ ν F : M.Domain},
  let coherent := fun (a H : M.Domain) =>
    M.IsSetFunction I H ∧
      (∀ b, M.mem b a → M.IsLimitOrdinal b → ∃ B, M.PairMember I b B H) ∧
      (∀ b B, M.mem b a → M.IsLimitOrdinal b → M.PairMember I b B H →
        YesMetaZFC.SetTheory.Ideal.Oc_club_d b B) ∧
      (∀ b B, M.mem b a → M.PairMember I b B H → ∀ d, M.mem d b →
        YesMetaZFC.SetTheory.Ideal.Oc_acc_d B d →
        ∃ D, M.PairMember I d D H ∧ ∀ x, M.mem x D ↔ M.mem x B ∧ M.mem x d)
  M.IsOmega ω → M.mem ω κ → M.IsRegularCardinal I κ → M.IsCofinality I κ ν →
  coherent ν F → (∀ D, ¬ YesMetaZFC.SetTheory.Ideal.Oc_square_thread_d I ν F D) →
  ∃ G, coherent κ G ∧ ∀ E, ¬ YesMetaZFC.SetTheory.Ideal.Oc_square_thread_d I κ G E := by
  intro M C I Z ω κ ν F coherent hw uncountable regular cofinality square noThread
  have source : YesMetaZFC.SetTheory.Ideal.Oc_coherent_square_d I ν F :=
    ⟨square.1, square.2.1, square.2.2.1, square.2.2.2⟩
  obtain ⟨G, target, hn⟩ :=
    YesMetaZFC.SetTheory.Ideal.stacking_square_cofinality_transfer_l I Z
      hw uncountable regular cofinality source noThread
  exact ⟨G, ⟨target.graph, target.total, target.club, target.cut⟩, hn⟩
