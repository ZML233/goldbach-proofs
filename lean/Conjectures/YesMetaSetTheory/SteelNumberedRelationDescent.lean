import YesMetaZFC.SetTheory.Collapse.RelationSequence
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.RelationCanonicalDescent
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakChallengeRows
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRawChallenge
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakCanonicalChallenge
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRawChallengeReply
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRawMoveRows
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRawMoveTables
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRawRoundInput
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRawRoundHistory

theorem Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω z X R : M.Domain},
    M.IsOmega ω → (∀ x, ¬ M.mem x z) → M.MemberSubset X ω →
    ((¬ YesMetaZFC.SetTheory.Wf_rel_d X R) ↔ ∃ f, YesMetaZFC.SetTheory.InnerModel.Fn0_d ω X f ∧ YesMetaZFC.SetTheory.Wf_desc_d R f) := by
  intro M Z ω z X R hω empty numbered
  constructor
  · intro failure
    obtain ⟨f, run, _⟩ := (YesMetaZFC.SetTheory.wf_least_numeric_descent_exists_unique_l Z hω empty numbered).mp failure
    exact ⟨f, run.descent_l⟩
  · intro ⟨f, ff, desc⟩ wf
    exact YesMetaZFC.SetTheory.wf_no_desc_l Z hω wf ff desc
