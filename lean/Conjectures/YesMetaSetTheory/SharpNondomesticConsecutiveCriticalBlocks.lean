import Conjectures.YesMetaSetTheory.SharpNondomesticClassCutSemantics.TopExtenderClassUnion
import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderStageCopy
import Conjectures.YesMetaSetTheory.SharpNondomesticConsecutiveCriticalBlocks.TopExtenderBlockCopy
import Conjectures.YesMetaSetTheory.SharpNondomesticConsecutiveCriticalBlocks.TopExtenderFiniteCriticalTuples

theorem Conjectures.YesMetaSetTheory.SharpNondomesticConsecutiveCriticalBlocks :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let StageIndex := {a : M.Domain // M.IsOrdinal a}
  ∀ {ω c₀ : M.Domain} (h : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_prefix_family_d Z ω c₀)
    (i k : Nat → StageIndex)
    (ik : (i 0).val = (k 0).val ∨ M.mem (i 0).val (k 0).val) (n : Nat)
    (left : ∀ j, j < n → M.SuccessorOf (i (j + 1)).val (i j).val)
    (right : ∀ j, j < n → M.SuccessorOf (k (j + 1)).val (k j).val)
    {m : Nat} (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 m) (closed : φ.FreeClosed)
    (ρ η : YesMetaZFC.SetTheory.Env (h.class_model_l Z) m)
    (slots : ∀ r : Fin m,
      (ρ.bound r = η.bound r ∧ M.mem (ρ.bound r).val (h.cut Z (i 0))) ∨
        ∃ j, j < n ∧ (ρ.bound r).val = (h.stage (i j)).critical ∧
          (η.bound r).val = (h.stage (k j)).critical),
    YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ φ ↔
      YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies η φ := by
  intro M Z
  dsimp only
  exact @YesMetaZFC.SetTheory.LargeCardinal.Nd_top_prefix_family_d.class_consecutive_critical_truth_l M Z
