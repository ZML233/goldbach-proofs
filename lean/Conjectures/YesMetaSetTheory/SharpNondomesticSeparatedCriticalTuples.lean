import Conjectures.YesMetaSetTheory.SharpNondomesticConsecutiveCriticalBlocks.TopExtenderFiniteCriticalTuples
import Conjectures.YesMetaSetTheory.SharpNondomesticSeparatedCriticalTuples.TopExtenderSeparatedCriticalTuples

theorem Conjectures.YesMetaSetTheory.SharpNondomesticSeparatedCriticalTuples :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let StageIndex := {a : M.Domain // M.IsOrdinal a}
  ∀ {ω c₀ : M.Domain} (h : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_prefix_family_d Z ω c₀)
    (i k : Nat → StageIndex)
    (ik : (i 0).val = (k 0).val ∨ M.mem (i 0).val (k 0).val) (n : Nat)
    (left : ∀ j, j + 1 < n → M.mem (i j).val (i (j + 1)).val)
    (right : ∀ j, j + 1 < n → M.mem (k j).val (k (j + 1)).val)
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
  exact @YesMetaZFC.SetTheory.LargeCardinal.Nd_top_prefix_family_d.class_separated_critical_truth_l M Z
