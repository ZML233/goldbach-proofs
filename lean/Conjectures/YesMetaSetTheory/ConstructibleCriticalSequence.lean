import YesMetaZFC.Model.SetTheory.ProjectEmbedding
import YesMetaZFC.SetTheory.InnerModel.Jensen.ZF.Model
import YesMetaZFC.SetTheory.Rank
import Conjectures.YesMetaSetTheory.ConstructibleCriticalSequence.Proof

theorem Conjectures.YesMetaSetTheory.ConstructibleCriticalSequence :
    ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF), WellFounded M.mem → ∀ {j : (YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)).Domain → (YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)).Domain}, YesMetaZFC.SetTheory.Pe_d j → (∃ x, j x ≠ x) → ∃ s : Nat → (YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)).Domain, (∀ (a : (YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)).Domain), M.mem a.val (s 0).val → j a = a) ∧ (∀ (n : Nat), M.IsOrdinal (s n).val) ∧ (∀ (n : Nat), s (n + 1) = j (s n)) ∧ ∀ (m n : Nat), m < n → M.mem (s m).val (s n).val :=
  @YesMetaZFC.SetTheory.InnerModel.sharp4L_critical_sequence_l
