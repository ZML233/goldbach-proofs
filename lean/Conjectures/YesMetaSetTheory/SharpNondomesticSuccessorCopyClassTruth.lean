import Conjectures.YesMetaSetTheory.SharpNondomesticClassCutSemantics.TopExtenderClassUnion
import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderStageCopy
import Conjectures.YesMetaSetTheory.SharpNondomesticSuccessorCopyClassTruth.TopExtenderSuccessorCopy
import Conjectures.YesMetaSetTheory.SharpNondomesticSuccessorCopyClassTruth.TopExtenderClassCopy

theorem Conjectures.YesMetaSetTheory.SharpNondomesticSuccessorCopyClassTruth :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let StageIndex := {i : M.Domain // M.IsOrdinal i}
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  (∀ {ω c₀ α T Q G E C i k i₁ k₁ κ μ σ f g c d c₁ d₁ X R Y S P W P' W' : M.Domain}
    (history : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α) (si : M.SuccessorOf i₁ i) (sk : M.SuccessorOf k₁ k)
    (base : YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i k σ)
    (left : YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i i₁ f)
    (right : YesMetaZFC.SetTheory.LargeCardinal.It_map_d G k k₁ g)
    (ia : entry i κ C) (kb : entry k μ C) (ic : entry i c Q) (kd : entry k d Q)
    (ic₁ : entry i₁ c₁ Q) (kd₁ : entry k₁ d₁ Q)
    (mx : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (my : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
    (mp : YesMetaZFC.SetTheory.Internal.Smem_d I c₁ P W)
    (mp' : YesMetaZFC.SetTheory.Internal.Smem_d I d₁ P' W'),
    ∃ t, YesMetaZFC.SetTheory.Internal.Smap_d I ω c₁ d₁ P P' t ∧ entry κ μ t ∧
      ∀ x x' y y', entry x x' σ → entry x y f → entry x' y' g → entry y y' t) ∧
  (∀ {ω c₀ : M.Domain} (h : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_prefix_family_d Z ω c₀)
    (i k i₁ k₁ : StageIndex) (ik : i.val = k.val ∨ M.mem i.val k.val)
    (si : M.SuccessorOf i₁.val i.val) (sk : M.SuccessorOf k₁.val k.val),
    ∃ (t : M.Domain) (move : (h.cut_model_l Z i₁).Domain → (h.cut_model_l Z k₁).Domain),
      YesMetaZFC.SetTheory.Internal.Smap_d I ω (h.stage i₁).code (h.stage k₁).code
        (h.stage i₁).carrier (h.stage k₁).carrier t ∧
      (∀ x, entry x.val (move x).val t) ∧
      YesMetaZFC.SetTheory.Pe_d (M := h.cut_model_l Z i₁) (N := h.cut_model_l Z k₁) move ∧
      entry (h.stage i).critical (h.stage k).critical t ∧
      (∀ x, M.mem x (h.cut Z i) → entry x x t) ∧
      M.mem (h.stage i).critical (h.cut Z i₁)) ∧
  (∀ {ω c₀ : M.Domain} (h : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_prefix_family_d Z ω c₀)
    (i k : StageIndex) (ik : i.val = k.val ∨ M.mem i.val k.val) {n : Nat}
    (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 (n + 1)) (closed : φ.FreeClosed)
    (ρ η : YesMetaZFC.SetTheory.Env (h.class_model_l Z) (n + 1))
    (at_i : (ρ.bound 0).val = (h.stage i).critical)
    (at_k : (η.bound 0).val = (h.stage k).critical)
    (params : ∀ r : Fin n, ρ.bound r.succ = η.bound r.succ ∧ M.mem (ρ.bound r.succ).val (h.cut Z i)),
    YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ φ ↔
      YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies η φ) := by
  intro M Z
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact @YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d.successor_copy_l M Z
  · exact @YesMetaZFC.SetTheory.LargeCardinal.Nd_top_prefix_family_d.successor_cut_copy_l M Z
  · exact @YesMetaZFC.SetTheory.LargeCardinal.Nd_top_prefix_family_d.class_critical_truth_l M Z
