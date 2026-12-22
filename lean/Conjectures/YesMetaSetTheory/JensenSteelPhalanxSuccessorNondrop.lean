import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOverflow
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorNondrop.PhalanxDegreeRepresentativeBound
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorNondrop.PhalanxSuccessorNondrop

theorem Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorNondrop :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let pair := YesMetaZFC.SetTheory.KPair_d M
  let fn := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
  let membership := YesMetaZFC.SetTheory.Internal.Smem_d I
  let layer := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  ∀ {ω Ω T Q E Applied Degrees D i s k c b b₀ d p κ L F degree
      P V X U O R Y S N ix maps rel q C W e : M.Domain},
    M.IsOmega ω →
    ((M.mem degree ω ∨ degree = ω) ∧
      (∀ a u B, M.mem u N → pair u a B →
        ∃ n domain filter graphs projection classes,
          M.mem n ω ∧ fn n L a ∧
          YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n domain ∧
          entry a filter F ∧ YesMetaZFC.SetTheory.FilterZF.Base_d (ℳ := M) domain filter ∧
          YesMetaZFC.SetTheory.Internal.Rp_map_d I domain X filter graphs projection classes ∧
          ∀ v H, M.mem v N → pair v a H → M.mem H classes) ∧
      (((∀ x, ¬ M.mem x degree) ∧ ∀ u a B, M.mem u N → pair u a B →
        ∃ f, M.mem f B ∧ M.mem f X) ∨
      ((∃ x, M.mem x degree) ∧
        ∃ eval, M.IsSetFunction I eval ∧
          ∀ u a B, M.mem u N → pair u a B →
            ∃ f w code τ x m, M.mem f B ∧ pair w a code ∧ pair code τ x ∧
              M.mem m ω ∧ fn m ω τ ∧ M.mem x X ∧ entry w f eval)) ∧
      (∀ u, M.mem u N → ∃ a B, pair u a B)) →
    YesMetaZFC.SetTheory.Internal.Di_limit_d N ix maps rel q C W →
    M.IsSetBijectionFromTo I e C Y →
    (∀ χ : M.Domain, M.IsInfiniteCardinal I ω χ →
      M.CardinalLessOrEqual I L χ → M.CardinalLessOrEqual I X χ →
      M.CardinalLessOrEqual I Y χ) ∧
    (M.IsUncountableCardinal I ω Ω →
      (M.SuccessorOf s i ∧ YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T k s ∧
        entry i c Q ∧ entry k b Q ∧ entry s b₀ Applied ∧ entry s d Q ∧ entry i p E ∧
        YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ L F ∧ entry s degree Degrees ∧
        (M.mem s D ↔ b₀ ≠ b)) →
      membership c O R → M.TransitiveSet O →
      membership b P V → membership b₀ X U → membership d Y S →
      YesMetaZFC.SetTheory.LargeCardinal.It_local_d I ω O R κ L F →
      (∀ h code carrier relation, M.mem h s → entry h code Q →
        membership code carrier relation → ¬ M.mem Ω carrier) →
      (b₀ ≠ b → ∃ A a β, M.IsOrdinal a ∧ M.mem β a ∧ layer A a P ∧ layer A β X) →
      YesMetaZFC.SetTheory.Wc_graph_d C W e → M.mem Ω Y →
      b₀ = b ∧ ¬ M.mem s D ∧ X = P ∧ U = V) := by
  intro M Z
  dsimp only
  intro ω Ω T Q E Applied Degrees D i s k c b b₀ d p κ L F degree
    P V X U O R Y S N ix maps rel q C W e hw representativeRows limit bij
  obtain ⟨degreeBound, components, names, tagged⟩ := representativeRows
  have reps : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_degree_representatives_d
      (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω κ L F X degree N :=
    ⟨degreeBound, components, names, tagged⟩
  constructor
  · intro χ infinite supportSize sourceSize
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_degree_ultrapower_size_l
      Z hw infinite supportSize sourceSize reps limit bij
  · intro background stepRows owner ownerTrans predecessor applied target locality earlier proper collapse overflow
    obtain ⟨succ, pred, ownerRow, predecessorRow, appliedRow, targetRow, operationRow,
      payload, degreeRow, dropIff⟩ := stepRows
    have step : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_applied_step_d
        T Q E Applied Degrees D i s k c b b₀ d p κ L F degree :=
      ⟨succ, pred, ownerRow, predecessorRow, appliedRow, targetRow, operationRow,
        payload, degreeRow, dropIff⟩
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_successor_overflow_nondrop_l
      Z hw background step owner ownerTrans predecessor applied target locality earlier proper reps limit collapse bij overflow
