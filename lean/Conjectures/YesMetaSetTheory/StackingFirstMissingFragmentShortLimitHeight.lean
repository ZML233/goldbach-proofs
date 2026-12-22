import Conjectures.YesMetaSetTheory.StackingRegularCoveringChainCollapseCertification.RegularCollapseCertification
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderFirstFragment
import Conjectures.YesMetaSetTheory.StackingKunenFullBranch.FullSupportTransport
import Conjectures.YesMetaSetTheory.StackingFullSupportPassiveJensenPrefix.ExtenderPredicatePrincipal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderConstants
import YesMetaZFC.SetTheory.Card.Cofinality.Basic
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptMember
import Conjectures.YesMetaSetTheory.StackingFirstMissingFragmentShortLimitHeight.RegularFirstCutpointFactor

theorem Conjectures.YesMetaSetTheory.StackingFirstMissingFragmentShortLimitHeight :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let hereditary := YesMetaZFC.SetTheory.H_d I
  let membership := YesMetaZFC.SetTheory.Internal.Smem_d I
  let embedding := YesMetaZFC.SetTheory.Internal.Smap_d I
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let certificate := YesMetaZFC.SetTheory.InnerModel.Stacking.Stacking_collapse_cert_2_2_d Z
  let jensen := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let ordinalHeight := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  let fragment := YesMetaZFC.SetTheory.InnerModel.Je_fragment_d (M := M)
  let stackMap := YesMetaZFC.SetTheory.InnerModel.Stacking.Stacking_stack_map_d K
  let cutpoint := YesMetaZFC.SetTheory.InnerModel.Je_cutpoint_d (M := M)
  let realization := YesMetaZFC.SetTheory.InnerModel.Dj_real_d K
  let principal := YesMetaZFC.SetTheory.InnerModel.Dj_principal_d (M := M)
  let composition := YesMetaZFC.SetTheory.LargeCardinal.It_comp_d (M := M)
  let predicateModel := YesMetaZFC.SetTheory.Internal.Spred_d I
  let inducedPredicate := YesMetaZFC.SetTheory.InnerModel.Dj_ext_predicate_d (M := M)
  let cofinal := YesMetaZFC.SetTheory.InnerModel.Ra_cofinal_d (M := M)
  ∀ {ω θ P T k κ γ lam A E B E' p t R S F D U E₀ a b : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (wκ : M.mem ω κ) (κlim : M.IsLimitOrdinal κ)
    (lim : M.IsLimitOrdinal θ) (γθ : M.mem γ θ) (hT : hereditary θ T)
    (trP : M.TransitiveSet P) (src : membership p P R) (dst : membership t T S)
    (map : embedding ω p t P T k) (κγ : entry κ γ k)
    (fixed : ∀ ν, M.mem ν κ → entry ν ν k)
    (stackEdge : entry A B k) (eEdge : entry E E' k)
    (smallE : ∃ Q, M.TransitiveSet Q ∧ M.mem E' Q ∧ M.CardinalLessOrEqual I Q γ)
    (closed : ∀ f, M.IsSetFunctionFromTo I f ω P → M.mem f P)
    (largeTarget : ∃ W μ, M.IsPowerSetOf W γ ∧ M.mem μ θ ∧ M.CardinalLessOrEqual I W μ)
    (cert : certificate ω κ γ lam A E F)
    (graph : M.IsSetFunctionFromTo I F D U)
    (domain : ∀ x, M.mem x D ↔ M.mem x A ∧ M.MemberSubset x κ)
    (rows : ∀ x z, entry x z F ↔ M.mem x A ∧ M.MemberSubset x κ ∧
      ∃ y, entry x y k ∧ ∀ s, M.mem s z ↔ M.mem s y ∧ M.mem s lam)
    (oa : M.IsOrdinal a) (levA : jensen E a A) (heightA : ordinalHeight lam A)
    (ob : M.IsOrdinal b) (levB : jensen E₀ b B)
    (agree : ∀ x, M.mem x A → (M.mem x E ↔ M.mem x E₀)),
    ∃ Full W j α H, M.IsPowerSetOf W γ ∧ M.IsSetFunctionFromTo I Full D W ∧
      M.IsRestrictionOf I Full k D ∧ fragment lam Full F ∧
      certificate ω κ γ γ A E Full ∧
      stackMap κ γ A B j ∧ M.IsRestrictionOf I j k A ∧ M.IsOrdinal α ∧ M.mem κ α ∧
      fragment α Full H ∧ certificate ω κ γ α A E H ∧
      (∀ ξ, M.mem ξ α → cutpoint A κ γ j ξ → ∃ D', M.mem D' B ∧ fragment ξ H D') ∧
      ((α = γ ∧ H = Full) ∨ cutpoint A κ γ j α ∧ ¬ M.mem H B ∧
        ∃ G V' L q e, realization κ A γ α B j A G V' L ∧ principal κ α A G V' L q ∧
          M.IsSetInjectionFromTo I q A V' ∧ M.IsSetInjectionFromTo I e V' B ∧ composition q e j ∧
          (∀ {n : Nat} {φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 n}, φ.IsDelta0 → φ.FreeClosed → ∀ ρ σ : YesMetaZFC.SetTheory.Env M n,
            (∀ i, entry (ρ.bound i) (σ.bound i) q) → (YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ φ ↔ YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies σ φ)) ∧
          (∀ {n : Nat} {φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 n}, φ.IsDelta0 → φ.FreeClosed → ∀ ρ σ : YesMetaZFC.SetTheory.Env M n,
            (∀ i, entry (ρ.bound i) (σ.bound i) e) → (YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ φ ↔ YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies σ φ)) ∧
          entry κ α q ∧ (∀ ξ, M.mem ξ κ → entry ξ ξ q) ∧
          entry α γ e ∧ (∀ ξ, M.mem ξ α → entry ξ ξ e) ∧ M.IsRestrictionOf I H q D ∧
          (∀ {c₀ R₀}, M.IsLimitOrdinal a → (srcA : predicateModel c₀ A E R₀) →
            ∃ Eₛ d₀ S₀ bₛ θₛ h, ∃ dstV : predicateModel d₀ V' Eₛ S₀,
              inducedPredicate α G V' L j E Eₛ ∧ M.IsLimitOrdinal bₛ ∧ jensen Eₛ bₛ V' ∧
              cofinal V' q ∧ YesMetaZFC.SetTheory.InnerModel.Spred_s1map_d I c₀ R₀ d₀ S₀ q srcA.1 dstV.1 ∧
              ordinalHeight θₛ V' ∧ M.IsRestrictionOf I h q lam ∧ M.IsCofinalOrdinalSequence I h lam θₛ ∧
              ∀ y, M.mem y V' → ∃ i l U W, M.mem i a ∧ M.mem l bₛ ∧ jensen E i U ∧
                jensen Eₛ l W ∧ entry i l q ∧ entry U W q ∧ M.mem y W)) := by
  intro M C
  dsimp only
  intro ω θ P T k κ γ lam A E B E' p t R S F D U E₀ a b
  intro wf hw wκ κlim lim γθ hT trP src dst map κγ fixed stackEdge eEdge
  intro smallE closed largeTarget cert graph domain rows oa levA heightA ob levB agree
  exact YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_regular_first_cutpoint_factor_l C
    wf hw wκ κlim lim γθ hT trP src dst map κγ fixed stackEdge eEdge
    smallE closed largeTarget cert graph domain rows oa levA heightA ob levB agree
