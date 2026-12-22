import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import Conjectures.YesMetaSetTheory.StackingCertifiedLimitAndSuccessorCardinal.CertifiedLimitAbsorption
import Conjectures.YesMetaSetTheory.StackingCertifiedLimitAndSuccessorCardinal.CertifiedSuccessorCardinal

theorem Conjectures.YesMetaSetTheory.StackingCertifiedLimitAndSuccessorCardinal :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let tuple := YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d (M := M) (n := 2)
  let level := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let cut := YesMetaZFC.SetTheory.InnerModel.Ra_cut_d (M := M)
  let liminf := YesMetaZFC.SetTheory.InnerModel.Ra_liminf_d (M := M)
  let step := YesMetaZFC.SetTheory.InnerModel.Ja_step_d (M := M)
  let acceptable := YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d K
  ∀ {ξ F θ N E₀ : M.Domain}
    (limξ : M.IsLimitOrdinal ξ) (funF : M.IsSetFunction I F)
    (limθ : M.IsLimitOrdinal θ) (target : level E₀ θ N)
    (retained : ∀ β, M.mem β θ → ∀ X, level E₀ β X →
      ∃ i, M.mem i ξ ∧ ∀ j, M.mem j ξ → (i = j ∨ M.mem i j) →
        ∃ p v, entry j p F ∧ tuple v p ∧ M.IsOrdinal (v 0) ∧
          M.mem β (v 0) ∧ level (v 2) (v 0) (v 1) ∧
          ∀ x, M.mem x X → (M.mem x E₀ ↔ M.mem x (v 2)))
    (escape : ∀ i, M.mem i ξ → ∃ j p v x,
      M.mem j ξ ∧ (i = j ∨ M.mem i j) ∧ entry j p F ∧ tuple v p ∧
      M.mem x N ∧ ¬ M.mem x (v 1)),
    (∃ P, cut E₀ N P ∧ liminf ξ F θ N P) ∧
      ∀ {E a U T α ρ B : M.Domain}
        (oa : M.IsOrdinal a) (θa : M.mem θ a) (later : level E a T)
        (agree : ∀ x, M.mem x N → (M.mem x E₀ ↔ M.mem x E))
        (macroStep : step E N U) (acc : acceptable E a)
        (oα : M.IsOrdinal α) (αN : M.mem α N) (ρα : M.mem ρ α)
        (newMem : M.mem B U) (oldMissing : ¬ M.mem B N) (sub : M.MemberSubset B ρ),
        ∃ f, M.mem f T ∧ M.IsSetInjectionFromTo I f α ρ := by
  intro M Z
  dsimp only
  intro ξ F θ N E₀ limξ funF limθ target retained escape
  have archive : YesMetaZFC.SetTheory.InnerModel.Stacking.Stacking_limit_archive_d ξ F θ N E₀ :=
    ⟨retained, escape⟩
  constructor
  · exact YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_certified_limit_absorption_l
      Z limξ funF limθ target archive
  · intro E a U T α ρ B oa θa later agree macroStep acc oα αN ρα newMem oldMissing sub
    exact YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_certified_successor_cardinal_obstruction_l
      Z limξ funF limθ target archive oa θa later agree macroStep acc oα αN ρα newMem oldMissing sub
