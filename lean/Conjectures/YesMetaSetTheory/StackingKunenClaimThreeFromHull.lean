import YesMetaZFC.Model.SetTheory.EM.BlueprintTransport
import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import YesMetaZFC.Model.SetTheory.Embedding.Range
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.Model.SetTheory.Embedding.TransitiveRestriction
import YesMetaZFC.Model.SetTheory.Internal.Collapse
import YesMetaZFC.Model.SetTheory.Internal.Support
import YesMetaZFC.Model.SetTheory.Reflection.ReflectedSeed
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial
import YesMetaZFC.SetTheory.Card.Cantor
import YesMetaZFC.SetTheory.Card.CantorBernstein
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Card.PowerBound
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity
import YesMetaZFC.SetTheory.Collapse.NumericReference
import YesMetaZFC.SetTheory.Collapse.Uniqueness
import YesMetaZFC.SetTheory.Continuum
import YesMetaZFC.SetTheory.CumulativeClosure
import YesMetaZFC.SetTheory.Hereditary
import YesMetaZFC.SetTheory.HereditaryFunction
import YesMetaZFC.SetTheory.InaccessibleEnumeration
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.InnerModel.Recursion.Injection
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChain
import YesMetaZFC.SetTheory.Pmax.Hull.HereditaryCollapse
import Conjectures.YesMetaSetTheory.StackingKunenClaimThreeFromHull.InternalHullCertification

theorem Conjectures.YesMetaSetTheory.StackingKunenClaimThreeFromHull :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {X Y : M.Domain}
      (nx : Nonempty {x // M.mem x X}) (ny : Nonempty {x // M.mem x Y}),
    let A := YesMetaZFC.SetTheory.InnerModel.rt_model_l (M := M) X nx
    let B := YesMetaZFC.SetTheory.InnerModel.rt_model_l (M := M) Y ny
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
    ∀ (CA : A.Models YesMetaZFC.SetTheory.ZFC),
      let IA := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l CA))
      ∀ {w κ θ H Stack : (A).Domain} {E γ c d R S π : M.Domain}
      (wf : WellFounded M.mem) (hw : M.IsOmega w.val) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
      (src : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (dst : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S) (map : YesMetaZFC.SetTheory.Internal.Smap_d I w.val c d X Y π)
      (shift : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d κ.val γ π) (moved : M.mem κ.val γ)
      (fixed : ∀ a, M.mem a κ.val → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a a π)
      (facts : (YesMetaZFC.SetTheory.Internal.Sc_inaccessible_check_d IA w κ ∧ A.mem κ θ ∧
        A.IsRegularCardinal IA θ ∧ YesMetaZFC.SetTheory.H_d IA θ H ∧
        ∃ P μ, A.IsPowerSetOf P κ ∧ A.mem μ θ ∧
          A.CardinalLessOrEqual IA P μ))
      (trStack : M.TransitiveSet Stack.val)
      (κStack : M.mem κ.val Stack.val) (eStack : M.mem E Stack.val)
      (smallStack : (A).CardinalLessOrEqual IA Stack κ)
      (closedX : ∀ δ f, M.mem δ κ.val → M.IsSetFunctionFromTo I f δ X → M.mem f X),
      ∃ (CB : (B).Models YesMetaZFC.SetTheory.ZFC) (ω κ₀ γ₀ Stack₀ E₀ F : (B).Domain),
        ω.val = w.val ∧ κ₀.val = κ.val ∧ γ₀.val = γ ∧ Stack₀.val = Stack.val ∧ E₀.val = E ∧
        (let J := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l CB))
         (γ₀ = γ₀ ∨ B.mem γ₀ γ₀) ∧ B.IsRegularCardinal J γ₀ ∧
         (∀ η W, B.mem η γ₀ → B.IsFunctionSpace J W ω η →
           ∃ μ, B.mem μ γ₀ ∧ B.CardinalLessOrEqual J W μ) ∧
         ((∀ α P₀ δ, B.mem α γ₀ → B.IsPowerSetOf P₀ α →
           B.IsCardinalOf J δ P₀ → B.mem δ γ₀) ∧
           (∀ β, B.mem β γ₀ → ∃ P₀ δ, B.IsPowerSetOf P₀ β ∧
             B.IsCardinalOf J δ P₀ ∧ B.mem β δ)) ∧
         ∃ χ₀ A₀ H₀ a b R₀ S₀ j, B.IsHartogsNumber J χ₀ γ₀ ∧ YesMetaZFC.SetTheory.H_d J χ₀ H₀ ∧
           B.TransitiveSet A₀ ∧ B.mem E₀ A₀ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d κ₀ γ₀ j ∧
           YesMetaZFC.SetTheory.Internal.Smem_d J a A₀ R₀ ∧ YesMetaZFC.SetTheory.Internal.Smem_d J b H₀ S₀ ∧ YesMetaZFC.SetTheory.Internal.Smap_d J ω a b A₀ H₀ j ∧
           (∀ f, B.IsSetFunctionFromTo J f ω A₀ → B.mem f A₀) ∧
           (∀ x, B.mem x Stack₀ → B.MemberSubset x κ₀ → B.mem x A₀) ∧
           ∀ x z, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x z F ↔ B.mem x Stack₀ ∧ B.MemberSubset x κ₀ ∧
             ∃ y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y j ∧ ∀ t, B.mem t z ↔ B.mem t y ∧ B.mem t γ₀) ∧
        ∀ x z : (B).Domain, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x z F ↔ (B).mem x Stack₀ ∧ (B).MemberSubset x κ₀ ∧
          ∃ y : (B).Domain, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x.val y.val π ∧
            ∀ a, (B).mem a z ↔ (B).mem a y ∧ (B).mem a γ₀ := by
  intro M Z X Y nx ny
  dsimp only
  intro CA w κ θ H Stack E γ c d R S π wf hw trX trY src dst map shift moved fixed
    facts trStack κStack eStack smallStack closedX
  exact YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThreeFromHull.stacking_kunen_claim_three_from_hull_l
    (nx := nx) (trX := trX) (Z := Z) (ny := ny) (CA := CA)
    wf hw trY src dst map shift moved fixed facts trStack κStack eStack smallStack closedX
